use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, Zero};

use crate::parsing::der::{
    DerElement, der_sequence_children, der_to_biguint, der_to_bit_string, der_to_octet_string,
    read_der_element,
};
use crate::parsing::pem::{PemBlock, parse_pem_blocks};

const RSA_ENCRYPTION_OID: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RsaPublicKey {
    pub modulus: BigUint,
    pub public_exponent: BigUint,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RsaPrivateKey {
    pub modulus: BigUint,
    pub public_exponent: BigUint,
    pub private_exponent: BigUint,
    pub primes: Option<Vec<BigUint>>,
    pub crt_exponents: Option<Vec<BigUint>>,
    pub crt_coefficients: Option<Vec<BigUint>>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum KeyParseError {
    NoPemBlocksFound,
    InvalidPemLabel(String),
    InvalidDerStructure(String),
    InvalidBase64(String),
    MissingField(String),
    UnsupportedKeyType(String),
}

fn invalid(message: &str) -> KeyParseError {
    KeyParseError::InvalidDerStructure(message.to_owned())
}

fn parse_complete_der(data: &[u8]) -> Result<DerElement, KeyParseError> {
    let (element, consumed) =
        read_der_element(data).ok_or_else(|| invalid("invalid DER element"))?;

    if consumed != data.len() {
        return Err(invalid("trailing bytes after DER element"));
    }

    Ok(element)
}

fn nonzero_integer(element: &DerElement, name: &str) -> Result<BigUint, KeyParseError> {
    let value =
        der_to_biguint(element).ok_or_else(|| KeyParseError::MissingField(name.to_owned()))?;

    if value.is_zero() {
        return Err(invalid("RSA integer cannot be zero"));
    }

    Ok(value)
}

fn integer(element: &DerElement, name: &str) -> Result<BigUint, KeyParseError> {
    der_to_biguint(element).ok_or_else(|| KeyParseError::MissingField(name.to_owned()))
}

fn validate_public_parameters(modulus: &BigUint, exponent: &BigUint) -> Result<(), KeyParseError> {
    if modulus <= &BigUint::one()
        || modulus.is_even()
        || exponent <= &BigUint::one()
        || exponent >= modulus
        || exponent.is_even()
    {
        return Err(invalid("invalid RSA public parameters"));
    }

    Ok(())
}

fn validate_private_parameters(
    modulus: &BigUint,
    public_exponent: &BigUint,
    private_exponent: &BigUint,
    primes: &[BigUint],
    crt_exponents: &[BigUint],
    crt_coefficients: &[BigUint],
) -> Result<(), KeyParseError> {
    if modulus.is_even()
        || public_exponent.is_even()
        || public_exponent >= modulus
        || private_exponent >= modulus
        || primes.len() < 2
        || crt_exponents.len() != primes.len()
        || crt_coefficients.len() != primes.len() - 1
    {
        return Err(invalid("inconsistent RSA private-key parameters"));
    }

    let mut product = BigUint::one();
    let mut lambda = BigUint::one();

    for (index, prime) in primes.iter().enumerate() {
        if prime <= &BigUint::from(2u8) || prime.is_even() {
            return Err(invalid(
                "RSA prime factors must be odd and greater than two",
            ));
        }

        let prime_minus_one = prime - BigUint::one();
        if crt_exponents[index] != private_exponent % &prime_minus_one {
            return Err(invalid("RSA CRT exponent does not match private exponent"));
        }

        product *= prime;
        lambda = lambda.lcm(&prime_minus_one);
    }

    if product != *modulus || (public_exponent * private_exponent) % &lambda != BigUint::one() {
        return Err(invalid("RSA private-key components are inconsistent"));
    }

    if crt_coefficients[0] >= primes[0]
        || (&primes[1] * &crt_coefficients[0]) % &primes[0] != BigUint::one()
    {
        return Err(invalid("RSA first CRT coefficient is inconsistent"));
    }

    let mut previous_product = &primes[0] * &primes[1];
    for prime_index in 2..primes.len() {
        let coefficient = &crt_coefficients[prime_index - 1];
        if coefficient >= &primes[prime_index]
            || (&previous_product * coefficient) % &primes[prime_index] != BigUint::one()
        {
            return Err(invalid("RSA multi-prime CRT coefficient is inconsistent"));
        }
        previous_product *= &primes[prime_index];
    }

    Ok(())
}

fn parse_algorithm_identifier(element: &DerElement) -> Result<(), KeyParseError> {
    let children =
        der_sequence_children(element).ok_or_else(|| invalid("invalid algorithm identifier"))?;

    if children.is_empty() || children.len() > 2 {
        return Err(invalid("invalid algorithm identifier field count"));
    }

    let oid = &children[0];

    if oid.tag != 6 || oid.class != 0 || oid.constructed {
        return Err(invalid("algorithm identifier is missing its OID"));
    }

    if oid.content != RSA_ENCRYPTION_OID {
        return Err(KeyParseError::UnsupportedKeyType(
            "algorithm is not rsaEncryption".to_owned(),
        ));
    }

    if children.len() == 2 {
        let parameters = &children[1];

        if parameters.tag != 5
            || parameters.class != 0
            || parameters.constructed
            || !parameters.content.is_empty()
        {
            return Err(invalid("unsupported RSA algorithm parameters"));
        }
    }

    Ok(())
}

pub fn parse_rsa_public_key_pem(pem: &str) -> Result<RsaPublicKey, KeyParseError> {
    let blocks = parse_pem_blocks(pem).map_err(KeyParseError::InvalidBase64)?;

    parse_rsa_public_key_from_pem_blocks(&blocks)
}

pub fn parse_rsa_private_key_pem(pem: &str) -> Result<RsaPrivateKey, KeyParseError> {
    let blocks = parse_pem_blocks(pem).map_err(KeyParseError::InvalidBase64)?;

    parse_rsa_private_key_from_pem_blocks(&blocks)
}

fn parse_rsapublic_key(element: &DerElement) -> Result<RsaPublicKey, KeyParseError> {
    let children =
        der_sequence_children(element).ok_or_else(|| invalid("RSAPublicKey must be a SEQUENCE"))?;

    if children.len() != 2 {
        return Err(invalid("RSAPublicKey must contain exactly two fields"));
    }

    let modulus = nonzero_integer(&children[0], "modulus")?;
    let public_exponent = nonzero_integer(&children[1], "publicExponent")?;

    validate_public_parameters(&modulus, &public_exponent)?;

    Ok(RsaPublicKey {
        modulus,
        public_exponent,
    })
}

fn parse_rsa_private_key_pkcs1(element: &DerElement) -> Result<RsaPrivateKey, KeyParseError> {
    let children = der_sequence_children(element)
        .ok_or_else(|| invalid("RSAPrivateKey must be a SEQUENCE"))?;

    if children.len() != 9 && children.len() != 10 {
        return Err(invalid("invalid RSAPrivateKey field count"));
    }

    let version = integer(&children[0], "version")?;

    if version != BigUint::zero() && version != BigUint::one() {
        return Err(invalid("unsupported RSAPrivateKey version"));
    }

    if version.is_zero() && children.len() != 9 {
        return Err(invalid("two-prime RSA key has unexpected fields"));
    }

    if version.is_one() && children.len() != 10 {
        return Err(invalid("multi-prime RSA key is missing OtherPrimeInfos"));
    }

    let modulus = nonzero_integer(&children[1], "modulus")?;
    let public_exponent = nonzero_integer(&children[2], "publicExponent")?;
    let private_exponent = nonzero_integer(&children[3], "privateExponent")?;

    validate_public_parameters(&modulus, &public_exponent)?;

    let prime1 = nonzero_integer(&children[4], "prime1")?;
    let prime2 = nonzero_integer(&children[5], "prime2")?;
    let exponent1 = nonzero_integer(&children[6], "exponent1")?;
    let exponent2 = nonzero_integer(&children[7], "exponent2")?;
    let coefficient = nonzero_integer(&children[8], "coefficient")?;

    if prime1 <= BigUint::one() || prime2 <= BigUint::one() || prime1 == prime2 {
        return Err(invalid("invalid RSA prime factors"));
    }

    let mut primes = vec![prime1, prime2];
    let mut crt_exponents = vec![exponent1, exponent2];
    let mut crt_coefficients = vec![coefficient];

    if version.is_one() {
        let other_prime_infos = der_sequence_children(&children[9])
            .ok_or_else(|| invalid("OtherPrimeInfos must be a SEQUENCE"))?;

        if other_prime_infos.is_empty() {
            return Err(invalid("OtherPrimeInfos cannot be empty"));
        }

        for info in other_prime_infos {
            let fields = der_sequence_children(&info)
                .ok_or_else(|| invalid("OtherPrimeInfo must be a SEQUENCE"))?;

            if fields.len() != 3 {
                return Err(invalid("OtherPrimeInfo must contain three fields"));
            }

            let prime = nonzero_integer(&fields[0], "otherPrime")?;
            let exponent = nonzero_integer(&fields[1], "otherExponent")?;
            let coefficient = nonzero_integer(&fields[2], "otherCoefficient")?;

            if prime <= BigUint::one() || primes.contains(&prime) {
                return Err(invalid("invalid or duplicate RSA prime"));
            }

            primes.push(prime);
            crt_exponents.push(exponent);
            crt_coefficients.push(coefficient);
        }
    }

    validate_private_parameters(
        &modulus,
        &public_exponent,
        &private_exponent,
        &primes,
        &crt_exponents,
        &crt_coefficients,
    )?;

    Ok(RsaPrivateKey {
        modulus,
        public_exponent,
        private_exponent,
        primes: Some(primes),
        crt_exponents: Some(crt_exponents),
        crt_coefficients: Some(crt_coefficients),
    })
}

fn parse_private_key_info_pkcs8(element: &DerElement) -> Result<RsaPrivateKey, KeyParseError> {
    let children = der_sequence_children(element)
        .ok_or_else(|| invalid("PrivateKeyInfo must be a SEQUENCE"))?;

    if children.len() != 3 && children.len() != 4 {
        return Err(invalid("invalid PrivateKeyInfo field count"));
    }

    let version = integer(&children[0], "version")?;

    if !version.is_zero() {
        return Err(KeyParseError::UnsupportedKeyType(
            "only PKCS#8 PrivateKeyInfo version 0 is supported".to_owned(),
        ));
    }

    parse_algorithm_identifier(&children[1])?;

    if children.len() == 4 {
        let attributes = &children[3];

        if attributes.class != 2 || attributes.tag != 0 || !attributes.constructed {
            return Err(invalid("invalid PKCS#8 attributes field"));
        }
    }

    let private_key_der = der_to_octet_string(&children[2])
        .ok_or_else(|| KeyParseError::MissingField("privateKey".to_owned()))?;

    let private_key_element = parse_complete_der(&private_key_der)?;

    parse_rsa_private_key_pkcs1(&private_key_element)
}

fn parse_subject_public_key_info(element: &DerElement) -> Result<RsaPublicKey, KeyParseError> {
    let children = der_sequence_children(element)
        .ok_or_else(|| invalid("SubjectPublicKeyInfo must be a SEQUENCE"))?;

    if children.len() != 2 {
        return Err(invalid("invalid SubjectPublicKeyInfo field count"));
    }

    parse_algorithm_identifier(&children[0])?;

    let bit_string = der_to_bit_string(&children[1])
        .ok_or_else(|| KeyParseError::MissingField("subjectPublicKey".to_owned()))?;

    if bit_string.first() != Some(&0) {
        return Err(invalid(
            "RSA public key BIT STRING must have zero unused bits",
        ));
    }

    let public_key_element = parse_complete_der(&bit_string[1..])?;

    parse_rsapublic_key(&public_key_element)
}

fn parse_public_block(block: &PemBlock) -> Result<RsaPublicKey, KeyParseError> {
    let element = parse_complete_der(&block.contents)?;

    match block.label.as_str() {
        "RSA PUBLIC KEY" => parse_rsapublic_key(&element),
        "PUBLIC KEY" => parse_subject_public_key_info(&element),
        label => Err(KeyParseError::InvalidPemLabel(label.to_owned())),
    }
}

fn parse_private_block(block: &PemBlock) -> Result<RsaPrivateKey, KeyParseError> {
    let element = parse_complete_der(&block.contents)?;

    match block.label.as_str() {
        "RSA PRIVATE KEY" => parse_rsa_private_key_pkcs1(&element),
        "PRIVATE KEY" => parse_private_key_info_pkcs8(&element),
        label => Err(KeyParseError::InvalidPemLabel(label.to_owned())),
    }
}

pub fn parse_rsa_public_key_from_pem_blocks(
    blocks: &[PemBlock],
) -> Result<RsaPublicKey, KeyParseError> {
    for block in blocks {
        if block.label == "RSA PUBLIC KEY" || block.label == "PUBLIC KEY" {
            return parse_public_block(block);
        }
    }

    Err(KeyParseError::NoPemBlocksFound)
}

pub fn parse_rsa_private_key_from_pem_blocks(
    blocks: &[PemBlock],
) -> Result<RsaPrivateKey, KeyParseError> {
    for block in blocks {
        if block.label == "RSA PRIVATE KEY" || block.label == "PRIVATE KEY" {
            return parse_private_block(block);
        }
    }

    Err(KeyParseError::NoPemBlocksFound)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    fn public_key_der() -> Vec<u8> {
        vec![0x30, 0x07, 0x02, 0x02, 0x0c, 0xa1, 0x02, 0x01, 0x11]
    }

    fn tlv(tag: u8, content: &[u8]) -> Vec<u8> {
        assert!(content.len() < 128);
        let mut encoded = vec![tag, content.len() as u8];
        encoded.extend_from_slice(content);
        encoded
    }

    fn integer(value: u64) -> Vec<u8> {
        let bytes = value.to_be_bytes();
        let first = bytes
            .iter()
            .position(|byte| *byte != 0)
            .unwrap_or(bytes.len() - 1);
        let mut content = bytes[first..].to_vec();
        if content[0] & 0x80 != 0 {
            content.insert(0, 0);
        }
        tlv(0x02, &content)
    }

    fn private_key_der() -> Vec<u8> {
        let fields = [0u64, 10403, 7, 3643, 101, 103, 43, 73, 51]
            .into_iter()
            .flat_map(integer)
            .collect::<Vec<_>>();
        tlv(0x30, &fields)
    }

    fn multi_prime_private_key_der() -> Vec<u8> {
        let other_info = tlv(0x30, &[integer(107), integer(91), integer(58)].concat());
        let other_infos = tlv(0x30, &other_info);
        let fields = [
            integer(1),
            integer(1_113_121),
            integer(7),
            integer(115_843),
            integer(101),
            integer(103),
            integer(43),
            integer(73),
            integer(51),
            other_infos,
        ]
        .concat();
        tlv(0x30, &fields)
    }

    fn block(label: &str, contents: Vec<u8>) -> PemBlock {
        PemBlock {
            label: label.to_owned(),
            headers: HashMap::new(),
            contents,
        }
    }

    #[test]
    fn parses_pkcs1_public_key_through_both_public_paths() {
        let pem = "-----BEGIN RSA PUBLIC KEY-----\nMAcCAgyhAgER\n-----END RSA PUBLIC KEY-----";
        let parsed = parse_rsa_public_key_pem(pem).unwrap();
        assert_eq!(parsed.modulus, 3233u32.into());
        assert_eq!(parsed.public_exponent, 17u32.into());

        let parsed =
            parse_rsa_public_key_from_pem_blocks(&[block("RSA PUBLIC KEY", public_key_der())])
                .unwrap();
        assert_eq!(parsed.modulus, 3233u32.into());
    }

    #[test]
    fn parses_pkcs1_private_key_with_all_required_fields() {
        let key =
            parse_rsa_private_key_from_pem_blocks(&[block("RSA PRIVATE KEY", private_key_der())])
                .unwrap();

        assert_eq!(key.modulus, 10403u32.into());
        assert_eq!(key.public_exponent, 7u32.into());
        assert_eq!(key.private_exponent, 3643u32.into());
        assert_eq!(key.primes, Some(vec![101u32.into(), 103u32.into()]));
    }

    #[test]
    fn parses_consistent_multi_prime_pkcs1_key() {
        let key = parse_rsa_private_key_from_pem_blocks(&[block(
            "RSA PRIVATE KEY",
            multi_prime_private_key_der(),
        )])
        .unwrap();

        assert_eq!(key.modulus, 1_113_121u32.into());
        assert_eq!(
            key.primes,
            Some(vec![101u32.into(), 103u32.into(), 107u32.into()])
        );
        assert_eq!(
            key.crt_exponents,
            Some(vec![43u32.into(), 73u32.into(), 91u32.into()])
        );
        assert_eq!(key.crt_coefficients, Some(vec![51u32.into(), 58u32.into()]));
    }

    #[test]
    fn parses_pkcs8_rsa_private_key() {
        let oid = vec![
            0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01,
        ];
        let algorithm = tlv(0x30, &[oid, vec![0x05, 0x00]].concat());
        let private_key = tlv(0x04, &private_key_der());
        let content = [integer(0), algorithm, private_key].concat();
        let der = tlv(0x30, &content);
        let key = parse_rsa_private_key_from_pem_blocks(&[block("PRIVATE KEY", der)]).unwrap();

        assert_eq!(key.modulus, 10403u32.into());
        assert_eq!(key.private_exponent, 3643u32.into());
    }

    #[test]
    fn parses_subject_public_key_info_with_rsa_algorithm_identifier() {
        let oid = vec![
            0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01,
        ];
        let algorithm = tlv(0x30, &[oid, vec![0x05, 0x00]].concat());
        let bit_string = tlv(0x03, &[vec![0], public_key_der()].concat());
        let der = tlv(0x30, &[algorithm, bit_string].concat());
        let key = parse_rsa_public_key_from_pem_blocks(&[block("PUBLIC KEY", der)]).unwrap();

        assert_eq!(key.modulus, 3233u32.into());
        assert_eq!(key.public_exponent, 17u32.into());
    }

    #[test]
    fn rejects_inconsistent_private_crt_coefficient() {
        let mut der = private_key_der();
        *der.last_mut().unwrap() = 52;
        assert!(parse_rsa_private_key_from_pem_blocks(&[block("RSA PRIVATE KEY", der)]).is_err());
    }

    #[test]
    fn rejects_even_public_exponent() {
        let mut der = public_key_der();
        *der.last_mut().unwrap() = 16;
        assert!(parse_rsa_public_key_from_pem_blocks(&[block("RSA PUBLIC KEY", der)]).is_err());
    }

    #[test]
    fn rejects_trailing_der_bytes() {
        let mut der = public_key_der();
        der.push(0);
        assert!(parse_rsa_public_key_from_pem_blocks(&[block("RSA PUBLIC KEY", der)]).is_err());
    }

    #[test]
    fn rejects_truncated_private_key_without_panicking() {
        let der = vec![0x30, 0x03, 0x02, 0x01, 0x00];
        assert!(parse_rsa_private_key_from_pem_blocks(&[block("RSA PRIVATE KEY", der)]).is_err());
    }

    #[test]
    fn rejects_non_rsa_subject_public_key_info() {
        let der = vec![
            0x30, 0x10, 0x30, 0x0b, 0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01,
            0x05, 0x03, 0x01, 0x00,
        ];
        assert!(parse_rsa_public_key_from_pem_blocks(&[block("PUBLIC KEY", der)]).is_err());
    }
}
