use num_bigint::BigUint;

#[derive(Clone, Debug)]
pub struct DecodedPlaintext {
    pub integer: BigUint,

    pub bytes: Vec<u8>,

    pub hex: String,

    pub utf8: Option<String>,

    pub ascii: Option<String>,

    pub pkcs1_v15_message: Option<Vec<u8>>,
}

impl DecodedPlaintext {
    pub fn decode(m: &BigUint, modulus: Option<&BigUint>) -> Self {
        let bytes = m.to_bytes_be();
        let hex = bytes.iter().map(|b| format!("{b:02x}")).collect::<String>();
        let utf8 = std::str::from_utf8(&bytes).ok().map(|s| s.to_owned());
        let ascii = if bytes
            .iter()
            .all(|b| matches!(b, 0x20..=0x7E) || *b == b'\n' || *b == b'\r' || *b == b'\t')
        {
            String::from_utf8(bytes.clone()).ok()
        } else {
            None
        };

        let pkcs1_v15_message = modulus.and_then(|n| {
            let n_len = n.bits().div_ceil(8) as usize;
            if bytes.len() > n_len {
                return None;
            }
            let mut padded = vec![0u8; n_len];
            let start = padded.len() - bytes.len();
            padded[start..].copy_from_slice(&bytes);
            extract_pkcs1_v15(&padded)
        });

        Self {
            integer: m.clone(),
            bytes,
            hex,
            utf8,
            ascii,
            pkcs1_v15_message,
        }
    }
}

pub fn decode(m: &BigUint, modulus: Option<&BigUint>) -> DecodedPlaintext {
    DecodedPlaintext::decode(m, modulus)
}

fn extract_pkcs1_v15(padded: &[u8]) -> Option<Vec<u8>> {
    if padded.len() < 11 {
        return None;
    }
    if padded[0] != 0x00 || padded[1] != 0x02 {
        return None;
    }

    let mut sep = 2;
    while sep < padded.len() && padded[sep] != 0x00 {
        sep += 1;
    }

    if sep - 2 < 8 {
        return None;
    }

    if sep >= padded.len() - 1 {
        return None;
    }

    Some(padded[sep + 1..].to_vec())
}

pub fn format_decoded(decoded: &DecodedPlaintext) -> String {
    format_decoded_styled(decoded, false)
}

/// Aligned `label  value` layout. When `color` is set, labels are dimmed;
/// callers should only enable it for terminal output.
pub fn format_decoded_styled(decoded: &DecodedPlaintext, color: bool) -> String {
    let mut fields: Vec<(&str, String)> = vec![
        ("integer", decoded.integer.to_string()),
        ("hex", decoded.hex.clone()),
        ("bytes", decoded.bytes.len().to_string()),
    ];
    if let Some(ref utf8) = decoded.utf8 {
        fields.push(("utf8", utf8.clone()));
    }
    if let Some(ref ascii) = decoded.ascii {
        fields.push(("ascii", ascii.clone()));
    }
    if let Some(ref msg) = decoded.pkcs1_v15_message {
        let msg_hex: String = msg.iter().map(|b| format!("{b:02x}")).collect();
        fields.push(("pkcs#1 hex", msg_hex));
        if let Ok(s) = std::str::from_utf8(msg) {
            fields.push(("pkcs#1 utf8", s.to_owned()));
        }
    }
    let width = fields
        .iter()
        .map(|(label, _)| label.len())
        .max()
        .unwrap_or(0);
    fields
        .iter()
        .map(|(label, value)| {
            let padded = format!("{label:<width$}");
            if color {
                format!("\x1b[2m{padded}\x1b[0m  {value}")
            } else {
                format!("{padded}  {value}")
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

#[cfg(test)]
mod tests {
    use num_traits::Zero;

    use super::*;

    #[test]
    fn utf8_ascii_flag() {
        let m = BigUint::from_bytes_be(b"MULEARN{example_flag}");
        let decoded = DecodedPlaintext::decode(&m, None);
        assert_eq!(decoded.integer, m);
        assert_eq!(decoded.bytes, b"MULEARN{example_flag}".to_vec());
        assert_eq!(decoded.hex, "4d554c4541524e7b6578616d706c655f666c61677d");
        assert_eq!(decoded.utf8, Some("MULEARN{example_flag}".to_owned()));
        assert_eq!(decoded.ascii, Some("MULEARN{example_flag}".to_owned()));
        assert!(decoded.pkcs1_v15_message.is_none());
    }

    #[test]
    fn non_utf8_bytes() {
        let m = BigUint::from_bytes_be(&[0xff, 0xfe, 0x01]);
        let decoded = DecodedPlaintext::decode(&m, None);
        assert_eq!(decoded.integer, m);
        assert_eq!(decoded.bytes, vec![0xff, 0xfe, 0x01]);
        assert_eq!(decoded.hex, "fffe01");
        assert!(decoded.utf8.is_none());
        assert!(decoded.ascii.is_none());
        assert!(decoded.pkcs1_v15_message.is_none());
    }

    #[test]
    fn zero_edge_case() {
        let m = BigUint::zero();
        let decoded = DecodedPlaintext::decode(&m, None);
        assert_eq!(decoded.integer, BigUint::zero());
        assert_eq!(decoded.bytes, m.to_bytes_be());
        let expected_hex: String = decoded.bytes.iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(decoded.hex, expected_hex);
    }

    #[test]
    fn pkcs1_v15_valid_padding() {
        let message = b"hello";
        let ps = &[0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88];
        let mut padded = vec![0x00, 0x02];
        padded.extend_from_slice(ps);
        padded.push(0x00);
        padded.extend_from_slice(message);

        let n = BigUint::from_bytes_be(&padded);

        let modulus = BigUint::from(1u8) << ((padded.len() - 1) * 8);
        let decoded = DecodedPlaintext::decode(&n, Some(&modulus));
        assert_eq!(decoded.pkcs1_v15_message, Some(message.to_vec()));
    }

    #[test]
    fn pkcs1_v15_short_padding_returns_none() {
        let mut padded = vec![0x00, 0x02, 0x11, 0x22];
        padded.push(0x00);
        padded.extend_from_slice(b"hello");

        let n = BigUint::from_bytes_be(&padded);
        let modulus = BigUint::from(1u8) << ((padded.len() - 1) * 8);
        let decoded = DecodedPlaintext::decode(&n, Some(&modulus));
        assert!(decoded.pkcs1_v15_message.is_none());
    }

    #[test]
    fn pkcs1_v15_wrong_type_byte_returns_none() {
        let mut padded = vec![0x00, 0x01];
        padded.extend_from_slice(&[0xff; 8]);
        padded.push(0x00);
        padded.extend_from_slice(b"hello");

        let n = BigUint::from_bytes_be(&padded);
        let modulus = BigUint::from(1u8) << ((padded.len() - 1) * 8);
        let decoded = DecodedPlaintext::decode(&n, Some(&modulus));
        assert!(decoded.pkcs1_v15_message.is_none());
    }

    #[test]
    fn format_decoded_output() {
        let m = BigUint::from(42u64);
        let decoded = DecodedPlaintext::decode(&m, None);
        let output = format_decoded(&decoded);
        assert!(output.contains("integer  42"), "{output}");
        assert!(output.contains("hex      2a"), "{output}");
        assert!(output.contains("bytes    1"), "{output}");
        assert!(output.contains("ascii    *"), "{output}");
        // No ANSI styling in the plain formatter.
        assert!(!output.contains('\x1b'));
        let styled = format_decoded_styled(&decoded, true);
        assert!(styled.contains("\x1b[2minteger\x1b[0m  42"), "{styled}");
    }

    #[test]
    fn pkcs1_v15_payload_utf8_in_format() {
        let message = b"CTF{pkcs1_v15}";
        let ps = &[0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88];
        let mut padded = vec![0x00, 0x02];
        padded.extend_from_slice(ps);
        padded.push(0x00);
        padded.extend_from_slice(message);

        let n = BigUint::from_bytes_be(&padded);
        let modulus = BigUint::from(1u8) << ((padded.len() - 1) * 8);
        let decoded = DecodedPlaintext::decode(&n, Some(&modulus));
        let output = format_decoded(&decoded);
        assert!(output.contains("pkcs#1 utf8  CTF{pkcs1_v15}"), "{output}");
    }
}
