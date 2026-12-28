use num_bigint::BigUint;

const MAX_DER_ELEMENT_BYTES: usize = 16 * 1024 * 1024;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DerElement {
    pub tag: u8,
    pub class: u8,
    pub constructed: bool,
    pub content: Vec<u8>,
}

pub fn read_der_element(data: &[u8]) -> Option<(DerElement, usize)> {
    if data.len() < 2 || data.len() > MAX_DER_ELEMENT_BYTES {
        return None;
    }

    let tag_byte = data[0];
    let tag = tag_byte & 0x1f;

    if tag == 0x1f {
        return None;
    }

    let class = tag_byte >> 6;
    let constructed = tag_byte & 0x20 != 0;
    let (content_len, length_len) = read_der_length(&data[1..])?;

    let content_start = 1usize.checked_add(length_len)?;
    let content_end = content_start.checked_add(content_len)?;

    if content_end > data.len() {
        return None;
    }

    Some((
        DerElement {
            tag,
            class,
            constructed,
            content: data[content_start..content_end].to_vec(),
        },
        content_end,
    ))
}

fn read_der_length(data: &[u8]) -> Option<(usize, usize)> {
    let first = *data.first()?;

    if first < 0x80 {
        return Some((first as usize, 1));
    }

    let byte_count = (first & 0x7f) as usize;

    if byte_count == 0 || byte_count > std::mem::size_of::<usize>() {
        return None;
    }

    if data.len() < byte_count + 1 || data[1] == 0 {
        return None;
    }

    let mut length = 0usize;

    for &byte in &data[1..=byte_count] {
        length = length.checked_mul(256)?;
        length = length.checked_add(byte as usize)?;
    }

    if length < 128 {
        return None;
    }

    Some((length, byte_count + 1))
}

pub fn der_to_biguint(element: &DerElement) -> Option<BigUint> {
    if element.tag != 2 || element.class != 0 || element.constructed {
        return None;
    }

    let bytes = &element.content;

    if bytes.is_empty() || bytes[0] & 0x80 != 0 {
        return None;
    }

    if bytes.len() > 1 && bytes[0] == 0 && bytes[1] & 0x80 == 0 {
        return None;
    }

    let significant = if bytes.len() > 1 && bytes[0] == 0 {
        &bytes[1..]
    } else {
        bytes
    };

    Some(BigUint::from_bytes_be(significant))
}

pub fn der_to_octet_string(element: &DerElement) -> Option<Vec<u8>> {
    if element.tag != 4 || element.class != 0 || element.constructed {
        return None;
    }

    Some(element.content.clone())
}

pub fn der_to_bit_string(element: &DerElement) -> Option<Vec<u8>> {
    if element.tag != 3 || element.class != 0 || element.constructed {
        return None;
    }

    let content = &element.content;
    let unused_bits = *content.first()?;

    if unused_bits > 7 {
        return None;
    }

    if content.len() == 1 && unused_bits != 0 {
        return None;
    }

    if unused_bits != 0 {
        let last = *content.last()?;
        let mask = (1u8 << unused_bits) - 1;

        if last & mask != 0 {
            return None;
        }
    }

    Some(content.clone())
}

pub fn der_sequence_children(element: &DerElement) -> Option<Vec<DerElement>> {
    if element.tag != 16 || element.class != 0 || !element.constructed {
        return None;
    }

    let mut children = Vec::new();
    let mut offset = 0usize;

    while offset < element.content.len() {
        let (child, consumed) = read_der_element(&element.content[offset..])?;

        if consumed == 0 {
            return None;
        }

        offset = offset.checked_add(consumed)?;
        children.push(child);
    }

    Some(children)
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_traits::Zero;

    #[test]
    fn reads_short_form_length() {
        let data = [0x02, 0x01, 0x2a];
        let (element, consumed) = read_der_element(&data).unwrap();

        assert_eq!(consumed, data.len());
        assert_eq!(element.tag, 2);
        assert_eq!(der_to_biguint(&element), Some(BigUint::from(42u8)));
    }

    #[test]
    fn reads_canonical_long_form_length() {
        let mut data = vec![0x04, 0x81, 0xc8];
        data.extend(std::iter::repeat_n(0u8, 200));

        let (element, consumed) = read_der_element(&data).unwrap();

        assert_eq!(consumed, data.len());
        assert_eq!(element.content.len(), 200);
    }

    #[test]
    fn rejects_oversized_der_input() {
        let mut data = vec![0u8; MAX_DER_ELEMENT_BYTES + 1];
        data[0] = 0x04;
        data[1] = 0x80;
        assert!(read_der_element(&data).is_none());
    }

    #[test]
    fn rejects_indefinite_length() {
        assert!(read_der_element(&[0x04, 0x80, 0x00, 0x00]).is_none());
    }

    #[test]
    fn rejects_non_minimal_long_form() {
        assert!(read_der_element(&[0x02, 0x81, 0x01, 0x2a]).is_none());
        assert!(read_der_element(&[0x02, 0x82, 0x00, 0x80]).is_none());
    }

    #[test]
    fn rejects_high_tag_number_form() {
        assert!(read_der_element(&[0x1f, 0x01, 0x00]).is_none());
    }

    #[test]
    fn rejects_truncated_element() {
        assert!(read_der_element(&[0x02, 0x05, 0x01, 0x02]).is_none());
    }

    #[test]
    fn rejects_negative_integer() {
        let (element, _) = read_der_element(&[0x02, 0x01, 0x80]).unwrap();
        assert!(der_to_biguint(&element).is_none());
    }

    #[test]
    fn rejects_non_minimal_integer() {
        let (element, _) = read_der_element(&[0x02, 0x02, 0x00, 0x2a]).unwrap();
        assert!(der_to_biguint(&element).is_none());
    }

    #[test]
    fn accepts_required_integer_sign_padding() {
        let (element, _) = read_der_element(&[0x02, 0x02, 0x00, 0x80]).unwrap();

        assert_eq!(der_to_biguint(&element), Some(BigUint::from(128u16)));
    }

    #[test]
    fn accepts_zero_integer() {
        let (element, _) = read_der_element(&[0x02, 0x01, 0x00]).unwrap();
        assert_eq!(der_to_biguint(&element), Some(BigUint::zero()));
    }

    #[test]
    fn validates_bit_string_unused_bits() {
        let valid = DerElement {
            tag: 3,
            class: 0,
            constructed: false,
            content: vec![3, 0b1010_1000],
        };

        let invalid = DerElement {
            tag: 3,
            class: 0,
            constructed: false,
            content: vec![3, 0b1010_1001],
        };

        assert!(der_to_bit_string(&valid).is_some());
        assert!(der_to_bit_string(&invalid).is_none());
    }

    #[test]
    fn parses_sequence_children() {
        let data = [0x30, 0x06, 0x02, 0x01, 0x01, 0x02, 0x01, 0x02];
        let (element, consumed) = read_der_element(&data).unwrap();
        let children = der_sequence_children(&element).unwrap();

        assert_eq!(consumed, data.len());
        assert_eq!(children.len(), 2);
        assert_eq!(der_to_biguint(&children[0]), Some(BigUint::from(1u8)));
        assert_eq!(der_to_biguint(&children[1]), Some(BigUint::from(2u8)));
    }
}
