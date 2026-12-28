use std::collections::HashMap;

const MAX_PEM_INPUT_BYTES: usize = 16 * 1024 * 1024;
const MAX_PEM_BLOCKS: usize = 16;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PemBlock {
    pub label: String,
    pub headers: HashMap<String, String>,
    pub contents: Vec<u8>,
}

fn pem_markers(label: &str) -> (String, String) {
    (
        format!("-----BEGIN {label}-----"),
        format!("-----END {label}-----"),
    )
}

pub fn parse_pem_blocks(input: &str) -> Result<Vec<PemBlock>, String> {
    if input.len() > MAX_PEM_INPUT_BYTES {
        return Err("PEM input exceeds the 16 MiB limit".to_owned());
    }

    let lines: Vec<&str> = input.lines().collect();
    let mut blocks = Vec::new();
    let mut index = 0usize;

    while index < lines.len() {
        let line = lines[index].trim();

        if let Some(label) = line
            .strip_prefix("-----BEGIN ")
            .and_then(|value| value.strip_suffix("-----"))
        {
            if label.is_empty()
                || !label
                    .bytes()
                    .all(|byte| byte.is_ascii_uppercase() || byte.is_ascii_digit() || byte == b' ')
            {
                return Err("invalid PEM label".to_owned());
            }

            let (begin_marker, end_marker) = pem_markers(label);

            if line != begin_marker {
                return Err(format!("malformed PEM begin marker: {line}"));
            }

            index += 1;

            let mut headers = HashMap::new();

            while index < lines.len() {
                let header_line = lines[index].trim();

                if header_line.is_empty() {
                    index += 1;
                    break;
                }

                if let Some((key, value)) = header_line.split_once(':') {
                    let key = key.trim();
                    let value = value.trim();

                    if key.is_empty() || value.is_empty() {
                        return Err("invalid PEM header".to_owned());
                    }

                    if headers.insert(key.to_owned(), value.to_owned()).is_some() {
                        return Err(format!("duplicate PEM header: {key}"));
                    }

                    index += 1;
                } else {
                    break;
                }
            }

            let mut encoded = String::new();
            let mut found_end = false;

            while index < lines.len() {
                let body_line = lines[index].trim();

                if body_line == end_marker {
                    found_end = true;
                    index += 1;
                    break;
                }

                if body_line.starts_with("-----BEGIN ") || body_line.starts_with("-----END ") {
                    return Err(format!("unexpected PEM marker: {body_line}"));
                }

                if body_line.bytes().any(|byte| byte.is_ascii_whitespace()) {
                    return Err("whitespace inside PEM data line".to_owned());
                }

                encoded.push_str(body_line);
                index += 1;
            }

            if !found_end {
                return Err(format!("missing PEM end marker for {label}"));
            }

            let contents = base64_decode(&encoded)
                .ok_or_else(|| format!("invalid Base64 in PEM block {label}"))?;

            if contents.is_empty() {
                return Err(format!("empty PEM block: {label}"));
            }

            if blocks.len() >= MAX_PEM_BLOCKS {
                return Err("PEM input contains too many blocks".to_owned());
            }

            blocks.push(PemBlock {
                label: label.to_owned(),
                headers,
                contents,
            });
        } else if line.starts_with("-----END ") {
            return Err(format!("unexpected PEM end marker: {line}"));
        } else if line.starts_with("-----") {
            return Err(format!("malformed PEM marker: {line}"));
        } else {
            index += 1;
        }
    }

    Ok(blocks)
}

fn base64_value(byte: u8) -> Option<u8> {
    match byte {
        b'A'..=b'Z' => Some(byte - b'A'),
        b'a'..=b'z' => Some(byte - b'a' + 26),
        b'0'..=b'9' => Some(byte - b'0' + 52),
        b'+' => Some(62),
        b'/' => Some(63),
        _ => None,
    }
}

fn base64_decode(input: &str) -> Option<Vec<u8>> {
    let bytes = input.as_bytes();

    if bytes.is_empty() || !bytes.len().is_multiple_of(4) {
        return None;
    }

    let mut output = Vec::with_capacity(bytes.len() / 4 * 3);
    let (chunks, remainder) = bytes.as_chunks::<4>();

    if !remainder.is_empty() {
        return None;
    }

    let chunk_count = chunks.len();

    for (index, chunk) in chunks.iter().enumerate() {
        let final_chunk = index + 1 == chunk_count;

        let a = base64_value(chunk[0])?;
        let b = base64_value(chunk[1])?;

        let first = (a << 2) | (b >> 4);
        output.push(first);

        match (chunk[2], chunk[3]) {
            (b'=', b'=') if final_chunk => {
                if b & 0x0f != 0 {
                    return None;
                }
            }
            (c, b'=') if final_chunk => {
                let c = base64_value(c)?;

                if c & 0x03 != 0 {
                    return None;
                }

                output.push((b << 4) | (c >> 2));
            }
            (c, d) => {
                let c = base64_value(c)?;
                let d = base64_value(d)?;

                output.push((b << 4) | (c >> 2));
                output.push((c << 6) | d);
            }
        }
    }

    Some(output)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decodes_base64_padding() {
        assert_eq!(base64_decode("TQ=="), Some(vec![0x4d]));
        assert_eq!(base64_decode("TU0="), Some(vec![0x4d, 0x4d]));
        assert_eq!(base64_decode("TWFu"), Some(b"Man".to_vec()));
    }

    #[test]
    fn rejects_invalid_base64() {
        assert!(base64_decode("!!!!").is_none());
        assert!(base64_decode("TQ=").is_none());
        assert!(base64_decode("TQ==AAAA").is_none());
        assert!(base64_decode("T=AA").is_none());
        assert!(base64_decode("TR==").is_none());
        assert!(base64_decode("TWF=").is_none());
    }

    #[test]
    fn parses_single_block() {
        let input = "-----BEGIN TEST KEY-----\nTWFu\n-----END TEST KEY-----\n";
        let blocks = parse_pem_blocks(input).unwrap();

        assert_eq!(blocks.len(), 1);
        assert_eq!(blocks[0].label, "TEST KEY");
        assert_eq!(blocks[0].contents, b"Man");
    }

    #[test]
    fn parses_headers() {
        let input = concat!(
            "-----BEGIN TEST KEY-----\n",
            "Proc-Type: 4,ENCRYPTED\n",
            "DEK-Info: AES-256-CBC,1234\n",
            "\n",
            "TWFu\n",
            "-----END TEST KEY-----\n"
        );

        let blocks = parse_pem_blocks(input).unwrap();

        assert_eq!(
            blocks[0].headers.get("Proc-Type").map(String::as_str),
            Some("4,ENCRYPTED")
        );
        assert_eq!(
            blocks[0].headers.get("DEK-Info").map(String::as_str),
            Some("AES-256-CBC,1234")
        );
    }

    #[test]
    fn parses_multiple_blocks() {
        let input = concat!(
            "-----BEGIN FIRST KEY-----\nTWFu\n-----END FIRST KEY-----\n",
            "-----BEGIN SECOND KEY-----\nTQ==\n-----END SECOND KEY-----\n"
        );

        let blocks = parse_pem_blocks(input).unwrap();

        assert_eq!(blocks.len(), 2);
        assert_eq!(blocks[0].label, "FIRST KEY");
        assert_eq!(blocks[1].label, "SECOND KEY");
    }

    #[test]
    fn rejects_mismatched_end_marker() {
        let input = "-----BEGIN FIRST KEY-----\nTWFu\n-----END SECOND KEY-----\n";

        assert!(parse_pem_blocks(input).is_err());
    }

    #[test]
    fn rejects_missing_end_marker() {
        let input = "-----BEGIN FIRST KEY-----\nTWFu\n";

        assert!(parse_pem_blocks(input).is_err());
    }

    #[test]
    fn rejects_empty_block() {
        let input = "-----BEGIN FIRST KEY-----\n\n-----END FIRST KEY-----\n";

        assert!(parse_pem_blocks(input).is_err());
    }

    #[test]
    fn rejects_oversized_pem_input() {
        let input = "x".repeat(MAX_PEM_INPUT_BYTES + 1);
        assert!(parse_pem_blocks(&input).is_err());
    }

    #[test]
    fn rejects_duplicate_headers() {
        let input = concat!(
            "-----BEGIN TEST KEY-----\n",
            "Proc-Type: 4,ENCRYPTED\n",
            "Proc-Type: 4,ENCRYPTED\n",
            "\nTWFu\n",
            "-----END TEST KEY-----\n"
        );

        assert!(parse_pem_blocks(input).is_err());
    }
}
