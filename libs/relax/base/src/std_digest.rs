//! Binary/std compatibility: SHA-256 of sorted UTF-8 relative paths and exact file bytes.
//! Shared with the compiler build script. Length prefixes make the encoding unambiguous;
//! neither checkout location, mtimes, nor the repository's other files affect the digest.
pub fn digest(files: Vec<(String, Vec<u8>)>) -> String {
    let mut bytes = Vec::new();
    visit_bytes(files, |part| bytes.extend_from_slice(part));
    crate::sha256::sha256_hex(&bytes)
}

/// Keep build-time and streaming callers on exactly the same tree encoding.
pub fn visit_bytes(mut files: Vec<(String, Vec<u8>)>, mut feed: impl FnMut(&[u8])) {
    files.sort_by(|a, b| a.0.cmp(&b.0));
    feed(b"relax-std-tree-v1\0");
    for (path, data) in files {
        feed(&(path.len() as u64).to_le_bytes());
        feed(path.as_bytes());
        feed(&(data.len() as u64).to_le_bytes());
        feed(&data);
    }
}
