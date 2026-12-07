//! Prints, as JSON, the measurements that aws-nitro-enclaves-image-format's own EifReader computes
//! for an EIF (the `nitro-cli describe-eif` code path), plus its CRC verdict. Used only to
//! cross-check zdr-pcr; never trusted on an operator-supplied EIF.
use aws_nitro_enclaves_image_format::utils::eif_reader::EifReader;

fn main() {
    let path = std::env::args().nth(1).expect("usage: zdr-pcr-aws-xcheck EIF");
    let mut r = EifReader::from_eif(path.clone()).unwrap_or_else(|e| {
        eprintln!("EifReader::from_eif: {e}");
        std::process::exit(1)
    });
    let crc_ok = r.check_crc();
    let m = r.get_measurements().unwrap_or_else(|e| {
        eprintln!("get_measurements: {e}");
        std::process::exit(1)
    });
    let out = serde_json::json!({
        "tool": "aws-nitro-enclaves-image-format EifReader (rev 5bf1c75115160429a9e1a7575336f77e5808c79a)",
        "eif": path,
        "crc_ok": crc_ok,
        "measurements": m,
    });
    println!("{}", serde_json::to_string_pretty(&out).unwrap());
}
