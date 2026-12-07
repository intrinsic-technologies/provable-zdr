//! zdr-client CLI: the gate client (README.md section 10).
//!
//!   zdr-client seal-weights FILE|- STORE NEW_PRIVATE_CREDENTIAL
//!   zdr-client session URL AUDITOR_KEY SIGNED_RECORD CREDENTIAL [SYS_FILE USER_FILE NEW_FRAME]...
//!   zdr-client replay [--cutoff-ms N] RUNQ WEIGHTS TOKENIZER SYS_FILE USER_FILE FRAME
//!   zdr-client answer FRAME
//!
//! Exit status: 0 ok; 1 the command failed; 2 no command, or one that does not exist.

use std::ffi::OsString;

fn main() {
    if cfg!(feature = "dev-unsigned") {
        eprintln!("!!! WARNING: this zdr-client was built with the dev-unsigned feature. It accepts UNSIGNED QEMU documents. Never use it for real requests. !!!");
    }
    if cfg!(feature = "test-hooks") {
        eprintln!("!!! WARNING: this zdr-client was built with the test-hooks feature. It pins the TEST CA root in place of AWS Nitro Root-G1, and seal-weights writes two small chunks. Never use it for real requests. !!!");
    } else if cfg!(feature = "test-ca") {
        eprintln!("!!! WARNING: this zdr-client was built with the test-ca feature. It contains the test CA code and is not a release build (its commands still pin AWS Nitro Root-G1). Never use it for real requests. !!!");
    }
    let argv: Vec<OsString> = std::env::args_os().skip(1).collect();
    if matches!(argv.first().and_then(|s| s.to_str()), Some("session" | "seal-weights" | "replay" | "answer")) {
        if let Err(e) = zdr_client::gate::cli(&argv) {
            eprintln!("zdr-client: {e}");
            std::process::exit(1);
        }
        return;
    }
    eprintln!("usage: zdr-client seal-weights|session|replay|answer ... (see the source header or docs/gate/SPEC.md §8.2)");
    std::process::exit(2);
}
