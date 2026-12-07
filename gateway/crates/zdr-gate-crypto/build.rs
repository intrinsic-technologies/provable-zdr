//! Export the verified image object and SECTIONS fragment to the final binary.
use std::{env, fs, path::PathBuf, process::Command};

fn main() {
    let record = "../../crypto/images.json";
    println!("cargo::rerun-if-changed={record}");
    println!("cargo::rerun-if-changed=tools/gate-images.py");
    println!("cargo::rerun-if-changed=tools/check-gate.py");
    println!("cargo::rerun-if-changed=../../crypto");
    println!("cargo::rerun-if-env-changed=ZDR_GATE_IMAGES");
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let images = if let Some(path) = env::var_os("ZDR_GATE_IMAGES") {
        let path = PathBuf::from(path).canonicalize().expect("ZDR_GATE_IMAGES");
        for name in ["crypto-images.json", "images.o", "images.ld"] {
            println!("cargo::rerun-if-changed={}", path.join(name).display());
        }
        path
    } else {
        let path = out.join("images");
        let status = Command::new("python3")
            .arg("tools/gate-images.py")
            .arg(&path)
            .env_remove("CARGO_MAKEFLAGS")
            .env_remove("RUSTUP_TOOLCHAIN")
            .status()
            .expect("run gate-images.py");
        assert!(status.success(), "building the crypto images failed");
        path
    };
    let verified = Command::new("python3")
        .args(["tools/check-gate.py", "--objects"])
        .arg(&images)
        .arg(record)
        .arg(&out)
        .status()
        .expect("inspect image object and linker script");
    assert!(verified.success(), "gate image verification failed");
    println!("cargo::metadata=dir={}", images.display());
    // The bare-metal gate supplies its own top-level script (INCLUDE images.ld)
    // and passes images.o to its final link. Linux unit tests use the system script.
    if env::var("CARGO_CFG_TARGET_OS").unwrap() == "linux" {
        let script = out.join("test-images.ld");
        fs::write(
            &script,
            format!(
                "SECTIONS {{\n{}\n\
                 ASSERT(ADDR(.text) >= 0x400000 && ADDR(.bss) >= 0x400000, \"test code or stack overlaps P256\")\n\
                 }} INSERT AFTER .bss;\n",
                fs::read_to_string(images.join("images.ld")).unwrap()
            ),
        )
        .unwrap();
        println!("cargo::rustc-link-arg=-T{}", script.display());
        println!(
            "cargo::rustc-link-arg={}",
            images.join("images.o").display()
        );
    }
}
