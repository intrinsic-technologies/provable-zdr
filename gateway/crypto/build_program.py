"""Builds one wrapper program: its static library, then the ELF linked at its fixed layout.

`run` and `build_program` are copied unchanged from scripts/extract.py of the source repository
(README.md). They expect that repository's layout. gate-images.py therefore copies this file to
WORK/scripts/build_program.py, layout.ld to WORK/scripts/layout.ld and each program to
WORK/<Name>/program/, where WORK is its output directory, and loads this file from there. ROOT is
then WORK: Cargo's home is WORK/.cache/cargo, and every path that reaches the compiler is remapped,
so the result does not depend on where WORK is.
"""

import json
import os
from pathlib import Path
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS = ROOT / "scripts"


def run(command, cwd=ROOT, env=None, capture=False):
    print("+", " ".join(str(part) for part in command), flush=True)
    result = subprocess.run(command, cwd=cwd, env=env, check=True, text=True,
                            stdout=subprocess.PIPE if capture else None)
    return result.stdout


def build_program(program, cache, entries):
    """Builds the wrapper's static library and links the ELF that the extractor reads."""
    cargo_config = program / ".cargo/config.toml"
    if cargo_config.is_file() and any("rustflags" in table for table in
                                      tomllib.loads(cargo_config.read_text()).get("target", {}).values()):
        raise RuntimeError(f"{cargo_config.relative_to(ROOT)}: set flags in [build] rustflags, not [target.*]")
    cargo_home = ROOT / ".cache/cargo"
    env = {key: value for key, value in os.environ.items() if key not in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS")}
    env["CARGO_HOME"] = str(cargo_home)
    # Panic locations embed source paths in read-only data; remap them so that extraction does
    # not depend on the checkout or Cargo home location. Cargo appends these to the crate's flags.
    # With the `rust-src` component installed, rustc resolves standard library paths to the local
    # sysroot instead of `/rustc/<commit>`; map them back so the component makes no difference.
    target = cache / "target"
    sysroot = run(["rustc", "--print", "sysroot"], cwd=program, env=env, capture=True).strip()
    commit = next(line.split(": ", 1)[1] for line in
                  run(["rustc", "-vV"], cwd=program, env=env, capture=True).splitlines()
                  if line.startswith("commit-hash: "))
    remap = [f"--remap-path-prefix={cargo_home}=/cargo", f"--remap-path-prefix={target}=/target",
             f"--remap-path-prefix={program}=/program",
             f"--remap-path-prefix={sysroot}/lib/rustlib/src/rust=/rustc/{commit}"]
    messages = run(["cargo", "build", "--locked", "--release", "--message-format=json-render-diagnostics",
                    "--target-dir", str(target),
                    "--config", f"build.rustflags = {json.dumps(remap)}"], cwd=program, env=env, capture=True)
    libraries = [path for line in messages.splitlines() if line.startswith("{")
                 for message in [json.loads(line)] if message.get("reason") == "compiler-artifact"
                 and "staticlib" in message["target"]["crate_types"]
                 for path in message["filenames"] if path.endswith(".a")]
    if len(libraries) != 1:
        raise RuntimeError(f"Expected one static library from {program}, found {libraries}")
    layout = program / "layout.ld"
    if not layout.is_file():
        layout = SCRIPTS / "layout.ld"
    elf = cache / "program.elf"
    symbols = [argument for symbol in entries for argument in ("--undefined", symbol)]
    run(["ld", "--gc-sections", "--no-undefined", "--fatal-warnings", "-T", layout,
         "--entry", entries[0], *symbols, libraries[0], "-o", elf])
    return elf
