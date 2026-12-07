import Lake
open Lake DSL

/-! ProvableZdr: the theorems about the gate (`program/zdr-gate.elf`) and the llama2.c engine it runs
(`program/runq.elf`), on the LinuxUser model. Pins: PINS.toml and lake-manifest.json.

Generated modules start with the line `/- Generated Lean; do not edit by hand. -/`; generated.sha256
lists them. They are generated from the ELF files in `program/` and are checked in; never edit them.
Lean checks them against those bytes.

The gate's proofs (`ProvableZdr.Gate`) also use the libraries after `ProvableZdr` below: the crypto
proofs P256, Hkdf, AesGcm and Crypto, and the Standards they cite. build.sh builds and checks all of
it from a fresh checkout. -/

package provableZdr where
  leanOptions := #[⟨`autoImplicit, false⟩]

-- The x86 model: the X86, Prelude and Elf libraries.
require x86 from git
  "https://github.com/intrinsic-technologies/lean-x86" @ "v0.0.4"

-- The LinuxUser model of Linux 6.18 (the LinuxUser and LinuxUserPrelude libraries).
require «linux-user» from git
  "https://github.com/intrinsic-technologies/lean-linux-user" @ "v0.0.4"

-- Proofs about the x86 model (X86Proofs).
require x86proofs from git
  "https://github.com/intrinsic-technologies/lean-x86-proofs" @ "v0.0.4.0"

-- Proofs about the LinuxUser model (LinuxUserProofs).
require «linux-user-proofs» from git
  "https://github.com/intrinsic-technologies/lean-linux-user-proofs" @ "v0.0.4.0"

/-- The ELF files (embedded with `include_chunked_bytes`), so that byte changes rebuild the
definitions that use them. -/
input_dir elfs where
  path := "program"
  filter := .extension "elf"

/-- The generated code-section files (embedded by the generated modules). -/
input_dir liftBins where
  path := "ProvableZdr"
  filter := .extension "bin"

@[default_target]
lean_lib ProvableZdr where
  needs := #[elfs, liftBins]

/-! The gate's libraries. Standards, P256, Hkdf and AesGcm are checked with Lean's default autoImplicit
(true), every other library with the package's `autoImplicit false`.

A library owns a module if a root is a prefix of its name or a glob matches it. The crypto
libraries' modules are not all below their roots (P256.Spec, Crypto.BlockRows, ...), so each library
also has `globs := #[.submodules N]`: every module under its directory is its own. -/

/-- Standards used by the gate's machine-code contracts. -/
lean_lib Standards where
  leanOptions := #[⟨`autoImplicit, true⟩]

/-- The extracted P256 code and data sections (embedded with `include_chunked_bytes`). -/
input_dir p256Image where
  path := "P256/Spec/Program/Extracted"
  filter := .extension "bin"

lean_lib P256 where
  roots := #[`P256.Statements, `P256.Gate, `P256.Proofs]
  globs := #[.submodules `P256]
  leanOptions := #[⟨`autoImplicit, true⟩]
  needs := #[p256Image]

input_dir hkdfImage where
  path := "Hkdf/Spec/Program/Extracted"
  filter := .extension "bin"

lean_lib Hkdf where
  roots := #[`Hkdf.Spec, `Hkdf.Contracts]
  globs := #[.submodules `Hkdf]
  leanOptions := #[⟨`autoImplicit, true⟩]
  needs := #[hkdfImage]

input_dir aesGcmImage where
  path := "AesGcm/Spec/Program/Extracted"
  filter := .extension "bin"

lean_lib AesGcm where
  roots := #[`AesGcm.Spec, `AesGcm.Contracts, `AesGcm.Gate, `AesGcm.Proofs]
  globs := #[.submodules `AesGcm]
  leanOptions := #[⟨`autoImplicit, true⟩]
  needs := #[aesGcmImage]

/-- RAM and decoder compatibility shared by gate crypto proof ports. -/
lean_lib Crypto where
  roots := #[`Crypto.Compat.Accumulator, `Crypto.Compat.FrameMemory, `Crypto.Compat.MemoryAgreement,
    `Crypto.Compat.Neg, `Crypto.Compat.Ram, `Crypto.Compat.Refine.Lemma.Frame,
    `Crypto.Compat.Refine.Tactic, `Crypto.MarkedBlock, `Crypto.TraceWeaken]
  globs := #[.submodules `Crypto]
