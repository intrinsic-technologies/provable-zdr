import LinuxUser
import LinuxUserPrelude
import ProvableZdr.Ladder
import ProvableZdr.Spec.Llama2c.RecordedTty

/-!
# Spec: constants, the wire shape, argv, and the published deployment record

docs/THEOREMS.md sections A1-A3b and E, written against lean-x86 v0.0.3 and the vendored Ladder.
Every statement is generic in a `PublicConfig` and an ELF file (`…For`, THEOREMS.md section E);
the named statements of the stories260K engine (`ProvableZdr.Spec.Engine`) and the bigram proof
(`ProvableZdr.Spec.Bigram`) instantiate them. Adaptations against THEOREMS.md are listed in
docs/status/proofs.md ("Spec adaptations").

Spec modules import lean-x86 (`LinuxUser`, `LinuxUserPrelude`, `X86.Decode`) and `ProvableZdr.Ladder`
only; never X86Proofs, LinuxUserProofs or generated files.
-/

namespace ProvableZdr.Spec

open LinuxUser LinuxUserPrelude

/-- The platform every statement loads and steps on. -/
abbrev P : Machine.Platform := Machine.Profile.platform

/-! ## A1. Release constants shared by zdr-engine and zdr-bigram (spec/INTERFACES.md §1) -/

/-- The request line: "ZQ1 " ++ "100" ++ 2 + 16 + 8 + 64*4 hex ++ [0x0a]. -/
def lineLen : Nat := 290
/-- The frame: "ZR1" ++ status ++ 8 hex ++ 256*4 hex ++ [0x0a]. -/
def respLen : Nat := 1037
/-- The engine's read buffer and count: 4096 (LinuxUser/Tty.lean:63). -/
def reqBufLen : Nat := Tty.inputBufferSize
/-- The longest argv string, without its NUL: 131071 (LinuxUser/Loader/Executable.lean:39). -/
def chunkLen : Nat := Loader.maxArgStrlen - 1
def bytesPerWord : Nat := 5
/-- 26214 words per chunk. -/
def wordsPerChunk : Nat := chunkLen / bytesPerWord
/-- 260,032 weights + 2,048 RoPE floats (probe value, frozen with the model shape at M2). -/
def nWords : Nat := 262080
/-- = ceil(nWords / wordsPerChunk). -/
def nChunks : Nat := 10
/-- 26214 words each, the last 26154. -/
def chunkLens : List Nat := List.replicate 9 131070 ++ [130770]
/-- 1,310,400. -/
def weightLen : Nat := chunkLens.sum
/-- The stack the engine's fixed use needs below the entry RSP. -/
def stackBytes : Nat := 16384

/-! ## E. The public configuration (THEOREMS.md section E) -/

/-- What a release publishes about an engine. `stepBound` is used only by the optional step-bound
clause (decision D15 (c)); nothing in `ZeroDataRetentionFor` reads it. -/
structure PublicConfig where
  elfSize : Nat
  respLen : Nat
  lineLen : Nat
  weightLen : Nat
  nChunks : Nat
  inBuf : Nat
  outBuf : Nat
  stackBytes : Nat
  stepBound : Nat
  chunkLens : List Nat

/-! ## A2. Wire format and weights -/

/-- Lower-case hex digits. -/
def hexDigit (b : UInt8) : Bool := (0x30 ≤ b && b ≤ 0x39) || (0x61 ≤ b && b ≤ 0x66)

/-- A frame of `len` bytes: "ZR1", a status digit '0' or '1', hex digits, and a final newline. -/
def FrameShapedOf (len : Nat) (r : List UInt8) : Prop :=
  r.length = len ∧ r.take 3 = "ZR1".toUTF8.toList ∧ (r.getD 3 0 = 0x30 ∨ r.getD 3 0 = 0x31) ∧
  (∀ b ∈ (r.drop 4).dropLast, hexDigit b = true) ∧ r.getLast? = some 0x0a

/-- THEOREMS.md A2 `FrameShaped`, at the configuration's frame length. -/
def FrameShapedFor (cfg : PublicConfig) (r : List UInt8) : Prop := FrameShapedOf cfg.respLen r

/-- THEOREMS.md A2 `FrameShaped` (respLen 1037). -/
def FrameShaped (r : List UInt8) : Prop := FrameShapedOf respLen r

/-- The weights an argument vector carries, if it has the configuration's shape: exactly
`cfg.nChunks` strings after argv[0], with lengths `cfg.chunkLens`. -/
def weightsOfFor (cfg : PublicConfig) (argv : List (List UInt8)) : Option (List UInt8) :=
  if argv.length = cfg.nChunks + 1 ∧ (argv.drop 1).map List.length = cfg.chunkLens then
    some (argv.drop 1).flatten
  else none

/-- What the loader needs of the weights (used only by DeployLaunchOk). -/
def WeightsOkFor (cfg : PublicConfig) (w : List UInt8) : Prop :=
  w.length = cfg.weightLen ∧ ∀ b ∈ w, b ≠ 0

/-- A request line the tty can hold as its one input line: non-empty, at most `reqBufLen` bytes,
ending in its only newline. -/
def LineOk (line : List UInt8) : Prop :=
  0 < line.length ∧ line.length ≤ reqBufLen ∧ line.getLast? = some 0x0a ∧ 0x0a ∉ line.dropLast

/-! ## A3b. The published deployment record (zdr-seal reproduces it field by field; M3) -/

/-- The devpts tty the engine's fds 0 and 1 are on. (`TtyId` is `Nat` at the pin.) -/
def deployTty : TtyId := 0

/-- `w` cut into consecutive pieces of the given lengths. -/
def chunksBy : List Nat → List UInt8 → List (List UInt8)
  | [], _ => []
  | n :: ns, w => w.take n :: chunksBy ns (w.drop n)

/-- argv = ["zdr-engine", chunk₁, …, chunkₙ], no environment, execfn "/dev/fd/3" (execveat on the
sealed memfd with AT_EMPTY_PATH). -/
def deployInputFor (cfg : PublicConfig) (w : List UInt8) : Loader.Input :=
  ⟨"zdr-engine".toUTF8.toList :: chunksBy cfg.chunkLens w, [], "/dev/fd/3".toUTF8.toList⟩

/-- A resource limit with equal soft and hard values. -/
def fixedLimit (value : Nat) : ResourceLimit := ⟨BitVec.ofNat 64 value, BitVec.ofNat 64 value⟩

/-- `RLIMIT_CORE` (include/uapi/asm-generic/resource.h); the pin names no constant for it. -/
def RLIMIT_CORE : Nat := 4

/-- RLIMIT_AS at deployment: 64 MiB. Set by zdr-seal (ENGINE_AS). It
admits the engine's 1.33 MiB .bss, its text and the 1.31 MB argv with the stack. -/
def deployAsLimit : Nat := 64 * 1024 * 1024
/-- RLIMIT_DATA at deployment: 16 MiB (zdr-seal, ENGINE_DATA). -/
def deployDataLimit : Nat := 16 * 1024 * 1024
/-- RLIMIT_STACK at deployment: 16 MiB, so the argument limit is 4 MiB (Layout.lean:130-131). -/
def deployStackLimit : Nat := 16 * 1024 * 1024

/-- Linux resource numbers 0–15, with equal soft and hard limits. Source for the five explicit
launcher settings: `spawn_engine`, gateway/crates/zdr-seal/src/lib.rs (the named M3 rows).
The other eleven come from the "other resource limits" row of
evidence/m3/guest/deploylaunch-fields-guest-privileged-slave-no-cloexec.json. In that guest
NPROC and SIGPENDING depend on guest memory size. -/
def deployLimits : ResourceLimits :=
  -- M3: CPU (0), FSIZE (1), RSS (5), LOCKS (10) and RTTIME (15) are RLIM_INFINITY.
  ResourceLimits.unlimited
    |>.insert RLIMIT_DATA (fixedLimit deployDataLimit)   -- spawn_engine: ENGINE_DATA
    |>.insert RLIMIT_STACK (fixedLimit deployStackLimit) -- spawn_engine: ENGINE_STACK
    |>.insert RLIMIT_CORE (fixedLimit 0)                 -- spawn_engine: RLIMIT_CORE
    |>.insert 6 (fixedLimit 1953)                        -- M3: NPROC
    |>.insert RLIMIT_NOFILE (fixedLimit 2)               -- spawn_engine: ENGINE_NOFILE
    |>.insert RLIMIT_MEMLOCK (fixedLimit 8388608)        -- M3: MEMLOCK
    |>.insert RLIMIT_AS (fixedLimit deployAsLimit)       -- spawn_engine: ENGINE_AS
    |>.insert RLIMIT_SIGPENDING (fixedLimit 1953)        -- M3: SIGPENDING
    |>.insert 12 (fixedLimit 819200)                     -- M3: MSGQUEUE
    |>.insert 13 (fixedLimit 0)                          -- M3: NICE
    |>.insert 14 (fixedLimit 0)                          -- M3: RTPRIO

/-- Open-file description 0: the pty slave, opened O_RDWR (status 2), blocking. -/
def deployTtyFile : OpenFile := { target := .tty deployTty, offset := 0, status := 2 }

/-- Open-file description 1: the sealed engine memfd, status O_RDWR (2), as `memfd_create` makes it
(spec/INTERFACES.md §11 r2; M3 mismatch M4). The model has no memfd target; it is an `.external`
description, held only by fd 3, close-on-exec, which `Loader.closeOnExec` erases
(LinuxUser/Loader.lean:139-147). -/
def deployMemfdFile : OpenFile := { target := .external, offset := 0, status := 2 }

/-- fds 0 and 1 → description 0 (not close-on-exec); fd 3 → description 1 (close-on-exec). -/
def deployDescriptors : FileTable :=
  { descriptors := ((({} : Std.TreeMap DescriptorNumber DescriptorEntry compare).insert 0
        { openFileId := 0, closeOnExec := false }).insert 1
        { openFileId := 0, closeOnExec := false }).insert 3
        { openFileId := 1, closeOnExec := true }
    highWaterMark := 4 }

def deployOpenFiles : OpenFileTable :=
  { openFiles := (({} : Std.TreeMap OpenFileId OpenFile compare).insert 0 deployTtyFile).insert 1
      deployMemfdFile
    nextOpenFile := 2 }

/-- The canonical input queue after zdr-sess writes zdr-wire's `render_line` and zdr-seal observes
the complete line with TIOCINQ. `LineOk` requires its final LF. LinuxUser.Tty.line? recognizes
the boundary tag and returns that LF as the final byte of the read. -/
def lineEntries (line : List UInt8) : List Tty.Input :=
  line.dropLast.map .byte ++ [.lineEnd 0x0a]

/-- The guest's /dev/pts/0, fd 0 in evidence/m3/guest/recordings/engine-s01.jsonl.xz.
zdr-init mounts a fresh devpts with mode=0600 and starts zdr-seal as root. zdr-seal opens
the pty before dropping credentials in the engine child. -/
def deploySlaveNode : Tty.Node :=
  { device := 12, inode := 3, linkCount := 1, mode := 0o600, owner := 0, group := 0,
    deviceNumber := ⟨136, 0⟩ }

/-- TCGETS bytes of that descriptor. zdr-seal sets iflag and oflag to zero and lflag to ICANON.
The unchanged control flags, line discipline and 19 control characters come from the guest. -/
def deployTermios : Tty.Termios :=
  { inputFlags := 0, outputFlags := 0, controlFlags := 0xbf, localFlags := Tty.Termios.ICANON,
    line := 0, controlCharacters := [3, 28, 127, 21, 4, 0, 1, 0, 17, 19, 26, 0, 18, 15, 23, 22, 0, 0, 0] }

def deploySlave (line : List UInt8) : Tty :=
  { node := .known deploySlaveNode, termios := .known deployTermios, input := lineEntries line }

/-- The pty slave shared by fd 0 and fd 1. -/
def deployTtys (line : List UInt8) : Std.TreeMap TtyId Tty compare :=
  ({} : Std.TreeMap TtyId Tty compare).insert deployTty (deploySlave line)

/-- The published deployment record (THEOREMS.md A3b). Inherited: parentTgid = some parent; one
tty `deployTty` whose input holds `line`; fds 0 and 1 → one O_RDWR, blocking description on it;
fd 3 → the sealed engine memfd, close-on-exec, held by no other descriptor; uid/gid 65534, no
capabilities, no_new_privs set (spec/INTERFACES.md §11 r2; M3 mismatch M2), empty signal mask, no
ignored signals; RLIMIT_STACK 16 MiB, RLIMIT_NOFILE 2,
RLIMIT_CORE 0, RLIMIT_AS and RLIMIT_DATA at the published values. Host: vdso false, rseq true,
compatBrk false, legacyLayout false, personality 0, binfmtMisc false, mappable true, overcommit 1,
pku false.

Kernel and processor values: those of the deployed kernel, Linux 6.18.57 with
image/kernel/configs/zdr*.config, as measured in the QEMU nitro-enclave guest
(docs/status/m3.md, M5-M7; docs/ERRATA.md row 20; evidence/m3/guest/):
- `rseqFeatureSize` 28: `AT_RSEQ_FEATURE_SIZE` is `offsetof(struct rseq, end)`
  (fs/binfmt_elf.c:288), and 6.18.57's struct rseq ends after `mm_cid` (include/uapi/linux/rseq.h).
  It was 32, from lean-x86's Configuration comment (M5).
- `minSigStackSize` 0xb90 (2960): `AT_MINSIGSTKSZ`, init_sigframe_size under the enclave config
  (no CONFIG_IA32_EMULATION) with `nopku` (XSAVE features 0xe7), on QEMU `-cpu host` (AMD EPYC
  4564P). It was 0xd30, the Ubuntu 6.8 dev host's value (M6). **It depends on the CPU: the m7a value
  must be re-measured on AWS** (as must hwcap and hwcap2, which agree on this CPU).
- `dacMmapMinAddr` 4096: CONFIG_DEFAULT_MMAP_MIN_ADDR=4096 and no cmdline sysctl (M7; it was the dev
  host's 0x10000). `host.lsmMmapMinAddr` is `some 0`: CONFIG_LSM_MMAP_MIN_ADDR depends on
  SECURITY_SELINUX, which the configs cannot enable (no SECURITY_NETWORK), so security/min_addr.c
  sets `mmap_min_addr = dac_mmap_min_addr`, which is the model's `max 4096 0`. -/
def deployLaunch (parent : Nat) (line : List UInt8) : Loader.Launch :=
  { dacMmapMinAddr := 4096, stackGuardGap := 256 * BackingStore.pageSize
    hwcap := 0x178bfbff, hwcap2 := 2
    minSigStackSize := 0xb90  -- m7a: to be re-measured on AWS (CPU-dependent)
    rseqFeatureSize := 28, rseqAlign := 32
    host := { vdso := false, compatBrk := false, legacyLayout := false, personality := 0
              binfmtMisc := false, mappable := true, overcommit := 1, pku := false, rseq := true
              lsmMmapMinAddr := some 0
              -- image/kernel/configs/zdr.config disables CONFIG_VIRTUALIZATION (KVM_GUEST
              -- enables guest support). LinuxUser/Kvm.lean, HostConfig: no host vCPUs or SMM.
              -- CONFIG_BPF_SYSCALL and CONFIG_BPF_JIT are disabled. LinuxUser/Loader/
              -- Configuration.lean models net.core.bpf_jit_enable and bpf_jit_harden: both 0.
              kvm := ⟨0, false⟩, bpfJitEnable := 0, bpfJitHarden := 0 }
    uid := 65534, euid := 65534, gid := 65534, egid := 65534, secure := false, rawio := false
    inherited :=
      { descriptors := deployDescriptors, openFiles := deployOpenFiles, ttys := deployTtys line
        limits := deployLimits, parentTgid := some (BitVec.ofNat 32 parent)
        capabilities := {}, blockedSignals := 0, ignoredSignals := 0, noNewPrivs := true } }

/-- THEOREMS.md E `deployLaunchFor`: the record depends on no configuration constant (its limits
are the published ones for every engine of this ABI). -/
def deployLaunchFor (_cfg : PublicConfig) (parent : Nat) (line : List UInt8) : Loader.Launch :=
  deployLaunch parent line

end ProvableZdr.Spec
