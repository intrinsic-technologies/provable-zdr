import Prelude.Bytes.Include
import ProvableZdr.Spec.Basic

/-!
# Spec v4: release constants, inputs and the deployment record (llama2.c `runq`)

The statement for Karpathy's unmodified llama2.c `runq.c` (`third_party/llama2.c`, `350e04f`),
statically linked with musl 1.2.6 (D-L12), running Llama 2 7B Chat exported to Q8_0 by llama2.c's
`export.py --version 2`. Design: `docs/status/llama2c-claim-design.md` (§1 inputs, §4 statement);
adopted decisions D-L1–D-L12: `docs/status/llama2c-plan.md` §3; launch choices L1–L3 and F1:
`docs/status/llama2c-model-coverage.md`. Mapping and deviations: `docs/status/llama2c-spec.md`.

This module fixes what the launch fixes:
- A1: the release constants (steps, the output bound, the checkpoint header and its Q8_0 length);
- A2: the inputs the theorem quantifies over (the checkpoint body, the two prompt lines) and the
  1,025 bytes zdr-sess writes to the pty;
- A3b: the published deployment record (`deployLaunchL2`), the record zdr-seal must reproduce.

The engine bytes are not fixed here: they are frozen later (P1), so every statement takes them as
a parameter (`ProvableZdr.Spec.Llama2c.TtyLaunch`). Today's Spec (`ProvableZdr.Spec.Basic`, `ProvableZdr.Spec.Statements`)
is imported, not changed; its tty record, termios, slave node and host configuration are reused.

Spec modules import lean-x86 and `ProvableZdr.Ladder` only (through `ProvableZdr.Spec.*`).
-/

namespace ProvableZdr.Spec.Llama2c

open LinuxUser LinuxUserPrelude ProvableZdr.Spec

/-! ## A1. Release constants -/

/-- `-n 512` (D-L3): chat mode makes exactly this many forward passes on every run. -/
def nSteps : Nat := 512

/-- The longest piece `decode` can print: the tokenizer's `max_token_length`, 27 (design §3.2,
§A.3; checked against `tokBytes` in `Llama2c.Tests`). -/
def maxPiece : Nat := 27

/-- The bound on the bytes the engine writes, fds 1 and 2 together (design §3.2): at most 50 at
position 0 (`Enter system prompt (optional): `, `User: `, `Assistant: `, one byte), at most
`maxPiece` at each later position, and the final newline: `27 * N + 24` = 13,848 at N = 512. -/
def outMax : Nat := maxPiece * nSteps + 24

/-- The stack the engine's fixed use needs below the entry RSP (design §4.2: chat mode's frames
are a few KiB; `fmt_fp` is not reached). Changeable until the binary is frozen. -/
def engineStackBytes : Nat := 65536

/-! ### The checkpoint header (runq.c version 2, `read_checkpoint`, runq.c:219-248) -/

/-- runq.c's `Config` and the two flags after it, as `export.py --version 2` writes them. -/
structure CkptConfig where
  magic : Nat
  version : Nat
  dim : Nat
  hiddenDim : Nat
  nLayers : Nat
  nHeads : Nat
  nKvHeads : Nat
  vocabSize : Nat
  seqLen : Nat
  sharedClassifier : Nat
  groupSize : Nat
  deriving DecidableEq

/-- Llama-2-7b-chat-hf through `export.py --version 2`: magic "ak42", version 2, dim 4096,
hidden_dim 11008, 32 layers, 32 heads, 32 kv heads, vocab 32000, max_seq_len 4096 (D-L4: the
stock value), an unshared classifier, group size 64. -/
def releaseConfig : CkptConfig :=
  { magic := 0x616b3432, version := 2, dim := 4096, hiddenDim := 11008, nLayers := 32
    nHeads := 32, nKvHeads := 32, vocabSize := 32000, seqLen := 4096, sharedClassifier := 0
    groupSize := 64 }

/-- The header's size for version 2 (`header_size`, runq.c:232). -/
def hdrLen : Nat := 256

/-- `n` as four little-endian bytes (`struct.pack('I'|'i', n)` for `n < 2^31`). -/
def le32 (n : Nat) : List UInt8 :=
  [n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216 % 256].map UInt8.ofNat

/-- The 256 header bytes `export.py --version 2` writes for `c`: magic and version (uint32 and
int32), the seven `Config` ints, the shared-classifier byte, the group size, then zeros to 256. -/
def headerOf (c : CkptConfig) : List UInt8 :=
  let fields := le32 c.magic ++ le32 c.version ++
    ([c.dim, c.hiddenDim, c.nLayers, c.nHeads, c.nKvHeads, c.vocabSize, c.seqLen].flatMap le32) ++
    [UInt8.ofNat c.sharedClassifier] ++ le32 c.groupSize
  fields ++ List.replicate (hdrLen - fields.length) 0

/-- The release header (design §1.1, row `/m`). -/
def header : List UInt8 := headerOf releaseConfig

/-- One `init_quantized_tensors` tensor of `n` int8 values (runq.c:184-197): the values, then
`n / GS` f32 scale factors. -/
def q80Bytes (groupSize n : Nat) : Nat := n + 4 * (n / groupSize)

/-- The bytes `memory_map_weights` (runq.c:199-219) lays out after the header for `c`, in its
order: the f32 RMSNorm weights (`rms_att`, `rms_ffn`: `n_layers * dim` each; `rms_final`: `dim`),
then the Q8_0 tensors `q_tokens` (`vocab * dim`), per layer `wq`, `wk`, `wv`, `wo`
(`dim * (heads * head_size)` or `dim * (kv_heads * head_size)`), `w1`, `w2`, `w3`
(`dim * hidden_dim`), and `wcls` (`dim * vocab`) unless the classifier is shared. -/
def bodyLenOf (c : CkptConfig) : Nat :=
  let headSize := c.dim / c.nHeads
  let q := q80Bytes c.groupSize
  4 * (2 * c.nLayers * c.dim + c.dim) +
  q (c.vocabSize * c.dim) +
  c.nLayers * (q (c.dim * (c.nHeads * headSize)) + q (c.dim * (c.nKvHeads * headSize)) +
    q (c.dim * (c.nKvHeads * headSize)) + q ((c.nHeads * headSize) * c.dim)) +
  c.nLayers * (q (c.dim * c.hiddenDim) + q (c.hiddenDim * c.dim) + q (c.dim * c.hiddenDim)) +
  (if c.sharedClassifier = 0 then q (c.dim * c.vocabSize) else 0)

/-- The checkpoint body's length: every byte after the header (7,160,348,672). -/
def bodyLen : Nat := bodyLenOf releaseConfig

/-- The checkpoint's length: exactly what the header implies, with no trailing bytes
(7,160,348,928; design §1.2 row 7; checked in `Llama2c.Tests`). -/
def ckptLen : Nat := hdrLen + bodyLen

/-- The checkpoint file's bytes for a body. -/
def ckptBytes (body : List UInt8) : List UInt8 := header ++ body

/-- What the theorem quantifies over in the checkpoint: every body of the published length
(D-L10). The weights are free. -/
def BodyOk (body : List UInt8) : Prop := body.length = bodyLen

/-! ### The tokenizer (`/t`) -/

/-- The exact bytes of `third_party/llama2.c/tokenizer.bin` (llama2.c `350e04f`), copied next to
this file so that Lake tracks it (the `liftBins` input of `lakefile.lean`). -/
def tokBytes : Prelude.Bytes.Chunked := include_chunked_bytes "tokenizer.bin"

/-- Its length: 433,869 bytes (checked in `Llama2c.Tests`). -/
def tokLen : Nat := 433869

/-- Its SHA-256, for the record (Lean does not recompute it; `sha256sum` of `tokBytes`' source
file and of `third_party/llama2.c/tokenizer.bin` must give this). -/
def tokSha256 : String := "50a52ef822ee9e83de5ce9d0be0a025a773d019437f58b5ff9dcafb063ece361"

/-! ### argv (D-L1, D-L2, D-L3) -/

/-- `runq /m -z /t -m chat -t 0 -s 1 -n 512`: the checkpoint `/m`, the tokenizer `/t`, chat mode
with the prompt on the pty (neither `-i` nor `-y`), greedy sampling, a fixed nonzero seed, 512
steps. -/
def releaseArgv : List (List UInt8) :=
  ["runq", "/m", "-z", "/t", "-m", "chat", "-t", "0", "-s", "1", "-n", "512"].map
    (·.toUTF8.toList)

/-- argv, no environment, execfn `/dev/fd/3` (execveat on the sealed memfd, as today). -/
def deployInputL2 : Loader.Input :=
  ⟨releaseArgv, [], "/dev/fd/3".toUTF8.toList⟩

/-! ## A2. The pty input (D-L1, D-L9; design §2.3) -/

/-- The gateway's per-line limit (design §2.3): `fgets(…, 512)` takes 510 bytes and the LF. -/
def promptCap : Nat := 510

/-- The bytes canonical mode with `c_lflag = ICANON` treats specially, which zdr-sess maps to
0x20 (D-L9): NUL (VEOL is 0), VEOF 0x04, LF, VKILL 0x15, VERASE 0x7f. -/
def ttySpecial : List UInt8 := [0x00, 0x04, 0x0a, 0x15, 0x7f]

/-- A prompt line zdr-sess can write: at most 510 bytes, none of them special. -/
def PromptOk (line : List UInt8) : Prop :=
  line.length ≤ promptCap ∧ ∀ b ∈ line, b ∉ ttySpecial

instance (line : List UInt8) : Decidable (PromptOk line) := by
  unfold PromptOk; infer_instance

/-- The pad line's byte, `'x'`. -/
def padByte : UInt8 := 0x78

/-- The bytes zdr-sess writes to the pty master on every request. -/
def inputLen : Nat := 1025

/-- The pad length: 1,021 − |sys| − |user|, so that every request writes `inputLen` bytes. -/
def padLen (sys user : List UInt8) : Nat := inputLen - 4 - sys.length - user.length

/-- What zdr-sess writes (design §2.3): `sys ‖ LF ‖ user ‖ LF ‖ VEOF ‖ 'x' × pad ‖ LF`. -/
def gatewayBytes (sys user : List UInt8) : List UInt8 :=
  sys ++ [0x0a] ++ user ++ [0x0a] ++ [0x04] ++ List.replicate (padLen sys user) padByte ++ [0x0a]

/-- The entries `n_tty` queues for the two lines and the end-of-file marker: what the engine can
read. musl's EOF is sticky, so nothing after the marker is read (design §1.2 row 10). -/
def gatewayPrefix (sys user : List UInt8) : List Tty.Input :=
  lineEntries (sys ++ [0x0a]) ++ lineEntries (user ++ [0x0a]) ++ [.endOfFile]

/-- The whole queue once zdr-seal sees TIOCINQ = 1,024: the prefix, then the pad line. The
canonical-mode processing of `gatewayBytes` into these entries is reviewed (n_tty, `Tty.lean`),
not proved. -/
def gatewayInput (sys user : List UInt8) : List Tty.Input :=
  gatewayPrefix sys user ++ lineEntries (List.replicate (padLen sys user) padByte ++ [0x0a])

/-! ## A3b. The published deployment record -/

/-- RLIMIT_NOFILE 5 (L1; zdr-seal `ENGINE_NOFILE`): fds 0-2 on the pty, the checkpoint at fd 3,
the tokenizer at fd 4. -/
def nofileLimit : Nat := 5

/-- RLIMIT_AS 12 GiB (L2; design §5.3; zdr-seal `ENGINE_AS`, `gateway/crates/zdr-seal/src/lib.rs`):
the 7B run maps 11.98 GB at seq_len 4096 (coverage table), below 12 GiB = 12.88 GB. -/
def asLimit : Nat := 12 * 1024 * 1024 * 1024

/-- RLIMIT_DATA 5 GiB (L2; design §5.3; zdr-seal `ENGINE_DATA`): the 7B run's private writable
mappings are 4.82 GB, below 5 GiB = 5.37 GB. -/
def dataLimit : Nat := 5 * 1024 * 1024 * 1024

/-- Today's sixteen limits (`deployLimits`), with NOFILE, AS and DATA replaced (L1, L2), soft equal
to hard: what zdr-seal's `spawn_engine` sets (`ENGINE_STACK` 16 MiB, `ENGINE_NOFILE` 5, CORE 0,
`ENGINE_AS` 12 GiB, `ENGINE_DATA` 5 GiB), with the other eleven inherited as today. -/
def deployLimitsL2 : ResourceLimits :=
  deployLimits
    |>.insert RLIMIT_DATA (fixedLimit dataLimit)
    |>.insert RLIMIT_NOFILE (fixedLimit nofileLimit)
    |>.insert RLIMIT_AS (fixedLimit asLimit)

/-- `MAX_LFS_FILESIZE` on 64-bit (`LLONG_MAX`), tmpfs's `s_maxbytes`, which `lseek` needs. -/
def maxLfsFileSize : Nat := 2 ^ 63 - 1

/-- The engine root's file ids: the root directory, `/m` and `/t`. -/
def rootId : FileId := 0
def ckptId : FileId := 1
def tokId : FileId := 2

/-- The names the root lists. -/
def ckptName : List UInt8 := "m".toUTF8.toList
def tokName : List UInt8 := "t".toUTF8.toList

/-- Metadata of a file on the engine's tmpfs (design §5.1 (C), F1). zdr-seal mounts it
`nodev,nosuid,noexec,noatime` with `mode=0555`, creates `m` and `t` as root with mode 0444, then
remounts it read-only (`gateway/crates/zdr-seal/src/checkpoint.rs`, `mount_root`, `create`); each
engine chroots into it. `s_maxbytes` is tmpfs's. Device and inode numbers are not recorded
(nothing on the reachable paths stats a file); P4 measures the record against the guest. -/
def tmpfsMeta (kind : FileKind) (mode : BitVec 32) : FileMetadata :=
  { kind, fileSystemType := some .tmpfs, mode, owner := 0, group := 0, deviceInodeKnown := false
    linkCount := if kind = .directory then 2 else 1
    maxBytes := some (.exact maxLfsFileSize), readOnlyMount := true, noDeviceMount := true
    noExecMount := true
    seals := if kind = .regular then .known FileSeals.F_SEAL_SEAL else .unknown }

/-- Page `i` of a file whose byte at position `k` is `byte k`, zero past its end. -/
def filePage (byte : Nat → UInt8) (i : Nat) : BackingStore.PageBytes :=
  ⟨⟨(List.ofFn fun (j : Fin BackingStore.pageSize) =>
      byte (i * BackingStore.pageSize + j.val)).toArray⟩,
    List.size_toArray.trans List.length_ofFn⟩

/-- The checkpoint's pages: backing pages `0 ..< pageCount`. -/
def ckptPages (body : List UInt8) : Nat := BackingStore.pageCount (ckptBytes body).length

/-- The tokenizer's pages: the next `pageCount tokLen` backing pages. -/
def tokPages : Nat := BackingStore.pageCount tokBytes.size

/-- File pages `0 ..< count` on backing pages `first ..< first + count`: every page present (no
hole, so no mapping materialises one; design §5.1). -/
def pageMap (first count : Nat) : Std.TreeMap Nat BackingStore.PageId compare :=
  (List.range count).foldl (fun pages i => pages.insert i (first + i)) {}

/-- The engine root (design §5.1 (C)): one complete directory, its own parent, mode 0555,
listing exactly `m` and `t`; `m` holds the header and the body, `t` the tokenizer; both regular,
0444. -/
def engineTree (body : List UInt8) : FileSystem :=
  { nextFile := 3
    directories := ({} : Std.TreeMap FileId Directory compare).insert rootId
      { parent := rootId, complete := true
        entries := (({} : Std.TreeMap (List UInt8) DirectoryEntry compare).insert ckptName
          (.known ckptId)).insert tokName (.known tokId) }
    metadata := ((({} : Std.TreeMap FileId FileMetadata compare).insert rootId
        (tmpfsMeta .directory 0o555)).insert ckptId (tmpfsMeta .regular 0o444)).insert tokId
        (tmpfsMeta .regular 0o444)
    contents := (({} : Std.TreeMap FileId FileContents compare).insert ckptId
        (.known (ckptBytes body).length (pageMap 0 (ckptPages body)))).insert tokId
        (.known tokBytes.size (pageMap (ckptPages body) tokPages)) }

/-- The backing pages the two files name, and nothing else allocated. -/
def engineBacking (body : List UInt8) : BackingStore :=
  let ckpt := ckptBytes body
  let withCkpt := (List.range (ckptPages body)).foldl
    (fun pages i => pages.insert i (filePage (fun k => ckpt.getD k 0) i))
    ({} : Std.TreeMap BackingStore.PageId BackingStore.PageBytes compare)
  { pages := (List.range tokPages).foldl
      (fun pages i => pages.insert (ckptPages body + i) (filePage tokBytes.getD i)) withCkpt
    nextPage := ckptPages body + tokPages }

/-- The pty slave with the gateway's queue (`deploySlave`'s node and termios). -/
def deploySlaveL2 (sys user : List UInt8) : Tty :=
  { node := some deploySlaveNode, termios := some deployTermios, input := gatewayInput sys user }

/-- fds 0, 1 and 2 → description 0, the slave (D-L11); fd 3 → description 1, the sealed memfd,
close-on-exec. -/
def deployDescriptorsL2 : FileTable :=
  { descriptors := (((({} : Std.TreeMap DescriptorNumber DescriptorEntry compare).insert 0
        { openFileId := 0, closeOnExec := false }).insert 1
        { openFileId := 0, closeOnExec := false }).insert 2
        { openFileId := 0, closeOnExec := false }).insert 3
        { openFileId := 1, closeOnExec := true }
    highWaterMark := 4 }

/-- The published deployment record (Spec v4 A3b): today's `deployLaunch` (host configuration,
kernel and processor values, identity 65534, no capabilities, no_new_privs, empty signal masks),
with these changes (design §4.2):
- fds 0, 1 and 2 on one O_RDWR, blocking description of the pty slave; fd 3 the memfd;
- the slave's queue holds `gatewayInput sys user`;
- the file tree is the engine's read-only tmpfs root (`engineTree body`), with its pages;
- cwd = root (zdr-sys `spawn` step 3: `chdir`, `chroot(".")`, `chdir("/")`);
- RLIMIT_NOFILE 5, RLIMIT_AS 12 GiB, RLIMIT_DATA 5 GiB.
The engine's own mount and network namespaces (zdr-seal `CLONE_NEWNS | CLONE_NEWNET`) are not
state the model holds. The umask is 0 here: nothing is created, and the inherited value is
measured in P4. -/
def deployLaunchL2 (parent : Nat) (body sys user : List UInt8) : Loader.Launch :=
  let today := deployLaunch parent []
  { today with
    inherited :=
      { today.inherited with
        descriptors := deployDescriptorsL2
        ttys := ({} : Std.TreeMap TtyId Tty compare).insert deployTty (deploySlaveL2 sys user)
        fileSystem := engineTree body
        backing := engineBacking body
        fsContext := { umask := 0, currentDirectory := rootId }
        limits := deployLimitsL2 } }

end ProvableZdr.Spec.Llama2c
