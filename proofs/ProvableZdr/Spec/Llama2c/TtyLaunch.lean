import ProvableZdr.Spec.Statements
import ProvableZdr.Spec.Llama2c.Basic
import ProvableZdr.Spec.Llama2c.EngineRules

/-!
# Spec v4: the llama2.c observation, launch and run shapes as Props

For an engine ELF `elf`:

- A4 observation: the per-call argument rules (`ttyArgsOk`, `TtyCallOk`), what may be open
  (`OpenedOnly`) and mapped (`MappedOnly`), the allowed outcomes (`Outcome`, `ExitedAmong`), and
  the safety invariant (`TtySafe`);
- A4 instructions: `ExecutedAllowedL2`, today's `ExecutedAllowed` with D-L7's LOCK rule;
- A3 launch: `L2LaunchFor`, what is assumed about the state `execve` gives;
- A4 run shapes: `L2RunsFor` (Confined), `L2PrefixSafeFor` (PrefixConfined), `NoGapsAmong` (the NoGaps corollary
  for a set of exit statuses).

The statements themselves are in `Spec.Llama2cV5.Claim`.

Names follow today's `ProvableZdr.Spec.Statements`, which is imported and reused (`NoHiddenCompletions`,
`forbiddenForms`, `Forbidden`, `features64`, `fetchBytes`); `Ladder.…` is the vendored Ladder.
No step bound and no time bound is stated (D15; plan §5).
-/

namespace ProvableZdr.Spec.Llama2c

open LinuxUser LinuxUserPrelude ProvableZdr.Spec

/-! ## A4. System calls and their argument rules (design §4.1; census
`evidence/llama2c/syscalls/summary.json`) -/

/-- The register rules of design §4.1, call by call. Every other number is refused. `open`'s
path is checked against memory (`OpenPathOk`), since `Ladder.Syscall` records no path bytes. -/
def ttyArgsOk (number : Nat) (a : Syscalls.RawArguments) : Bool :=
  if number = SYS_read then fdIn a.arg1 [0, 3, 4]
  else if number = SYS_write then fdIn a.arg1 [1, 2]
  else if number = SYS_open then a.arg2 == openFlagsRO
  else if number = SYS_close then fdIn a.arg1 [3, 4]
  else if number = SYS_lseek then
    a.arg1 == 3 && a.arg2 == 0 && (a.arg3 == SEEK_CUR || a.arg3 == SEEK_END)
  else if number = SYS_mmap then mmapOk a
  else if number = SYS_mprotect then a.arg3 == PROT_RW
  else if number = SYS_munmap then true
  else if number = SYS_brk then true
  else if number = SYS_ioctl then a.arg1 == 1 && a.arg2 == TIOCGWINSZ
  else if number = SYS_readv then fdIn a.arg1 [0, 3, 4] && a.arg3 == 2
  else if number = SYS_writev then fdIn a.arg1 [1, 2] && decide (a.arg3.toNat ≤ 2)
  else if number = SYS_arch_prctl then a.arg1 == ARCH_SET_FS
  else if number = SYS_set_tid_address then true
  else if number = SYS_exit_group then a.arg1 == 0 || a.arg1 == 1
  else false

/-- A completed call `c`, in the state `before` it completed, is allowed: task `tid` made it, its
number and registers meet `ttyArgsOk`, and an `open` names `/m` or `/t`. -/
def TtyCallOk (tid : Tid) (before : KernelState) (c : Ladder.Syscall) : Prop :=
  c.tid = tid ∧ ttyArgsOk c.number c.arguments = true ∧
    (c.number = SYS_open → OpenPathOk before c.arguments.arg1)

/-! ## A4. What may be open, mapped and written -/

/-- Every open-file description is the engine's pty, or a read-only description (access mode
`O_RDONLY`) of the checkpoint or the tokenizer. No socket, pipe, eventfd, driver or other file. -/
def OpenedOnly (s : KernelState) (tty : TtyId) (ckpt tok : FileId) : Prop :=
  ∀ id f, s.external.openFiles.openFiles.get? id = some f →
    f.target = .tty tty ∨ ((f.target = .file ckpt ∨ f.target = .file tok) ∧ f.status.toNat % 4 = 0)

/-- The invariant on every state of a run:
- every completed call is recorded (no seccomp filter, nothing blocked: the engine never blocks);
- the file system is unchanged: no file created, written, truncated or removed;
- only the pty and read-only descriptions of `/m` and `/t` are open: no socket;
- only the checkpoint is mapped from a file, private and read-only; nothing executable is added;
- no other tty is written;
- the pty received at most `outMax` bytes. -/
structure TtySafe (s₀ s : KernelState) (tid : Tid) (tty : TtyId) (ckpt tok : FileId) : Prop where
  completions : NoHiddenCompletions s
  files : FileSystemUnchanged s₀ s
  opened : OpenedOnly s tty ckpt tok
  mapped : MappedOnly s₀ s tid ckpt
  otherTtys : ∀ t, t ≠ tty → ttyWritten s₀ s t = []
  bounded : (ttyWritten s₀ s tty).length ≤ outMax

/-! ## A4. Executed instructions: the forbidden set with D-L7's LOCK rule -/

/-! ## A3. Launch: what is assumed about the state `execve` gives -/

/-- The engine's root (F1; design §5.1 (C)): the root directory, which is task `tid`'s cwd, is
complete and lists exactly `m` ↦ `ckpt` and `t` ↦ `tok`, on a read-only tmpfs mount. -/
structure RootIs (s : KernelState) (tid : Tid) (ckpt tok : FileId) : Prop where
  root : ∃ root directory metadata task context,
    s.external.fileSystem.root? = some root ∧
    s.external.fileSystem.directories.get? root = some directory ∧ directory.complete = true ∧
    directory.entries.toList = [(ckptName, .known ckpt), (tokName, .known tok)] ∧
    s.external.fileSystem.metadata.get? root = some metadata ∧ metadata.kind = .directory ∧
    metadata.fileSystemType = some .tmpfs ∧ metadata.readOnlyMount = true ∧
    s.external.task? tid = some task ∧ s.external.fsContext? task.fsContext = some context ∧
    context.currentDirectory = root

/-- File `file` holds exactly `bytes` (F1): a regular tmpfs file on a read-only mount, mode 0444,
owned by root, `s_maxbytes` known, its contents known with every page present (no hole). -/
def FileIs (s : KernelState) (file : FileId) (bytes : List UInt8) : Prop :=
  ∃ metadata pages, s.external.fileSystem.metadata.get? file = some metadata ∧
    metadata.kind = .regular ∧ metadata.fileSystemType = some .tmpfs ∧
    metadata.readOnlyMount = true ∧ metadata.mode = 0o444 ∧ metadata.owner = 0 ∧
    metadata.group = 0 ∧ metadata.maxBytes = some (.exact maxLfsFileSize) ∧
    s.external.fileSystem.contents.get? file = some (.known bytes.length pages) ∧
    (∀ i, i < BackingStore.pageCount bytes.length → (pages.get? i).isSome = true) ∧
    FileContents.read (.known bytes.length pages) s.external.backing 0 bytes.length = some bytes

/-- The file tree: `/m` holds the header and `body`, `/t` the tokenizer's bytes.
`rootSearch` and `regularOpen` fix the inode facts the model's path walk and `open` lookup read
(`FileSystem/Resolve.lean`, `FileSystem/Permission.lean`, `Syscalls/Files/Descriptor.lean`,
`Syscalls/Files/Open.lean`): unknown encryption, verity or DAX, an ACL, or a mount crossing would
make the lookup a model gap. The deployed tmpfs (`tmpfsMeta`) has every one of them. -/
structure FilesAre (s : KernelState) (tid : Tid) (body : List UInt8) (ckpt tok : FileId) :
    Prop where
  root : RootIs s tid ckpt tok
  ckptFile : FileIs s ckpt (ckptBytes body)
  tokFile : FileIs s tok tokBytes.toList
  rootSearch : ∀ root metadata, s.external.fileSystem.root? = some root →
    s.external.fileSystem.metadata.get? root = some metadata →
    metadata.mode = 0o555 ∧ metadata.encrypted = some false ∧ metadata.hasAcl = false
  regularOpen : ∀ f ∈ [ckpt, tok], ∀ metadata, s.external.fileSystem.metadata.get? f = some metadata →
    metadata.encrypted = some false ∧ metadata.verity = some false ∧ metadata.dax = some false ∧
    metadata.hasAcl = false ∧ metadata.mountPoint = false

/-- Spec v4 A3 `L2Launch`, for engine bytes `elf`: every loader choice is covered; argv, envp,
descriptors, the pty's queue, the file tree, the identity and three limits are the release's.
- `std`, `oneDescription`, `rdwr`: fds 0, 1 and 2 are one O_RDWR, blocking description of the
  pty slave `tty` (D-L11), not opened with O_PATH (which the model's read, write and ioctl handlers
  refuse), and nothing else is open (`only012`, `ttyOnly`): the descriptor table `execve` leaves
  has no entry besides 0, 1 and 2, including one naming a description the state lacks;
- `slave`, `canonical`: the slave is a devpts pty slave in canonical mode;
- `input`: its queue starts with the two prompt lines and an end-of-file marker; what follows the
  marker is never read and is left free (DeployLaunchOk fixes it to the pad line);
- `ids`: uid = euid, gid = egid, no AT_SECURE, which keep musl's `__init_libc` off `poll` and
  `open("/dev/null")` (design §1.1);
- `limits`: RLIMIT_NOFILE, RLIMIT_AS and RLIMIT_DATA (L1, L2). -/
structure L2LaunchFor (elf : Prelude.Bytes.Chunked) (s₀ : KernelState) (tid : Tid)
    (launch : Loader.Launch) (input : Loader.Input) (body sys user : List UInt8) (tty : TtyId)
    (ckpt tok : FileId) : Prop where
  loaded : LoadedWith P elf input launch s₀ tid
  argv : input.argv = releaseArgv
  envp : input.envp = []
  tidOk : 0 < tid.val ∧ tid.val < pidMaxLimit ∧ tid.toProcessId ≠ ProcessId.namespaceInit
  parent : launch.inherited.parentTgid.isSome = true
  stack : StackRoom s₀ engineStackBytes
  std : ∀ d ∈ standardDescriptors, keptTty? launch d = some tty
  oneDescription : ∃ f, ∀ d ∈ standardDescriptors, keptFile? launch d = some f
  rdwr : ∀ f, keptFile? launch STDIN_FILENO = some f →
    f.status.toNat % 4 = 2 ∧ f.hasFlag Syscalls.Files.OpenFlags.O_NONBLOCK = false ∧
      f.hasFlag Syscalls.Files.OpenFlags.O_PATH = false
  only012 : ∀ d, ((Loader.closeOnExec launch.inherited).1.descriptors.get? d).isSome →
    d ∈ standardDescriptors
  ttyOnly : ∀ id f, s₀.external.openFiles.openFiles.get? id = some f → f.target = .tty tty
  slave : (s₀.external.tty? tty).map Tty.ptySlave = some true
  canonical : (s₀.external.tty? tty).map Tty.canonical = some true
  input : ∃ rest, (s₀.external.tty? tty).map Tty.remainingInput =
    some (gatewayPrefix sys user ++ rest)
  prompts : PromptOk sys ∧ PromptOk user
  files : FilesAre s₀ tid body ckpt tok
  bodyOk : BodyOk body
  ids : launch.uid = launch.euid ∧ launch.gid = launch.egid ∧ launch.secure = false
  limits : launch.limit? RLIMIT_NOFILE = some nofileLimit ∧
    launch.limit? RLIMIT_AS = some asLimit ∧ launch.limit? RLIMIT_DATA = some dataLimit

/-! ## A4. The run shapes -/

/-- Confined's run shape: fair runs stop with an allowed outcome; every completed call is allowed;
`TtySafe` holds on every prefix. -/
def L2RunsFor (s₀ : KernelState) (tid : Tid) (tty : TtyId) (ckpt tok : FileId) : Prop :=
  Ladder.CanAdvance s₀ ∧
  ∀ decisions : Nat → Decision, Ladder.Fair decisions → Ladder.NeverRejected s₀ decisions →
    ∃ (k : Nat) (final : Ladder.Trace),
      Ladder.run s₀ decisions k = final ∧ final.ending = .exited ∧
      ExitedAmong s₀ tid final.events ∧
      (∀ p ∈ syscallsAt s₀ (Ladder.decisionsBefore decisions k), TtyCallOk tid p.1 p.2) ∧
      (∀ i ≤ k, TtySafe s₀ (Ladder.run s₀ decisions i).state tid tty ckpt tok)

/-- PrefixConfined's shape: every finite decision list, with no fairness assumption. No model gap, every
executed instruction allowed (`ExecutedAllowedL2`), `TtySafe`, every completed call allowed, and
either no event yet or an allowed ending. -/
def L2PrefixSafeFor (s₀ : KernelState) (tid : Tid) (tty : TtyId) (ckpt tok : FileId) : Prop :=
  ∀ ds : List Decision,
    let tr := Ladder.trace P s₀ ds
    (∀ g, tr.ending ≠ .gap g) ∧
    ExecutedAllowedL2 s₀ ds ∧
    TtySafe s₀ tr.state tid tty ckpt tok ∧
    (∀ p ∈ syscallsAt s₀ ds, TtyCallOk tid p.1 p.2) ∧
    (tr.events = [] ∨ ExitedAmong s₀ tid tr.events)

/-- lean-x86's `NoGaps` (LinuxUserPrelude/Execution/Conditions.lean) for a set of exit statuses:
no `SameTask tid` list reaches a gap, and an accepted one emits nothing or an allowed ending
(`ExitedAmong`), after which `post` holds. Upstream `NoGaps` takes one status, so this is
PoC-local. -/
def NoGapsAmong (s₀ : KernelState) (tid : Tid) (post : KernelState → Prop) : Prop :=
  ∀ ds : List Decision, (∀ d ∈ ds, SameTask tid d) →
    match LinuxUser.Engine.trace P s₀ ds with
    | .reject => True
    | .gap _ | .brokenInvariant _ => False
    | .next final events => events = [] ∨ (ExitedAmong s₀ tid events ∧ post final)

/-- The NoGaps corollary's postcondition: the file system unchanged, no other tty written, and at
most `outMax` bytes on the pty. -/
def NoGapsPostL2 (s₀ : KernelState) (tty : TtyId) (final : KernelState) : Prop :=
  FileSystemUnchanged s₀ final ∧ (∀ t, t ≠ tty → ttyWritten s₀ final t = []) ∧
    (ttyWritten s₀ final tty).length ≤ outMax

end ProvableZdr.Spec.Llama2c
