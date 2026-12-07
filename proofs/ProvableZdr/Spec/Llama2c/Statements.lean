import ProvableZdr.Spec.Llama2c.EngineRules
import ProvableZdr.Spec.Gate.Root

/-! Engine Spec v5. Statements only. This is the child in isolation, with the
parent's output reader held open outside the model (`Pipe.externalReaders`, lean-x86) and
passive while the engine runs (`PassiveOutside`).
The deadline is an interruption of a prefix in the composed run. -/
namespace ProvableZdr.Spec.Llama2c
open LinuxUser LinuxUserPrelude Llama2c

def input : Loader.Input := ⟨releaseArgv, [], "/engine".toUTF8.toList⟩
def promptOk (xs : List UInt8) : Prop := xs.length ≤ promptCap ∧ 0 ∉ xs ∧ 10 ∉ xs
def stdin (sys user : List UInt8) := sys ++ [10] ++ user ++ [10]

def limits (inherited : ResourceLimits) : ResourceLimits :=
  inherited |>.insert RLIMIT_STACK (fixedLimit deployStackLimit)
    |>.insert RLIMIT_CORE (fixedLimit 0) |>.insert RLIMIT_NOFILE (fixedLimit nofileLimit)
    |>.insert RLIMIT_AS (fixedLimit asLimit) |>.insert RLIMIT_DATA (fixedLimit dataLimit)

def pipeFile (id : PipeId) (status : BitVec 32) : OpenFile := ⟨.pipe id, 0, status⟩

def descriptors : FileTable :=
  {descriptors := ((({} : Std.TreeMap DescriptorNumber DescriptorEntry compare).insert 0
    ⟨0,false⟩).insert 1 ⟨1,false⟩).insert 2 ⟨1,false⟩, highWaterMark := 3}

def deployment (pid1Limits : ResourceLimits) (root : Gate.RootImage)
    (sys user : List UInt8) (nrOpen : BitVec 64 := Gate.linuxNrOpen) : Loader.Launch :=
  let host := deployLaunch 1 []
  {host with inherited := {host.inherited with
    descriptors := descriptors
    openFiles := {nextOpenFile := 2, openFiles :=
      ((({} : Std.TreeMap OpenFileId OpenFile compare).insert 0 (pipeFile 0 0)).insert 1
        (pipeFile 1 1))}
    pipes := (({} : Std.TreeMap PipeId Pipe compare).insert 0
      {buffers := [⟨0, stdin sys user⟩]}).insert 1 {externalReaders := 1}
    ttys := {}, fileSystem := root.tree, backing := root.backing,
    fsContext := {umask := 0o022, currentDirectory := 0}, limits := limits pid1Limits,
    capabilities := .empty, permittedCapabilities := some .empty, descriptorCeiling := .known nrOpen,
    nestedPidNamespace := .known false, noNewPrivs := false}}

structure Files (s : KernelState) (tid : Tid) (body : List UInt8) (m t : FileId) : Prop where
  root : ∃ root dir metadata task fs,
    s.external.fileSystem.root? = some root ∧ s.external.fileSystem.directories.get? root = some dir ∧
    dir.complete = true ∧ dir.entries.get? ckptName = some (.known m) ∧
    dir.entries.get? tokName = some (.known t) ∧ s.external.fileSystem.metadata.get? root = some metadata ∧
    metadata.kind = .directory ∧ metadata.mode = 0o755 ∧ metadata.owner = 0 ∧ metadata.group = 0 ∧
    metadata.fileSystemType = some .tmpfs ∧ metadata.readOnlyMount = false ∧
    metadata.encrypted = some false ∧ metadata.verity = some false ∧ metadata.dax = some false ∧
    metadata.hasAcl = false ∧
    s.external.task? tid = some task ∧ s.external.fsContext? task.fsContext = some fs ∧
    fs.currentDirectory = root
  regular : ∀ (id : FileId) (bytes : List UInt8), (id = m ∧ bytes = ckptBytes body) ∨
    (id = t ∧ bytes = tokBytes.toList) → ∃ metadata pages,
    s.external.fileSystem.metadata.get? id = some metadata ∧ metadata.kind = .regular ∧
    metadata.fileSystemType = some .tmpfs ∧ metadata.mode = 0o444 ∧ metadata.owner = 0 ∧ metadata.group = 0 ∧
    metadata.readOnlyMount = false ∧
    metadata.encrypted = some false ∧ metadata.verity = some false ∧ metadata.dax = some false ∧
    metadata.hasAcl = false ∧ metadata.mountPoint = false ∧
    metadata.maxBytes = .known (.exact maxLfsFileSize) ∧
    s.external.fileSystem.contents.get? id = some (.known bytes.length pages) ∧
    (∀ i < BackingStore.pageCount bytes.length, (pages.get? i).isSome = true) ∧
    FileContents.read (.known bytes.length pages) s.external.backing 0 bytes.length = some bytes

structure Ports where
  source : PipeId
  sink : PipeId
  model : FileId
  tokenizer : FileId

def pipeBytes (s : KernelState) (id : PipeId) : List UInt8 :=
  ((s.external.pipe? id).map fun p => p.buffers.flatMap (·.bytes)).getD []

structure LaunchFor (elf : Prelude.Bytes.Chunked) (s : KernelState) (tid : Tid)
    (l : Loader.Launch) (lim : ResourceLimits) (body sys user : List UInt8) (p : Ports) : Prop where
  loaded : LoadedWith P elf input l s tid
  child : 1 < tid.val ∧ tid.val < pidMaxLimit ∧ l.inherited.parentTgid = some 1
  ids : l.uid = 65534 ∧ l.euid = 65534 ∧ l.gid = 65534 ∧ l.egid = 65534 ∧
    l.secure = false ∧ l.inherited.capabilities = .empty ∧ l.credentials.permittedCapabilities = .empty
  resourceLimits : l.inherited.limits = limits lim
  stack : StackRoom s engineStackBytes
  distinct : p.source ≠ p.sink
  fds : ∃ r w, (Loader.closeOnExec l.inherited).1.descriptors.toList =
    [(0, ⟨r,false⟩), (1, ⟨w,false⟩), (2, ⟨w,false⟩)]
  /-- Exec on an unshared table may preserve its high-water mark. Compare its entries and
  capacity observable below RLIMIT_NOFILE with the standalone loader's. -/
  descriptorView : ∃ task table, s.external.task? tid = some task ∧
    s.external.fileTable? task.fileTable = some table ∧
    table.descriptors.toList = (Loader.closeOnExec l.inherited).1.descriptors.toList ∧
    min nofileLimit table.minCapacity = min nofileLimit (Loader.closeOnExec l.inherited).1.minCapacity
  inputFd : keptFile? l 0 = some (pipeFile p.source 0)
  outputFd : keptFile? l 1 = some (pipeFile p.sink 1)
  queues : ∃ inPipe outPipe, s.external.pipe? p.source = some inPipe ∧ inPipe.valid = true ∧
    pipeBytes s p.source = stdin sys user ∧ s.external.pipeHasWriter p.source = false ∧
    s.external.pipe? p.sink = some outPipe ∧ outPipe.buffers = [] ∧ outPipe.valid = true ∧
    s.external.pipeHasReader p.sink = true
  prompts : promptOk sys ∧ promptOk user
  files : Files s tid body p.model p.tokenizer
  bodyOk : BodyOk body

structure Safe (s₀ s : KernelState) (tid : Tid) (p : Ports) : Prop where
  completions : NoHiddenCompletions s
  files : FileSystemUnchanged s₀ s
  opened : ∀ fd f, descriptorFile? s tid fd = some f →
    (fd = 0 ∧ f.target = .pipe p.source) ∨ ((fd = 1 ∨ fd = 2) ∧ f.target = .pipe p.sink) ∨
    ((f.target = .file p.model ∨ f.target = .file p.tokenizer) ∧ f.status.toNat % 4 = 0)
  mapped : MappedOnly s₀ s tid p.model
  ttys : ∀ t, ttyWritten s₀ s t = []
  bounded : (pipeBytes s p.sink).length ≤ outMax

def Runs (s : KernelState) (tid : Tid) (p : Ports) : Prop :=
  Ladder.CanAdvance s ∧ ∀ ds : Nat → Decision, Ladder.Fair ds → Ladder.NeverRejected s ds →
    PassiveOutside ds →
    ∃ k, let final := Ladder.run s ds k
         final.ending = .exited ∧ ExitedAmong s tid final.events ∧
         (∀ c ∈ syscallsAt s (Ladder.decisionsBefore ds k), CallOk tid c.1 c.2) ∧
         ∀ i ≤ k, Safe s (Ladder.run s ds i).state tid p

def PrefixSafe (s : KernelState) (tid : Tid) (p : Ports) : Prop :=
  ∀ ds : List Decision, PassiveOutsideList ds → let tr := Ladder.trace P s ds
                       (∀ g, tr.ending ≠ .gap g) ∧ (∀ why, tr.ending ≠ .brokenInvariant why) ∧ ExecutedAllowedL2 s ds ∧ Safe s tr.state tid p ∧
                       (∀ c ∈ syscallsAt s ds, CallOk tid c.1 c.2) ∧
                       (tr.events = [] ∨ ExitPrefixAmong s tid tr.events)

def Confined (elf : Prelude.Bytes.Chunked) : Prop :=
  ∀ s tid l lim b sys user p, LaunchFor elf s tid l lim b sys user p → Runs s tid p

def PrefixConfined (elf : Prelude.Bytes.Chunked) : Prop :=
  ∀ s tid l lim b sys user p, LaunchFor elf s tid l lim b sys user p → PrefixSafe s tid p

/-- PID 1's `RLIMIT_CPU` soft limit is `RLIM_INFINITY`. zdr-gate's `child()` (engine.rs) sets STACK, CORE, NOFILE,
AS and DATA with prlimit64 but not CPU, so the engine inherits PID 1's limit. PID 1 starts with the kernel's
`INIT_RLIMITS` (`RLIMIT_CPU` = `RLIM_INFINITY`) and zdr-gate never lowers it. lean-x86 refuses a launch that
inherits a finite one (`cpuLimitGap`): the model has no CPU time to enforce it with. -/
def CpuUnlimited (lim : ResourceLimits) : Prop :=
  ∀ l, lim.get? RLIMIT_CPU = some l → l.soft = RLIM_INFINITY

def DeployLaunchOk (gate elf : Prelude.Bytes.Chunked) : Prop :=
  ∀ (lim : ResourceLimits) minor b sys user (tid : Tid), lim.isComplete = true → CpuUnlimited lim →
    BodyOk b → promptOk sys → promptOk user →
    1 < tid.val → tid.val < pidMaxLimit → 255 < minor → minor < 2^20 →
    let root := Gate.withWeights (Gate.bootRoot gate minor) b
    ∃ s, LaunchFor elf s tid (deployment lim root sys user) lim b sys user ⟨0,1,7,5⟩

def ZeroDataRetention (cfg : Llama2cConfig) (gate elf : Prelude.Bytes.Chunked) : Prop :=
  elf.size = cfg.elfSize ∧ Confined elf ∧ PrefixConfined elf ∧ DeployLaunchOk gate elf

end ProvableZdr.Spec.Llama2c
