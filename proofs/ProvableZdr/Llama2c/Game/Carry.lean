import ProvableZdr.Mallocng.Launch
import ProvableZdr.Llama2c.CallLegs.OrdinaryTravel
import ProvableZdr.Llama2c.Basic.ReachableTimers
import LinuxUserProofs.VM.ExitStaged
import LinuxUserProofs.VM.LoadFiles
import ProvableZdr.Llama2c.Game.CutExtra
import ProvableZdr.Llama2c.Pipe.LaunchPorts
import ProvableZdr.Llama2c.Launch.Facts
import ProvableZdr.Llama2c.Game.Reentry
import ProvableZdr.Llama2c.CallLegs.Shutdown
import ProvableZdr.Llama2c.Musl.Stdio.Physical


namespace ProvableZdr.Llama2c.Composition.Concrete

open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Spec ProvableZdr.Spec.Llama2c Mallocng
open Musl.Stdio (FileRep FileKind OpenFileSlot stdin stdout stderr fileBytes allocationBytes field)

/-- Stable musl FILE representation at these PCs, with the two pipes as the device. -/
structure StdioInv (l : Launch) (s : KernelState) (H : HeapState) : Prop where
  staticIn : FileRep s.external stdin .stdin
  staticOut : FileRep s.external stdout .stdout
  staticErr : FileRep s.external stderr .stderr
  references : ∀ pair ∈ ([(0x416fc8, stdin), (0x417108, stdin), (0x416fd0, stdout),
      (0x417208, stdout), (0x416fc0, stderr), (0x417008, stderr)] : List (BitVec 64 × BitVec 64)),
    Readable s.external pair.1 8 ∧ memLoad s.external pair.1 64 = pair.2
  threads : Readable s.external 0x417361 1 ∧ memLoad s.external 0x417361 8 = 0
  locks : Readable s.external 0x417363 1 ∧ memLoad s.external 0x417363 8 = 0
  listLock : Readable s.external 0x4177b8 4 ∧ memLoad s.external 0x4177b8 32 = 0
  listHead : Readable s.external 0x4177c0 8 ∧ Writable Llama2c.Img.code s.external 0x4177c0 8
  files : ∃ fs : List OpenFileSlot, Musl.Stdio.Linked s.external 0 (memLoad s.external 0x4177c0 64) fs ∧
    (fs.map (·.ptr)).Nodup ∧ (fs.map (·.kind)).Nodup ∧ fs.length ≤ 2 ∧
    (∀ f ∈ fs, (f.kind = .checkpoint ∨ f.kind = .tokenizer) ∧ (f.ptr, allocationBytes) ∈ H.allocs ∧
      FileRep s.external f.ptr f.kind ∧ Musl.Stdio.DescriptorIs s.external f.kind.fd
        (.file (if f.kind = .checkpoint then l.ports.model else l.ports.tokenizer))) ∧
    (∀ f ∈ fs, ∀ g ∈ fs, f.ptr ≠ g.ptr → Apart s.external f.ptr allocationBytes g.ptr allocationBytes) ∧
    (∀ f ∈ fs, ∀ r ∈ ([(stdin,fileBytes),(stdout,fileBytes),(stderr,fileBytes),(0x4177c8,8),
      (0x4177e0,1032),(0x417c00,1032)] : List Llama2c.Range), Apart s.external f.ptr allocationBytes r.1 r.2)
  input : ∃ consumed ≤ (Llama2c.stdin l.sys l.user).length,
    pipeBytes s l.ports.source = (Llama2c.stdin l.sys l.user).drop consumed
  eof : (field s.external stdin 0 32 &&& 16) ≠ 0 → pipeBytes s l.ports.source = [] ∧
    field s.external stdin 8 64 = field s.external stdin 16 64
  endpoints : PipeFrame l s
  budget : CutCharge l s
  noFiles : memLoad s.external 0x4177c0 64 = 0
  rodata : RodataAtLaunch s.external
  gotFdopen : memLoad s.external 0x416fd8 64 = 0x40ef2c

/-- The static-word frame supplied by ordinary stack writes also preserves the
    loader's entire read-only segment and the fdopen GOT entry. -/
theorem StdioInv.imageOfStaticWords {l s H} (h : StdioInv l s H) {m : KernelData}
    (space : LinuxUserProofs.Memory.space m = LinuxUserProofs.Memory.space s.external)
    (words : ∀ (a : BitVec 64) bits, a.toNat + bits/8 ≤ 0x419000 →
      memLoad m a bits = memLoad s.external a bits) :
    RodataAtLaunch m ∧ memLoad m 0x416fd8 64 = 0x40ef2c := by
  refine ⟨⟨?_, ?_, h.rodata.inj.of_space space⟩,
    (words _ _ (by decide)).trans h.gotFdopen⟩
  · intro a n lo hi
    have old := h.rodata.access a n lo hi
    exact ⟨old.1, Accessible.of_space space old.2⟩
  · intro a lo hi
    have word := words a 8 (by simp; omega)
    have byte := memByte_of_memLoad_eq word 0 (by decide)
    exact (by simpa using byte : memByte m a = memByte s.external a).trans (h.rodata.byte a lo hi)

/-- A write frame need only separate its writes from rodata and the fdopen GOT word. -/
theorem StdioInv.imageAfterWrites {l s H} (h : StdioInv l s H) {m W}
    (frame : Llama2c.KeptBytes s.external m W)
    (separated : ∀ w ∈ W, w.1.toNat + w.2 ≤ LinuxUserProofs.Memory.userLimit ∧
      Llama2c.NumDisjoint (0x413000, 0x2de8) w ∧ Llama2c.NumDisjoint (0x416fd8, 8) w) :
    RodataAtLaunch m ∧ memLoad m 0x416fd8 64 = 0x40ef2c := by
  refine ⟨⟨fun a n lo hi => frame.readable (h.rodata.access a n lo hi), ?_,
    h.rodata.inj.of_space frame.space⟩, ?_⟩
  · intro a lo hi
    apply Eq.trans _ (h.rodata.byte a lo hi)
    apply frame.bytes a (Nat.lt_of_lt_of_le hi (by decide))
    intro w hw
    obtain ⟨bound, disjoint, _⟩ := separated w hw
    apply h.rodata.inj.apart (by change a.toNat + 1 ≤ 0x800000000000; omega) bound
    rcases disjoint with left | right
    · left
      change 0x413000 + 0x2de8 ≤ w.1.toNat at left
      change a.toNat + 1 ≤ w.1.toNat
      omega
    · right
      change w.1.toNat + w.2 ≤ 0x413000 at right
      exact Nat.le_trans right lo
  · exact (frame.load_disj h.rodata.inj (by decide)
      (fun w hw => ⟨(separated w hw).1, (separated w hw).2.2⟩)).trans h.gotFdopen

theorem StdioInv.linkedNil {l s H} (h : StdioInv l s H) :
    Musl.Stdio.Linked s.external 0 (memLoad s.external 0x4177c0 64) [] := h.noFiles

/-- The existing launch list witness can only be empty, since each FILE
    would have to be owned by the initial heap. -/
theorem noFilesAtFirstHeap (l : Launch) {s : KernelState} {fs : List OpenFileSlot}
    (linked : Musl.Stdio.Linked s.external 0 (memLoad s.external 0x4177c0 64) fs)
    (owned : ∀ f ∈ fs, (f.ptr, allocationBytes) ∈ (firstHeap l).allocs) :
    memLoad s.external 0x4177c0 64 = 0 := by
  cases fs with
  | nil => exact linked
  | cons f fs =>
    have impossible := owned f List.mem_cons_self
    change (f.ptr, allocationBytes) ∈ ([] : List Llama2c.Range) at impossible
    contradiction

/-- The kernel projections used by HeapSys and the staged-fault path at the current cut. -/
structure KernelStore (s : KernelState) : Prop where
  noKvm : NoKvm s.external
  noHandler : ∀ t a, ¬ HandlerAt s.external t a
  space : ∃ sp, s.external.currentSpace? = some sp ∧
    (∀ e ∈ sp.regions.toList, 0 < e.2.pageCount) ∧
    sp.regions.toList.Pairwise (fun a b => a.1 + a.2.pageCount ≤ b.1)
  process : ∃ proc, s.external.currentProcess? = some proc
  allocatedFiles : ∀ p ∈ s.external.fileSystem.pages, p < s.external.backing.nextPage
  allocatedMappings : ∀ x p off, Memory.location (Memory.space s.external) x = some (p,off) →
    p < s.external.backing.nextPage
  filesApart : ∀ x mp p, (Memory.space s.external).mappingAt? x = some mp → mp.permissions.write = true →
    mp.backing = some p → p ∉ s.external.fileSystem.pages

/-- The current process's `RLIMIT_DATA` soft limit is at least the frozen 5 GiB. -/
def CurrentDataLimit (k : KernelData) : Prop :=
  ∃ proc lim, k.currentProcess? = some proc ∧ proc.limits[RLIMIT_DATA]? = some lim ∧
    Llama2c.dataLimit ≤ lim.soft.toNat

/-- The launch installs `RLIMIT_DATA = 5 GiB` (`LaunchFor.resourceLimits`) and the loader keeps
    every inherited limit but the stack's. -/
theorem CurrentDataLimit.atLaunch (l : Launch) : CurrentDataLimit l.initial.external := by
  have lim := l.ok.resourceLimits
  obtain ⟨program, choice, read, _, hload⟩ := l.ok.loaded
  rw [load_ok_eq_build hload (engineStatic read)]
  obtain ⟨task, found, _, _, hproc, _⟩ := build_task program Llama2c.input l.launch choice l.tid none
  let group : Process := { Process.afterExec l.launch.keptLimits l.launch.inherited.ignoredSignals with
    externalParent := l.launch.inherited.parentTgid.map .pid, childSubreaper := l.launch.inherited.childSubreaper
    unkillableCleared := l.launch.inherited.unkillableCleared && l.tid.toProcessId == ProcessId.namespaceInit }
  have current : (Loader.build Machine.Profile.platform program Llama2c.input l.launch choice l.tid none).external.currentProcess?
      = some group := by
    simp only [KernelData.currentProcess?, KernelData.currentTask?, build_current, Option.bind_some, found, hproc]
    simp [Loader.build, Machine.ThreadContext.installUser, Machine.ThreadContext.install, Machine.initialState,
      KernelData.setTask, KernelData.process?, group]
  have data : group.limits[RLIMIT_DATA]? = some (fixedLimit Llama2c.dataLimit) := by
    change l.launch.keptLimits[RLIMIT_DATA]? = _
    simp only [Loader.Launch.keptLimits]
    split <;>
    · simp only [lim, Llama2c.limits, Std.TreeMap.getElem?_insert]
      simp [RLIMIT_DATA, RLIMIT_STACK, RLIMIT_AS, RLIMIT_NOFILE, RLIMIT_CORE]
  exact ⟨group, _, current, data, by decide⟩

theorem currentNofileAtLaunch (l : Launch) : ∃ proc lim, l.initial.external.currentProcess? = some proc ∧
    (Syscalls.Files.Open.nofileLimit proc).toOption = some lim := by
  have lim := l.ok.resourceLimits
  obtain ⟨program, choice, read, _, hload⟩ := l.ok.loaded
  rw [load_ok_eq_build hload (engineStatic read)]
  obtain ⟨task, found, _, _, hproc, _⟩ := build_task program Llama2c.input l.launch choice l.tid none
  let group : Process := { Process.afterExec l.launch.keptLimits l.launch.inherited.ignoredSignals with
    externalParent := l.launch.inherited.parentTgid.map .pid, childSubreaper := l.launch.inherited.childSubreaper
    unkillableCleared := l.launch.inherited.unkillableCleared && l.tid.toProcessId == ProcessId.namespaceInit }
  have current : (Loader.build Machine.Profile.platform program Llama2c.input l.launch choice l.tid none).external.currentProcess?
      = some group := by
    simp only [KernelData.currentProcess?, KernelData.currentTask?, build_current, Option.bind_some, found, hproc]
    simp [Loader.build, Machine.ThreadContext.installUser, Machine.ThreadContext.install, Machine.initialState,
      KernelData.setTask, KernelData.process?, group]
  have data : group.limits[RLIMIT_NOFILE]? = some (fixedLimit Llama2c.nofileLimit) := by
    change l.launch.keptLimits[RLIMIT_NOFILE]? = _
    simp only [Loader.Launch.keptLimits]
    split <;>
    · simp only [lim, Llama2c.limits, Std.TreeMap.getElem?_insert]
      simp [RLIMIT_DATA, RLIMIT_STACK, RLIMIT_AS, RLIMIT_NOFILE, RLIMIT_CORE]
  refine ⟨group, (fixedLimit Llama2c.nofileLimit).soft.toNat, current, ?_⟩
  simp [Syscalls.Files.Open.nofileLimit, ResourceLimits.limit, data, Std.TreeMap.get?_eq_getElem?] <;> rfl

theorem fsContextAtLaunch (l : Launch) :
    l.initial.external.currentFsContext? = some l.launch.inherited.fsContext := by
  obtain ⟨prog, choice, read, _, loaded⟩ := l.ok.loaded
  rw [load_ok_eq_build loaded (engineStatic read)]
  simp [Loader.build, Machine.ThreadContext.installUser, Machine.ThreadContext.install,
    Machine.initialState, KernelData.setTask, KernelData.currentFsContext?, KernelData.currentTask?,
    KernelData.task?, KernelData.fsContext?] <;> rfl

theorem idsMappedAtLaunch (l : Launch) :
    l.initial.external.hostFacts.fileIdentitiesMapped = .known true := by
  obtain ⟨prog, choice, read, _, loaded⟩ := l.ok.loaded
  rw [load_ok_eq_build loaded (engineStatic read)]
  change Recorded.known l.launch.inherited.fileIdentitiesMapped = .known true
  rw [LinuxUserProofs.VM.identities_mapped_of_load loaded]

theorem CurrentDataLimit.of_currentProcess {a b : KernelData} (h : CurrentDataLimit a)
    (process : b.currentProcess? = a.currentProcess?) : CurrentDataLimit b := by
  obtain ⟨proc, lim, selected, found, soft⟩ := h
  exact ⟨proc, lim, process.trans selected, found, soft⟩

theorem CurrentDataLimit.soft {k : KernelData} (h : CurrentDataLimit k) {proc lim}
    (current : k.currentProcess? = some proc) (selected : proc.limits[RLIMIT_DATA]? = some lim) :
    Llama2c.dataLimit ≤ lim.soft.toNat := by
  obtain ⟨p, r, found, limit, low⟩ := h
  obtain rfl := Option.some.inj (found.symm.trans current)
  obtain rfl := Option.some.inj (limit.symm.trans selected)
  exact low

structure KernelFacts (l : Launch) (s : KernelState) : Prop extends KernelStore s where
  armedBound : armedCount s.external ≤ armedCount l.initial.external
  timers : Llama2c.ReachableTimersQuiet s l.tid
  taskProcess : ∀ task, s.external.task? l.tid = some task → task.process = l.tid.toProcessId
  dataLimit : CurrentDataLimit s.external
  nofileLimit : ∃ proc lim, s.external.currentProcess? = some proc ∧
    (Syscalls.Files.Open.nofileLimit proc).toOption = some lim
  fsContext : ∃ ctx, s.external.currentFsContext? = some ctx
  fileSystem : s.external.fileSystem = l.initial.external.fileSystem
  idsMapped : s.external.hostFacts.fileIdentitiesMapped = .known true
  socketAbsent : ∀ id, s.external.socket? id = none
  staged : LaunchState.Staged s.external l.tid
  low : LaunchState.LowPages (Memory.space s.external)
  quiet : Quiet s.external

theorem KernelFacts.atLaunch (l : Launch) (store : KernelStore l.initial) : KernelFacts l l.initial := by
  obtain ⟨program,choice,read,_,loaded⟩ := l.ok.loaded
  have static := engineStatic read
  refine ⟨store, Nat.le_refl _, ?_, ?_, CurrentDataLimit.atLaunch l, currentNofileAtLaunch l, ⟨_, fsContextAtLaunch l⟩, rfl, idsMappedAtLaunch l, ?_, stagedAtLaunch l, lowPagesAtLaunch l, Quiet.of_load loaded⟩
  · intro fd f state deadline found timer
    rcases initialFds l fd f found with ⟨_, pipe⟩ | ⟨_, pipe⟩ <;> rw [pipe] at timer <;> contradiction
  · intro task found
    rw [load_ok_eq_build loaded static] at found
    obtain ⟨initial, selected, _, _, process, _⟩ := build_task program input l.launch choice l.tid none
    obtain rfl := Option.some.inj (selected.symm.trans found)
    exact process
  · rw [load_ok_eq_build loaded static]
    intro id
    rfl

/-- Transport all kernel facts across ordinary instructions with the same kernel store. -/
theorem KernelFacts.of_store {l} {s t : KernelState} (facts : KernelFacts l s)
    (store : t.external = s.external) : KernelFacts l t := by
  have kept : KernelStore t := by
    obtain ⟨kvm, handler, space, process, files, maps, apart⟩ := facts.toKernelStore
    constructor <;> rw [store] <;> assumption
  refine ⟨kept, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [store] using facts.armedBound
  · simpa only [Llama2c.ReachableTimersQuiet, LinuxUserPrelude.descriptorFile?, store] using facts.timers
  · simpa only [store] using facts.taskProcess
  · simpa only [store] using facts.dataLimit
  · simpa only [store] using facts.nofileLimit
  · simpa only [store] using facts.fsContext
  · simpa only [store] using facts.fileSystem
  · simpa only [store] using facts.idsMapped
  · simpa only [store] using facts.socketAbsent
  · simpa only [store] using facts.staged
  · simpa only [store] using facts.low
  · simpa only [store] using facts.quiet

/-- Timer notifications modify open descriptions and the clock. The process
    limits, selected filesystem context, inode tree and identity map survive. -/
theorem openResourcesAfterExpiries {a b : KernelData} (h : TimersExpired a b) :
    b.currentProcess? = a.currentProcess? ∧ b.currentFsContext? = a.currentFsContext? ∧
    b.fileSystem = a.fileSystem ∧ b.hostFacts.fileIdentitiesMapped = a.hostFacts.fileIdentitiesMapped := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl, rfl⟩
  | expire time found target armed rest ih => exact ih

theorem KernelFacts.pipeQuiet {l s} (h : KernelFacts l s) : PipeQuiet s := ⟨h.quiet,h.noKvm⟩

/-- The physical definition of Musl.AuxvAt, whose full program module also imports call contracts. -/
def AuxvAt (m : KernelData) (p : BitVec 64) (aux : List (Nat × Nat)) : Prop :=
  Readable m p (16 * aux.length + 8) ∧
    (∀ i (hi : i < aux.length), aux[i].1 ≠ 0 ∧ aux[i].1 < 2 ^ 64 ∧ aux[i].2 < 2 ^ 64 ∧
      memLoad m (p + BitVec.ofNat 64 (16 * i)) 64 = BitVec.ofNat 64 aux[i].1 ∧
      memLoad m (p + BitVec.ofNat 64 (16 * i + 8)) 64 = BitVec.ofNat 64 aux[i].2) ∧
    memLoad m (p + BitVec.ofNat 64 (16 * aux.length)) 64 = 0

/-- At startup these are the actual argument-stack words. After CRT the pointer is in libc.auxv.
    The protected ranges exclude ctx, the TLS errno word and the live allocator regions. -/
def Auxv (s : KernelState) (H : HeapState) (ptr : BitVec 64) : Prop :=
  ∃ aux : List (Nat × Nat), aux.length ≤ 64 ∧ AuxvAt s.external ptr aux ∧
    (∀ e ∈ aux, e.1 = 25 → Readable s.external (BitVec.ofNat 64 e.2 + 8) 8) ∧
    ∀ r ∈ ((ctxAddr,ctxSize) :: (0x4180ac,4) :: H.regions.map Region.range),
      Llama2c.NumDisjoint (0x417368,8) r ∧ Llama2c.NumDisjoint (ptr,16*aux.length+8) r ∧
      ∀ e ∈ aux, e.1 = 25 → Llama2c.NumDisjoint (BitVec.ofNat 64 e.2 + 8,8) r

def launchAuxv (l : Launch) : BitVec 64 :=
  -- argc, argv including NULL, then the empty environment including its NULL.
  reg l.initial .rsp + BitVec.ofNat 64 (8 * (Llama2c.input.argv.length + Llama2c.input.envp.length + 3))

structure LaunchFacts (l : Launch) : Prop where
  kernel : KernelFacts l l.initial
  heap : HeapInv (heapEnv l) l.initial.external (firstHeap l)
  injective : Injective l.initial.external (fun _ => True)
  files : StdioInv l l.initial (firstHeap l)
  auxv : Auxv l.initial (firstHeap l) (launchAuxv l)
  shutdown : CallLegs.ExitReads l.initial.external

/-- Bytes from the inner RSP to the base of main's locals. The weight mapper sits below
    the builder's saved RBX and the reader's six saves and 40 bytes of locals. -/
def callerDepth : Cut → Nat
  | .checkpoint => 24 | .weights => 120 | .weightsBack => 112 | .checkpointBack => 16
  | .state | .tokenizer | .sampler | .chat | .freeSampler | .freeTokenizer | .freeTransformer => 8
  | _ => 0

def savedRegisters : List (X86.Syntax.Reg × Nat) :=
  [(.rbx,920),(.rbp,928),(.r12,936),(.r13,944),(.r14,952),(.r15,960)]

/-- Public call arguments and the return slots of the builder and reader inside main's frame. -/
def innerFrame (l : Launch) (c : Cut) (ds : List Decision) (base : BitVec 64) : Prop :=
  let s := atPrefix l ds
  let transformer := base + 80
  let tokenizer := base + 368
  let builder := Word s (base-8) 8 0x4011f7 ∧ Word s (base-16) 8 transformer.toNat
  match c with
  | .checkpoint => builder ∧ reg s .rdi = memLoad s.external (base+40) 64 ∧
      reg s .rsi = transformer ∧ reg s .rdx = transformer+32 ∧ reg s .rcx = transformer+264 ∧
      reg s .r8 = transformer+272 ∧ reg s .r9 = transformer+280
  | .weights | .weightsBack =>
    builder ∧ Word s (base-24) 8 0x4021c8 ∧
    (∃ entered tail, ds = entered ++ tail ∧ AtPC l (atPrefix l entered) Cut.checkpoint.pc ∧
      ∀ save ∈ ([(X86.Syntax.Reg.r15,8),(.r14,16),(.r13,24),(.r12,32),(.rbp,40),(.rbx,48)] :
          List (X86.Syntax.Reg × Nat)),
        Word s (base-24-BitVec.ofNat 64 save.2) 8 (reg (atPrefix l entered) save.1).toNat) ∧
    (c = .weights → reg s .rdi = transformer+32 ∧ reg s .rsi = transformer ∧
      reg s .rdx = memLoad s.external (transformer+272) 64 + 256)
  | .checkpointBack => builder ∧ reg s .rbx = transformer
  | .state => reg s .rdi = transformer+136 ∧ reg s .rsi = transformer
  | .tokenizer => reg s .rdi = tokenizer ∧ reg s .rsi = memLoad s.external (base+16) 64
  | .chat => reg s .rdi = transformer ∧ reg s .rsi = tokenizer ∧ reg s .rdx = base+48 ∧
      reg s .rcx = 0 ∧ reg s .r8 = 0 ∧ reg s .r9 = 512
  | .freeSampler => reg s .rdi = memLoad s.external (base+56) 64
  | .freeTokenizer => reg s .rdi = tokenizer
  | .freeTransformer => reg s .rdi = transformer
  | _ => True

/-- The source of the saved values is the main entry on this very execution prefix. -/
def Saved (l : Launch) (c : Cut) (ds : List Decision) : Prop :=
  let s := atPrefix l ds
  match c with
  | .elf => s = l.initial
  | .main => Word s (reg s .rsp) 8 0x405ef3
  | _ => ∃ entered tail, ds = entered ++ tail ∧ AtPC l (atPrefix l entered) Cut.main.pc ∧
      let entry := atPrefix l entered
      let base := reg entry .rsp - 968
      match c with
      | .mainBack | .exit =>
        reg s .rsp = (if c = .mainBack then reg entry .rsp + 8 else reg entry .rsp) ∧
        ∀ save ∈ savedRegisters, reg s save.1 = reg entry save.1
      | _ => innerFrame l c ds base ∧ reg s .rsp + BitVec.ofNat 64 (callerDepth c) = base ∧ Word s (base+968) 8 0x405ef3 ∧
        ∀ save ∈ savedRegisters, Word s (base + BitVec.ofNat 64 save.2) 8 (reg entry save.1).toNat

/-- Named facts at a reached cut all share a decision prefix and its actual heap. -/
structure CutState (l : Launch) (c : Cut) (ds : List Decision) (H : HeapState) : Prop where
  launch : LaunchFacts l
  heap : HeapAt l ds H
  closed : CallLegs.OrdinaryTravel.OutsideHeap l ds
  budget : BudgetAt l c H
  files : StdioInv l (atPrefix l ds) H
  kernel : KernelFacts l (atPrefix l ds)
  reentry : Reentry (atPrefix l ds)
  saved : Saved l c ds
  shutdown : CallLegs.ExitReads (atPrefix l ds).external
  tid : c ≠ .elf → memLoad (atPrefix l ds).external 0x4180a8 32 = BitVec.ofNat 32 l.tid.val
  auxv : c ≠ .elf → H.ctx.initDone = 0 → Readable (atPrefix l ds).external 0x417368 8 ∧
    Auxv (atPrefix l ds) H (memLoad (atPrefix l ds).external 0x417368 64)
  extra : CutExtra c l ds H (atPrefix l ds)

def carry : Carry := fun l c s => ∃ ds H, (Ladder.trace P l.initial ds).ending = .exhausted ∧
  atPrefix l ds = s ∧ CutState l c ds H

theorem carry.reentry {l c s} (h : carry l c s) : Reentry s := by
  obtain ⟨_, _, _, rfl, cut⟩ := h
  exact cut.reentry

theorem carry.onlyTask {l c s} (h : carry l c s) : OnlyTask s l.tid := by
  obtain ⟨_, _, _, rfl, cut⟩ := h
  obtain ⟨task, _, staged, _⟩ := cut.kernel.staged
  intro tid other found
  have member := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
  rw [staged.alone, List.mem_singleton] at member
  exact congrArg Prod.fst member

theorem startState {l : Launch} (facts : LaunchFacts l) : CutState l .elf [] (firstHeap l) :=
  ⟨facts,⟨facts.heap,rfl,⟨[],0,.start⟩⟩,CallLegs.OrdinaryTravel.outsideAtStart l,rfl,facts.files,facts.kernel,
    Reentry.atLaunch l,rfl,
    facts.shutdown,fun ne => (ne rfl).elim,fun ne => (ne rfl).elim,rfl⟩

theorem start {l : Launch} (facts : LaunchFacts l) : carry l .elf l.initial ∧ CutCharge l l.initial :=
  ⟨⟨[], firstHeap l, rfl, rfl, startState facts⟩, facts.files.budget⟩

end ProvableZdr.Llama2c.Composition.Concrete
