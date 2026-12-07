import ProvableZdr.Llama2c.ChatLoop.ChatEntry
import ProvableZdr.Llama2c.ChatLoop.ChatPersistent
import ProvableZdr.Llama2c.ChatLoop.Output.PipeMemoryTimers
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Backing
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Pipes
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Expiry
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.NativeNextPage
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words
import ProvableZdr.Llama2c.Main.Exit.StdoutProbe
import ProvableZdr.Llama2c.Main.Cleanup.StdinReply
import ProvableZdr.Llama2c.Main.LegPlans.Cleanup
import ProvableZdr.Llama2c.CallLegs.LinkedReentry
import ProvableZdr.Llama2c.Calls.AllocatorReplies.AfterReply
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Safety
import ProvableZdr.Llama2c.Pipe.Device
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Effect
import ProvableZdr.Llama2c.Musl.Stdio.Interior


/-! Physical transport for reached chat instructions, timers and syscall replies. -/

namespace ProvableZdr.Llama2c.ChatLoop

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Memory
open LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs
open Mallocng Mallocng.ScratchDepth.Interior Musl.Stdio

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

/-! ## 1. Physical and backing-independent invariants -/

/-- Complete physical invariant carried across chat's entire interior walk. -/
structure ChatPhysInv (l : Launch) (s : KernelState) : Prop where
  safe : Safe l.initial s l.tid l.ports
  pipe : PipeFrame l s
  kernel : KernelFacts l s
  only : OnlyTask s l.tid

theorem ChatPhysInv.ofCut {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds)) :
    ChatPhysInv l (atPrefix l ds) :=
  ⟨here.1.2.2, cut.files.endpoints, cut.kernel, here.2.1.onlyTask⟩

theorem ChatPhysInv.toPhysicalFacts {l s} (h : ChatPhysInv l s)
    (hcur : s.external.current = some l.tid) :
    Calls.AllocatorReplies.PhysicalFacts l s :=
  Calls.AllocatorReplies.PhysicalFacts.entry h.safe h.pipe h.kernel.toKernelStore hcur

theorem ChatPhysInv.noExternalZombie {l s} (h : ChatPhysInv l s) :
    NoExternalZombie s.external := by
  obtain ⟨_, _, hs, _⟩ := h.kernel.staged
  exact hs.zombies

/-! ## 2. Basic helpers: `ReachableTimersQuiet`, `replyRule_observed`, user step, timer expiry -/

theorem reachableTimersQuiet_of_safe {l : Launch} {s : KernelState}
    (safe : Safe l.initial s l.tid l.ports) : Llama2c.ReachableTimersQuiet s l.tid := by
  intro fd f st dl hfd htgt
  rcases safe.opened fd f hfd with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨hf, _⟩
  · rw [hp] at htgt; cases htgt
  · rw [hp] at htgt; cases htgt
  · rcases hf with hf | hf <;> (rw [hf] at htgt; cases htgt)

private theorem argsOk_v5 {n a} (h : Spec.Llama2c.ttyArgsOk n a = true) :
    Spec.Llama2c.argsOk n a = true := by
  by_cases h8 : n = 8
  · subst h8
    change (a.arg1 == 3 && a.arg2 == 0 &&
      (a.arg3 == Spec.Llama2c.SEEK_CUR || a.arg3 == Spec.Llama2c.SEEK_END)) = true at h
    change ((a.arg1 == 3 && a.arg2 == 0 &&
      (a.arg3 == Spec.Llama2c.SEEK_CUR || a.arg3 == Spec.Llama2c.SEEK_END)) ||
      (a.arg1 == 0 && a.arg3 == Spec.Llama2c.SEEK_CUR)) = true
    exact Bool.or_eq_true_iff.mpr (.inl h)
  · have heq : Spec.Llama2c.argsOk n a = Spec.Llama2c.ttyArgsOk n a := by
      unfold Spec.Llama2c.argsOk Spec.Llama2c.ttyArgsOk
      have h8a : n ≠ Spec.Llama2c.SYS_lseek := h8
      simp only [h8a, ↓reduceIte]
    rw [heq]; exact h

private theorem callOk_v5 {tid before c} (h : Spec.Llama2c.TtyCallOk tid before c) :
    Spec.Llama2c.CallOk tid before c :=
  ⟨h.1, argsOk_v5 h.2.1, h.2.2⟩

/-- Every reply passing `replyRule` at the lone chat thread satisfies `Observed`. -/
theorem replyRule_observed {l : Launch} {s : KernelState} {a : List Answer}
    (hcur : s.external.current = some l.tid)
    (hrule : replyRule (s, .reply a)) :
    Observed l s (.reply a) := by
  refine ⟨?_, by simp [Composition.decodeAt]⟩
  intro p hp
  have hpEq : p.1 = s := by
    simp only [Composition.callAt] at hp
    cases hcomp : Ladder.completedSyscall Spec.P s a with
    | none => simp [hcomp] at hp
    | some c => simp [hcomp] at hp; rw [hp]
  have h1 := hrule p hp
  have htid : p.2.tid = l.tid := Option.some.inj (h1.1.symm.trans hcur)
  rw [hpEq]
  exact callOk_v5 (htid ▸ h1.2)

private theorem kernelFacts_of_backing {l : Launch} {s z : KernelState}
    (before : KernelFacts l s)
    (store : z.external = { s.external with backing := z.external.backing })
    (frontier : z.external.backing.nextPage = s.external.backing.nextPage) :
    KernelFacts l z := by
  refine ⟨⟨by rw [store]; exact ⟨before.noKvm.files, before.noKvm.vms⟩,
    fun t a => by rw [store]; exact before.noHandler t a,
    by rw [store]; exact before.space,
    by rw [store]; exact before.process,
    fun p hp => by rw [frontier]; exact before.allocatedFiles p (by rwa [store] at hp),
    fun a p off hl => by rw [frontier]; exact before.allocatedMappings a p off (by rwa [store] at hl),
    by rw [store]; exact before.filesApart⟩,
    by rw [store]; exact before.armedBound,
    fun fd f st dl hp ht => before.timers fd f st dl (by
      unfold LinuxUserPrelude.descriptorFile? at hp ⊢; rwa [store] at hp) ht,
    by rw [store]; exact before.taskProcess,
    by rw [store]; exact before.dataLimit,
    by rw [store]; exact before.nofileLimit,
    by rw [store]; exact before.fsContext,
    by rw [store]; exact before.fileSystem,
    by rw [store]; exact before.idsMapped,
    fun id => by rw [store]; exact before.socketAbsent id,
    by rw [store]; obtain ⟨tk, proc, hs, hge, hfh⟩ := before.staged
       exact ⟨tk, proc, ⟨hs.found, hs.group, hs.alone, hs.robust, hs.outsideInit, hs.children,
         hs.modeled, hs.external, hs.notifying, hs.zombies⟩, hge, hfh⟩,
    by rw [store]; exact before.low,
    by rw [store]; exact before.quiet⟩

theorem ChatPhysInv.of_userStep {l : Launch} {x y : KernelState}
    (h : ChatPhysInv l x)
    (hstore : y.external = { x.external with backing := y.external.backing })
    (hnextPage : y.external.backing.nextPage = x.external.backing.nextPage)
    (hfiles : FileSystemUnchanged x y) :
    ChatPhysInv l y := by
  refine ⟨Main.BuildTokenizerSampler.safeBacking h.safe hstore hfiles.2,
    Main.BuildTokenizerSampler.pipeFrameBacking h.pipe hstore,
    kernelFacts_of_backing h.kernel hstore hnextPage, ?_⟩
  intro t u hu
  apply h.only t u
  unfold KernelData.task? at hu ⊢
  rw [hstore] at hu
  exact hu

private theorem staged_afterExpiry {k : KernelData} {tid : Tid}
    (h : LaunchState.Staged k tid) (file : OpenFileId) (st : Timerfd.State) (dl : Deadline) (tm : TimeState) :
    LaunchState.Staged (expiredKernel k file st dl tm) tid := by
  obtain ⟨task, proc, s, hge, hfh⟩ := h
  exact ⟨task, proc, ⟨s.found, s.group, s.alone, s.robust, s.outsideInit, s.children,
    s.modeled, s.external, s.notifying, s.zombies⟩, hge, hfh⟩

theorem kernelFacts_afterExpiry {l : Launch} {s : KernelState} {file : OpenFileId}
    {opened : OpenFile} {st : Timerfd.State} {dl : Deadline} {tm : TimeState}
    (hk : KernelFacts l s) (safe : Safe l.initial s l.tid l.ports)
    (hopen : s.external.openFiles.openFiles.get? file = some opened)
    (htgt : opened.target = .timerfd st)
    (harmed : st.timer = .armed dl) :
    KernelFacts l { s with external := expiredKernel s.external file st dl tm } := by
  have hsafe' := Main.BuildTokenizerSampler.safeAfterExpiry dl tm safe hopen htgt
  have hspent : armedCount (expiredKernel s.external file st dl tm) + 1 = armedCount s.external :=
    armedCount_expired s.external file opened st dl tm hopen htgt harmed
  refine ⟨⟨noKvm_expiredKernel hk.noKvm file st dl tm, hk.noHandler, hk.space, hk.process,
    hk.allocatedFiles, hk.allocatedMappings, hk.filesApart⟩,
    by dsimp only; have := hk.armedBound; omega,
    reachableTimersQuiet_of_safe hsafe',
    hk.taskProcess, hk.dataLimit, hk.nofileLimit, hk.fsContext, hk.fileSystem, hk.idsMapped,
    hk.socketAbsent, staged_afterExpiry hk.staged file st dl tm,
    hk.low, hk.quiet⟩

theorem ChatPhysInv.of_expiry {l : Launch} {x y : State Img.image} {file answers}
    (h : ChatPhysInv l x.machine) (ag : Agrees Img.instrs.lifting x)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.trigger file answers) = .next y []) :
    ChatPhysInv l y.machine := by
  rcases ag.trigger_every file answers with rej | ⟨opened, st, dl, tm, hopen, htgt, harmed, fired, _⟩
  · rw [rej] at go; cases go
  rw [fired] at go; cases go
  exact ⟨Main.BuildTokenizerSampler.safeAfterExpiry dl tm h.safe hopen htgt,
    Main.BuildTokenizerSampler.pipeFrameAfterExpiry dl tm h.pipe hopen htgt,
    kernelFacts_afterExpiry h.kernel h.safe hopen htgt harmed,
    onlyTask_expiredKernel h.only file st dl tm⟩

/-! ## 3. Unified `MemoryPhase` transport (syscall entry, `ioctl`, `lseek`, `brk`, `mmap`, `mprotect`, `munmap`) -/

private theorem toList_setTask_same {k : KernelData} {tid : Tid} {task task' : Task}
    (halone : k.tasks.toList = [(tid, task)]) :
    (k.setTask tid task').tasks.toList = [(tid, task')] := by
  have hlen : (k.setTask tid task').tasks.toList.length = 1 := by
    rw [Std.TreeMap.length_toList]
    change (k.tasks.insert tid task').size = 1
    have hmem : tid ∈ k.tasks :=
      Std.TreeMap.mem_iff_isSome_getElem?.mpr (by
        have hf : k.tasks.get? tid = some task :=
          Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (by rw [halone]; exact List.mem_cons_self)
        rw [Std.TreeMap.get?_eq_getElem?] at hf; simp [hf])
    rw [Std.TreeMap.size_insert, Std.TreeMap.contains_iff_mem.mpr hmem]
    simp [← Std.TreeMap.length_toList, halone]
  cases hlist : (k.setTask tid task').tasks.toList with
  | nil => rw [hlist] at hlen; cases hlen
  | cons p rest =>
    cases rest with
    | cons _ _ => rw [hlist] at hlen; cases hlen
    | nil =>
      have hhit : (tid, task') ∈ (k.setTask tid task').tasks.toList :=
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr (by
          change (k.setTask tid task').task? tid = some task'
          rw [task?_setTask, ite_eq_left rfl])
      rw [hlist, List.mem_singleton] at hhit
      rw [← hhit]

private theorem staged_of_memoryPhase {k out : KernelData} {tid : Tid} {task : Task} {ph : Task.Phase}
    (h : LaunchState.Staged k tid) (found : k.task? tid = some task)
    (hsame : { out with spaces := k.spaces, backing := k.backing } = k.setTask tid { task with phase := ph }) :
    LaunchState.Staged out tid := by
  obtain ⟨tk, proc, s, hge, hfh⟩ := h
  obtain rfl := Option.some.inj (s.found.symm.trans found)
  have htasks : out.tasks = (k.setTask tid { tk with phase := ph }).tasks := by
    simpa [KernelData.setTask] using congrArg KernelData.tasks hsame
  have hprocs : out.processes = k.processes := by
    simpa [KernelData.setTask] using congrArg KernelData.processes hsame
  have hnot : out.notifyingChild = k.notifyingChild := by
    simpa [KernelData.setTask] using congrArg KernelData.notifyingChild hsame
  have hfound' : out.task? tid = some { tk with phase := ph } := by
    unfold KernelData.task?; rw [htasks]; exact by
      change (k.setTask tid { tk with phase := ph }).task? tid = _; rw [task?_setTask, ite_eq_left rfl]
  have halone' : out.tasks.toList = [(tid, { tk with phase := ph })] := by
    rw [htasks]; exact toList_setTask_same s.alone
  have hgroup' : out.process? tk.process = some proc := by
    unfold KernelData.process?; rw [hprocs]; exact s.group
  have hchildren' : out.childrenOf tid = [] := by
    unfold KernelData.childrenOf; rw [hprocs]; exact s.children
  have hzombies' : NoExternalZombie out := by
    exact s.zombies.of_processes hprocs
  exact ⟨{ tk with phase := ph }, proc,
    ⟨hfound', hgroup', halone', s.robust, s.outsideInit, hchildren', s.modeled, s.external,
      hnot.trans s.notifying, hzombies'⟩, hge, hfh⟩

theorem kernelFacts_of_memoryPhase {l : Launch} {s z : KernelState}
    (hk : KernelFacts l s) (safeZ : Safe l.initial z l.tid l.ports)
    (hcur : s.external.current = some l.tid)
    (hspZ : ∃ sp, z.external.currentSpace? = some sp)
    (mp : Calls.AllocatorReplies.MemoryPhase l.tid s.external z.external)
    (upd : Calls.AllocatorReplies.Update l.ports.model s.external z.external)
    (apart : Basic.Space.FilesApart z.external)
    (low : LaunchState.LowPages (Memory.space z.external)) :
    KernelFacts l z := by
  obtain ⟨task, ph, found, hsame⟩ := mp
  have hcurrZ : z.external.current = some l.tid :=
    (show z.external.current = s.external.current by simpa [KernelData.setTask] using congrArg KernelData.current hsame).trans hcur
  have htasksZ : z.external.tasks = (s.external.setTask l.tid { task with phase := ph }).tasks := by
    simpa [KernelData.setTask] using congrArg KernelData.tasks hsame
  have hprocsZ : z.external.processes = s.external.processes := by
    simpa [KernelData.setTask] using congrArg KernelData.processes hsame
  have htablesZ : z.external.fileTables = s.external.fileTables := by
    simpa [KernelData.setTask] using congrArg KernelData.fileTables hsame
  have hopensZ : z.external.openFiles = s.external.openFiles := by
    simpa [KernelData.setTask] using congrArg KernelData.openFiles hsame
  have hfsCtxZ : z.external.fsContexts = s.external.fsContexts := by
    simpa [KernelData.setTask] using congrArg KernelData.fsContexts hsame
  have hfsZ : z.external.fileSystem = s.external.fileSystem := by
    simpa [KernelData.setTask] using congrArg KernelData.fileSystem hsame
  have hhostZ : z.external.hostFacts = s.external.hostFacts := by
    simpa [KernelData.setTask] using congrArg KernelData.hostFacts hsame
  have hsocksZ : z.external.sockets = s.external.sockets := by
    simpa [KernelData.setTask] using congrArg KernelData.sockets hsame
  have hdriversZ : z.external.drivers = s.external.drivers := by
    simpa [KernelData.setTask] using congrArg KernelData.drivers hsame
  have htaskTid : z.external.task? l.tid = some { task with phase := ph } := by
    unfold KernelData.task?; rw [htasksZ]
    change (s.external.setTask l.tid { task with phase := ph }).task? l.tid = _
    rw [task?_setTask, ite_eq_left rfl]
  have hcurProcEq : z.external.currentProcess? = s.external.currentProcess? := by
    simp [KernelData.currentProcess?, KernelData.currentTask?, hcurrZ, hcur, htaskTid, found,
      KernelData.process?, hprocsZ]
  have hcurFtEq : z.external.currentFileTable? = s.external.currentFileTable? := by
    simp [KernelData.currentFileTable?, KernelData.currentTask?, hcurrZ, hcur, htaskTid, found,
      KernelData.fileTable?, htablesZ]
  have hcurFsEq : z.external.currentFsContext? = s.external.currentFsContext? := by
    simp [KernelData.currentFsContext?, KernelData.currentTask?, hcurrZ, hcur, htaskTid, found,
      KernelData.fsContext?, hfsCtxZ]
  refine ⟨⟨⟨by intro id f hf; exact hk.noKvm.files id f (hopensZ ▸ hf), hdriversZ ▸ hk.noKvm.vms⟩,
    ?_, ?_, hcurProcEq.symm ▸ hk.process, upd.allocated.files, upd.allocated.mapped, apart⟩,
    by simpa only [armedCount, armedTimers, hopensZ] using hk.armedBound,
    reachableTimersQuiet_of_safe safeZ, ?_,
    hk.dataLimit.of_currentProcess hcurProcEq,
    hcurProcEq.symm ▸ hk.nofileLimit,
    hcurFsEq.symm ▸ hk.fsContext,
    hfsZ.trans hk.fileSystem,
    hhostZ.symm ▸ hk.idsMapped,
    fun id => by simpa only [KernelData.socket?, hsocksZ] using hk.socketAbsent id,
    staged_of_memoryPhase hk.staged found hsame,
    low, ?_⟩
  · intro t a ha
    apply hk.noHandler t a
    refine (HandlerAt.congr (k₀ := s.external) (k := z.external) ?_ hprocsZ).mp ha
    have ht : z.external.task? t = (s.external.setTask l.tid { task with phase := ph }).task? t := by
      unfold KernelData.task?; rw [htasksZ]
    rw [ht]
    by_cases eq : l.tid = t
    · subst t; rw [task?_setTask, ite_eq_left rfl, found]; rfl
    · rw [task?_setTask, ite_eq_right eq]
  · obtain ⟨sp, hsp⟩ := hspZ
    have hmem : Memory.space z.external = sp := by simp [Memory.space, hsp]
    have hok : Basic.Space.RegionsOk sp := hmem ▸ upd.ordered
    exact ⟨sp, hsp, hok.1, hok.2⟩
  · intro tk htk
    rw [htaskTid] at htk; cases Option.some.inj htk
    exact hk.taskProcess task found
  · intro t u hu
    unfold KernelData.task? at hu; rw [htasksZ] at hu
    change (s.external.setTask l.tid { task with phase := ph }).task? t = some u at hu
    rw [task?_setTask] at hu
    by_cases eq : l.tid = t
    · subst t; rw [ite_eq_left rfl] at hu; cases hu
      have hq := hk.quiet l.tid task found
      exact ⟨hq.filters, hq.signals, hq.registration, hq.notify⟩
    · rw [ite_eq_right eq] at hu; exact hk.quiet t u hu

theorem ChatPhysInv.of_memoryReply {l : Launch} {s z : KernelState}
    (h : ChatPhysInv l s)
    (hcur : s.external.current = some l.tid)
    (hcurZ : z.external.current = some l.tid)
    (huserZ : Main.BuildTokenizerSampler.UserOrSyscall z l.tid)
    (hspZ : ∃ sp, z.external.currentSpace? = some sp)
    (mp : Calls.AllocatorReplies.MemoryPhase l.tid s.external z.external)
    (upd : Calls.AllocatorReplies.Update l.ports.model s.external z.external)
    (apart : Basic.Space.FilesApart z.external)
    (low : LaunchState.LowPages (Memory.space z.external)) :
    ChatPhysInv l z ∧ armedCount z.external = armedCount s.external := by
  obtain ⟨task, ph, found, hsame⟩ := mp
  obtain ⟨sp0, hsp0, _⟩ := h.kernel.space
  have hsp0' : s.external.space? task.space = some sp0 := by
    simpa only [KernelData.currentSpace?, KernelData.currentTask?, hcur, Option.bind_some, found] using hsp0
  have hold : MappedOnly s s l.tid l.ports.model := fun t q ht hq =>
    ⟨(h.safe.mapped t q ht hq).1, fun _ m hm ex => ⟨t, q, m, ht, hq, hm, ex⟩⟩
  have hmaps : MappedOnly s z l.tid l.ports.model :=
    upd.toMemoryReply.mappedOnly hold hcur hcurZ ⟨task, sp0, found, hsp0'⟩
  have hsafeZ : Safe l.initial z l.tid l.ports :=
    Main.BuildTokenizerSampler.safeAtPhase found hsame huserZ upd.files hmaps h.safe
  have hpipeZ : PipeFrame l z := Calls.AllocatorReplies.MemoryPhase.pipe h.pipe ⟨task, ph, found, hsame⟩
  have hkZ : KernelFacts l z :=
    kernelFacts_of_memoryPhase h.kernel hsafeZ hcur hspZ ⟨task, ph, found, hsame⟩ upd apart low
  have honlyZ : OnlyTask z l.tid := by
    intro t u hu
    have htasksZ : z.external.tasks = (s.external.setTask l.tid { task with phase := ph }).tasks := by
      simpa [KernelData.setTask] using congrArg KernelData.tasks hsame
    unfold KernelData.task? at hu; rw [htasksZ] at hu
    change (s.external.setTask l.tid { task with phase := ph }).task? t = some u at hu
    rw [task?_setTask] at hu
    by_cases eq : l.tid = t
    · exact eq.symm
    · rw [ite_eq_right eq] at hu; exact h.only t u hu
  have hopensZ : z.external.openFiles = s.external.openFiles := by
    simpa [KernelData.setTask] using congrArg KernelData.openFiles hsame
  exact ⟨⟨hsafeZ, hpipeZ, hkZ, honlyZ⟩, by simp only [armedCount, armedTimers, hopensZ]⟩

/-- Syscall entry (`PhaseChanged`) preserves `ChatPhysInv`. -/
theorem ChatPhysInv.of_phaseChanged {l : Launch} {s z : KernelState}
    (h : ChatPhysInv l s)
    (hcur : s.external.current = some l.tid)
    (ch : PhaseChanged s.external z.external l.tid)
    (huserZ : Main.BuildTokenizerSampler.UserOrSyscall z l.tid) :
    ChatPhysInv l z := by
  have pf := h.toPhysicalFacts hcur
  obtain ⟨task, ph, found, _, _, hz⟩ := ch
  have hmp : Calls.AllocatorReplies.MemoryPhase l.tid s.external z.external :=
    ⟨task, ph, found, by rw [hz]; rfl⟩
  have hcurZ : z.external.current = some l.tid := by rw [hz]; exact hcur
  have htaskZ : z.external.task? l.tid = some { task with phase := ph } := by
    rw [hz, task?_setTask, ite_eq_left rfl]
  have hspEq : z.external.currentSpace? = s.external.currentSpace? := by
    unfold KernelData.currentSpace? KernelData.currentTask?
    rw [hcurZ, hcur, Option.bind_some, Option.bind_some, htaskZ, found, Option.bind_some, Option.bind_some]
    unfold KernelData.space?; rw [hz]; rfl
  obtain ⟨sp, hsp, _⟩ := h.kernel.space
  have hmem : Memory.space z.external = Memory.space s.external := by simp [Memory.space, hspEq]
  have hupd : Calls.AllocatorReplies.Update l.ports.model s.external z.external :=
    ⟨⟨hmem.symm ▸ pf.space.regions, fun a mp hm hx => ⟨mp, hmem ▸ hm, hx⟩,
      ⟨by rw [hz]; exact pf.space.allocated.files,
       fun x p off hl => by rw [hmem] at hl; rw [hz]; exact pf.space.allocated.mapped x p off hl⟩,
      by rw [hz]; rfl, fun _ _ _ _ => by rw [hz]; rfl⟩, hmem.symm ▸ pf.space.ordered⟩
  have hapart : Basic.Space.FilesApart z.external := by
    intro x mp p hm hwr hbk
    rw [hmem] at hm
    rw [hz]
    exact h.kernel.filesApart x mp p hm hwr hbk
  have hlow : LaunchState.LowPages (Memory.space z.external) := hmem.symm ▸ h.kernel.low
  exact (h.of_memoryReply hcur hcurZ huserZ ⟨sp, hspEq.trans hsp⟩ hmp hupd hapart hlow).1

/-! ## 4. Pipe reply transport (all 4 shapes: `read`, `readv`, `write`, `writev`) -/

/-- Minimal kernel mutation performed by any accepted pipe read/write handler
    (before the engine resets the caller's phase to `.user`). -/
structure PipeKernelPost (k k' : KernelData) : Prop where
  sameStruct : ∃ bk ps,
    k' = { k with backing := bk, pipes := ps } ∨
    ∃ ep, k' = { k with backing := bk, pipes := ps, openFiles := k.openFiles.mapEpolls ep }
  nextPage : k'.backing.nextPage = k.backing.nextPage
  fsBytes : ∀ p ∈ k.fileSystem.pages, ∀ off : Fin BackingStore.pageSize,
    k'.backing.read p off = k.backing.read p off

private theorem PipeKernelPost.refl (k : KernelData) : PipeKernelPost k k :=
  ⟨⟨k.backing, k.pipes, .inl rfl⟩, rfl, fun _ _ _ => rfl⟩

private theorem PipeKernelPost.of_afterWrite (k : KernelData) (id : PipeId) (q : LinuxUser.Pipe) :
    PipeKernelPost k (Pipe.afterWrite k id q) :=
  ⟨⟨k.backing, k.pipes.insert id q, .inr ⟨_, rfl⟩⟩, rfl, fun _ _ _ => rfl⟩

private theorem applyWrites_nextPage (sp : AddressSpace) (bk : BackingStore)
    (ws : List (Nat × UInt8)) :
    (Pipe.applyWrites sp bk ws).nextPage = bk.nextPage := by
  induction ws generalizing bk with
  | nil => rfl
  | cons w ws ih =>
    change (Pipe.applyWrites sp (sp.writeByte bk w.1 w.2) ws).nextPage = bk.nextPage
    rw [ih]
    unfold AddressSpace.writeByte
    cases sp.resolve w.1 with
    | none => rfl
    | some _ => rfl

private theorem writable_of_pipeAccess {s : KernelState} {sp : AddressSpace}
    (bs : List UserBuffer) (xs : List UInt8) (left : Nat) (cap : xs.length ≤ left)
    (access : PipeAccess s sp .write bs left) :
    ∀ w ∈ Pipe.scatterWrites bs xs, ∃ mp, sp.mappingAt? w.1 = some mp ∧ mp.permissions.write = true := by
  induction bs generalizing xs left with
  | nil => simp [Pipe.scatterWrites]
  | cons b bs ih =>
    obtain ⟨head, tail⟩ := access
    intro w mem
    rcases List.mem_append.mp mem with inside | later
    · obtain ⟨pair, member, eq⟩ := List.mem_map.mp inside
      subst w
      have offset := List.snd_lt_of_mem_zipIdx member
      simp only [List.length_take] at offset
      have ⟨_, full⟩ := head (by omega)
      have ⟨m, found, hperm, _⟩ := Pipe.copyPage_of_full (p := b.address + pair.2) full (by omega) (by omega)
      have hwr : m.permissions.write = true := by
        simp only [AddressSpace.Mapping.kernelAllows, AddressSpace.Permissions.allows,
          Bool.and_eq_true] at hperm
        exact hperm.1
      exact ⟨m, found, hwr⟩
    · exact ih _ _ (by simp only [List.length_drop]; omega) tail w later

private theorem PipeKernelPost.of_afterRead {l : Launch} {s : KernelState} {e : SyscallEntry}
    (r : PipeRequest l s e) (hread : r.writing = false)
    (hapart : Basic.Space.FilesApart s.external) (q : LinuxUser.Pipe) (used copied : Nat)
    {bk : BackingStore}
    (hbk : bk = Pipe.applyWrites r.space s.external.backing (Pipe.sourceWrites r copied)) :
    PipeKernelPost s.external (Pipe.afterRead s.external bk l.ports.source q used) := by
  have hmemSp : Memory.space s.external = r.space := by simp [Memory.space, r.selected]
  have hnp : bk.nextPage = s.external.backing.nextPage := by
    rw [hbk]; exact applyWrites_nextPage ..
  have hfs : ∀ p ∈ s.external.fileSystem.pages, ∀ off : Fin BackingStore.pageSize,
      bk.read p off = s.external.backing.read p off := by
    intro p hp off
    rw [hbk]
    apply Pipe.applyWrites_outsideCell
    intro w hw hloc
    have hacc := r.access
    simp only [hread, Bool.false_eq_true, ite_false] at hacc
    obtain ⟨mp, hmp, hwr⟩ := writable_of_pipeAccess r.buffers _ _
      (by simp only [List.length_take]; exact Nat.min_le_right ..) hacc w hw
    have hback : mp.backing = some p := by
      unfold LinuxUserProofs.Memory.location AddressSpace.resolve at hloc
      rw [hmp] at hloc
      cases hb : mp.backing with
      | none => simp [hb] at hloc
      | some q' =>
        simp [hb] at hloc
        rw [hloc.1]
    exact hapart w.1 mp p (hmemSp.symm ▸ hmp) hwr hback hp
  dsimp only [Pipe.afterRead]
  split
  · exact ⟨⟨bk, _, .inr ⟨_, rfl⟩⟩, hnp, hfs⟩
  · exact ⟨⟨bk, _, .inl rfl⟩, hnp, hfs⟩

private theorem PipeKernelPost.fields {k k' : KernelData} (h : PipeKernelPost k k') :
    k'.current = k.current ∧ k'.tasks = k.tasks ∧ k'.processes = k.processes ∧
    k'.spaces = k.spaces ∧ k'.fileTables = k.fileTables ∧ k'.fsContexts = k.fsContexts ∧
    k'.fileSystem = k.fileSystem ∧ k'.hostFacts = k.hostFacts ∧ k'.sockets = k.sockets ∧
    k'.ttys = k.ttys ∧ k'.kvm = k.kvm ∧ k'.notifyingChild = k.notifyingChild ∧
    armedCount k' = armedCount k ∧ (NoKvm k → NoKvm k') ∧
    ∀ id f, k.openFiles.openFiles.get? id = some f →
      ((∃ p, f.target = .pipe p) ∨ ∃ ino, f.target = .file ino) →
      k'.openFiles.openFiles.get? id = some f := by
  obtain ⟨bk, ps, rfl | ⟨ep, rfl⟩⟩ := h.sameStruct
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun hk => ⟨hk.files, hk.vms⟩, fun _ _ hf _ => hf⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      armedCount_mapEpolls { k with backing := bk, pipes := ps } ep,
      fun hk => Pipe.noKvm_epolls (k := { k with backing := bk, pipes := ps }) ⟨hk.files, hk.vms⟩ ep, ?_⟩
    intro id f hf hkind
    simp only [OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
    rw [Std.TreeMap.get?_eq_getElem?] at hf
    rw [hf, Option.map_some, Option.some.injEq]
    cases f with
    | mk tgt off st =>
      rcases hkind with ⟨p, rfl⟩ | ⟨ino, rfl⟩ <;> rfl

theorem ChatPhysInv.of_pipeReply {l : Launch} {x y : KernelState} {e : SyscallEntry}
    {r : PipeRequest l x e} {a : List Answer} {task : Task} {k' : KernelData} {v : BitVec 64}
    (h : ChatPhysInv l x) (hcur : x.external.current = some l.tid)
    (htask : x.external.task? l.tid = some task)
    (hret : PipeReturned r a y)
    (hpost : PipeKernelPost x.external k')
    (hy : y = returned x e v (k'.setTask l.tid { task with phase := .user })) :
    ChatPhysInv l y ∧ armedCount y.external = armedCount x.external := by
  obtain ⟨hcur', htasks', hprocs', hspaces', hft', hfsCtx', hfs', hhost', hsocks', httys',
    hkvm', hnot', harmed', hnoKvm', hfiles'⟩ := hpost.fields
  have hyExt : y.external = k'.setTask l.tid { task with phase := .user } := by rw [hy]; rfl
  have htaskY : y.external.task? l.tid = some { task with phase := .user } := by
    rw [hyExt, task?_setTask, ite_eq_left rfl]
  have hcurY : y.external.current = some l.tid := by rw [hyExt]; exact hcur'.trans hcur
  have htasksY : y.external.tasks = (x.external.setTask l.tid { task with phase := .user }).tasks := by
    rw [hyExt]; change (k'.tasks.insert l.tid _) = (x.external.tasks.insert l.tid _); rw [htasks']
  have hcurSpEq : y.external.currentSpace? = x.external.currentSpace? := by
    unfold KernelData.currentSpace? KernelData.currentTask?
    rw [hcurY, hcur, Option.bind_some, Option.bind_some, htaskY, htask, Option.bind_some, Option.bind_some]
    unfold KernelData.space?; rw [hyExt]; change k'.spaces.get? _ = _; rw [hspaces']
  have hmemY : Memory.space y.external = Memory.space x.external := by simp [Memory.space, hcurSpEq]
  have hfsY : FileSystemUnchanged l.initial y := by
    refine ⟨(by rw [hyExt]; exact hfs'.trans h.safe.files.1), fun pg hpg off hoff => ?_⟩
    have h1 : y.external.backing.read pg off = x.external.backing.read pg off := by
      rw [hyExt]; exact hpost.fsBytes pg (h.safe.files.1 ▸ hpg) ⟨off, hoff⟩
    exact h1.trans (h.safe.files.2 pg hpg off hoff)
  have hopenedY : ∀ fd f, descriptorFile? y l.tid fd = some f →
      (fd = 0 ∧ f.target = .pipe l.ports.source) ∨ ((fd = 1 ∨ fd = 2) ∧ f.target = .pipe l.ports.sink) ∨
      ((f.target = .file l.ports.model ∨ f.target = .file l.ports.tokenizer) ∧ f.status.toNat % 4 = 0) := by
    intro fd f hfd
    have hfd' : descriptorFile? x l.tid fd = some f := by
      have hftY : y.external.fileTable? task.fileTable = x.external.fileTable? task.fileTable := by
        unfold KernelData.fileTable?; rw [hyExt]; change k'.fileTables.get? _ = _; rw [hft']
      unfold descriptorFile? at hfd ⊢
      simp only [bind, Option.bind, htaskY, htask, hftY] at hfd ⊢
      cases htbl : x.external.fileTable? task.fileTable with
      | none => rw [htbl] at hfd; cases hfd
      | some tbl =>
        rw [htbl] at hfd; dsimp only at hfd ⊢
        cases hent : tbl.descriptors.get? fd with
        | none => rw [hent] at hfd; cases hfd
        | some ent =>
          rw [hent] at hfd; dsimp only at hfd ⊢
          cases hof : x.external.openFiles.openFiles.get? ent.openFileId with
          | none =>
            obtain ⟨bk, ps, rfl | ⟨ep, rfl⟩⟩ := hpost.sameStruct
            · rw [hyExt] at hfd
              change x.external.openFiles.openFiles.get? ent.openFileId = some f at hfd
              rw [hof] at hfd; cases hfd
            · rw [hyExt] at hfd
              simp only [KernelData.setTask, OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?,
                Std.TreeMap.getElem?_map] at hfd
              rw [Std.TreeMap.get?_eq_getElem?] at hof
              rw [hof] at hfd; cases hfd
          | some f0 =>
            have hold0 : descriptorFile? x l.tid fd = some f0 := by
              unfold descriptorFile?
              simp only [bind, Option.bind, htask, htbl, hent, hof]
            have hkind : (∃ p, f0.target = .pipe p) ∨ ∃ ino, f0.target = .file ino := by
              rcases h.safe.opened fd f0 hold0 with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨hf0, _⟩
              · exact .inl ⟨_, hp⟩
              · exact .inl ⟨_, hp⟩
              · rcases hf0 with hf0 | hf0 <;> exact .inr ⟨_, hf0⟩
            have hkept := hfiles' ent.openFileId f0 hof hkind
            rw [hyExt] at hfd
            change k'.openFiles.openFiles.get? ent.openFileId = some f at hfd
            rw [hkept] at hfd; cases Option.some.inj hfd; rfl
    exact h.safe.opened fd f hfd'
  have hmappedY : MappedOnly l.initial y l.tid l.ports.model := by
    intro tk sp htk hsp
    rw [htaskY] at htk; cases Option.some.inj htk
    have hsp' : x.external.space? task.space = some sp := by
      unfold KernelData.space? at hsp ⊢; rw [hyExt] at hsp; change k'.spaces.get? _ = some sp at hsp
      rw [hspaces'] at hsp; exact hsp
    exact h.safe.mapped task sp htask hsp'
  have hboundedY : (pipeBytes y l.ports.sink).length ≤ Spec.Llama2c.outMax := by
    obtain ⟨c, val, _, _, _, _, _, hvalLe, hbytes⟩ := hret.completed
    cases hw : r.writing with
    | false =>
      simp only [hw, Bool.false_eq_true, ite_false] at hbytes
      rw [hbytes.1]; exact h.safe.bounded
    | true =>
      simp only [hw, ite_true] at hbytes
      obtain ⟨ch⟩ := r.charge hw
      rw [hbytes.2.1, List.length_append, List.length_take]
      have h1 := ch.bound
      have h2 := ch.demand
      omega
  have hsafeY : Safe l.initial y l.tid l.ports :=
    ⟨hret.completions, hfsY, hopenedY, hmappedY, hret.ttys, hboundedY⟩
  have hcurProcEq : y.external.currentProcess? = x.external.currentProcess? := by
    unfold KernelData.currentProcess? KernelData.currentTask?
    rw [hcurY, hcur, Option.bind_some, Option.bind_some, htaskY, htask, Option.bind_some, Option.bind_some]
    unfold KernelData.process?; rw [hyExt]; change k'.processes.get? _ = _; rw [hprocs']
  have hcurFtEq : y.external.currentFileTable? = x.external.currentFileTable? := by
    unfold KernelData.currentFileTable? KernelData.currentTask?
    rw [hcurY, hcur, Option.bind_some, Option.bind_some, htaskY, htask, Option.bind_some, Option.bind_some]
    unfold KernelData.fileTable?; rw [hyExt]; change k'.fileTables.get? _ = _; rw [hft']
  have hcurFsEq : y.external.currentFsContext? = x.external.currentFsContext? := by
    unfold KernelData.currentFsContext? KernelData.currentTask?
    rw [hcurY, hcur, Option.bind_some, Option.bind_some, htaskY, htask, Option.bind_some, Option.bind_some]
    unfold KernelData.fsContext?; rw [hyExt]; change k'.fsContexts.get? _ = _; rw [hfsCtx']
  have hnoKvmY : NoKvm y.external := by
    have hk' := hnoKvm' h.kernel.noKvm
    exact ⟨by rw [hyExt]; exact hk'.files, by rw [hyExt]; exact hk'.vms⟩
  have hkY : KernelFacts l y := by
    refine ⟨⟨hnoKvmY, ?_, hcurSpEq.symm ▸ h.kernel.space,
      hcurProcEq.symm ▸ h.kernel.process, ?_, ?_, ?_⟩,
      by rw [hyExt]; change armedCount k' ≤ _; rw [harmed']; exact h.kernel.armedBound,
      reachableTimersQuiet_of_safe hsafeY, ?_,
      h.kernel.dataLimit.of_currentProcess hcurProcEq,
      hcurProcEq.symm ▸ h.kernel.nofileLimit,
      hcurFsEq.symm ▸ h.kernel.fsContext,
      by rw [hyExt]; exact hfs'.trans h.kernel.fileSystem,
      by rw [hyExt]; exact (congrArg (·.fileIdentitiesMapped) hhost').trans h.kernel.idsMapped,
      fun sid => by
        have h0 := h.kernel.socketAbsent sid
        revert h0
        unfold KernelData.socket?
        rw [hyExt]
        dsimp only [KernelData.setTask]
        rw [hsocks']
        intro h0; exact h0,
      ?_,
      hmemY.symm ▸ h.kernel.low, ?_⟩
    · intro t a ha
      apply h.kernel.noHandler t a
      refine (HandlerAt.congr (k₀ := x.external) (k := y.external) ?_ (by rw [hyExt]; exact hprocs')).mp ha
      have ht : y.external.task? t = (x.external.setTask l.tid { task with phase := .user }).task? t := by
        unfold KernelData.task?; rw [htasksY]
      rw [ht]
      by_cases eq : l.tid = t
      · subst t; rw [task?_setTask, ite_eq_left rfl, htask]; rfl
      · rw [task?_setTask, ite_eq_right eq]
    · intro p hp
      have hnp : y.external.backing.nextPage = x.external.backing.nextPage := by rw [hyExt]; exact hpost.nextPage
      rw [hnp]; exact h.kernel.allocatedFiles p (by rw [hyExt] at hp; exact hfs' ▸ hp)
    · intro a' p off hl
      have hnp : y.external.backing.nextPage = x.external.backing.nextPage := by rw [hyExt]; exact hpost.nextPage
      rw [hnp]; exact h.kernel.allocatedMappings a' p off (hmemY ▸ hl)
    · intro addr mp p hm hwr hbk
      rw [hmemY] at hm
      rw [hyExt]
      change ¬ p ∈ k'.fileSystem.pages
      rw [hfs']
      exact h.kernel.filesApart addr mp p hm hwr hbk
    · intro tk htk; rw [htaskY] at htk; cases Option.some.inj htk; exact h.kernel.taskProcess task htask
    · obtain ⟨tk, proc, s, hge, hfh⟩ := h.kernel.staged
      obtain rfl := Option.some.inj (s.found.symm.trans htask)
      refine ⟨{ tk with phase := .user }, proc,
        ⟨htaskY, by unfold KernelData.process?; rw [hyExt]; change k'.processes.get? _ = _; rw [hprocs']; exact s.group,
          by rw [htasksY]; exact toList_setTask_same s.alone, s.robust, s.outsideInit,
          by unfold KernelData.childrenOf; rw [hyExt]; change (k'.processes.toList.filterMap _) = []; rw [hprocs']; exact s.children,
          s.modeled, s.external, by rw [hyExt]; exact hnot'.trans s.notifying,
          s.zombies.of_processes (by rw [hyExt]; exact hprocs')⟩, hge, hfh⟩
    · intro t u hu
      unfold KernelData.task? at hu; rw [htasksY] at hu
      change (x.external.setTask l.tid { task with phase := .user }).task? t = some u at hu
      rw [task?_setTask] at hu
      by_cases eq : l.tid = t
      · subst t; rw [ite_eq_left rfl] at hu; cases hu
        have hq := h.kernel.quiet l.tid task htask
        exact ⟨hq.filters, hq.signals, hq.registration, hq.notify⟩
      · rw [ite_eq_right eq] at hu; exact h.kernel.quiet t u hu
  have honlyY : OnlyTask y l.tid := by
    intro t u hu
    unfold KernelData.task? at hu; rw [htasksY] at hu
    change (x.external.setTask l.tid { task with phase := .user }).task? t = some u at hu
    rw [task?_setTask] at hu
    by_cases eq : l.tid = t
    · exact eq.symm
    · rw [ite_eq_right eq] at hu; exact h.only t u hu
  exact ⟨⟨hsafeY, hret.frame, hkY, honlyY⟩, by rw [hyExt]; exact harmed'⟩

/-- Classify every accepted pipe reply (`read`, `readv`, `write`, `writev`) into
    `PipeKernelPost` + `returned`, preserving `ChatPhysInv`, `armedCount`, and
    the syscall continuation RIP. -/
theorem pipeReply_step {l : Launch} {x y : State Img.image} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs} {e : SyscallEntry} {a : List Answer}
    (h : ChatPhysInv l x.machine)
    (pend : PendingCall x l.tid f site cont stack regs)
    (hp : PendingPipe l x.machine e)
    (r : PipeRequest l x.machine e)
    (hgo : (linuxUserVM Img.image Img.instrs.knows).step x (.reply a) = .next y [])
    (hret : PipeReturned r a y.machine) :
    ChatPhysInv l y.machine ∧
    armedCount y.machine.external = armedCount x.machine.external ∧
    Img.image.blockAddr f cont = some (Machine.ThreadContext.capture y.machine).RIP := by
  obtain ⟨task, e', htask, hph', _, _, hback⟩ := pend.entry
  have ⟨_, ⟨task0, htask0, hph0⟩, _⟩ := hp
  obtain rfl := Option.some.inj (htask.symm.trans htask0)
  have heEq : e' = e := by rw [hph'] at hph0; cases hph0; rfl
  subst e'
  have hstep : Engine.step Spec.P x.machine (.reply a) = .next y.machine [] := (step_next hgo).1
  have finish {k' : KernelData} {v : BitVec 64} (hpost : PipeKernelPost x.machine.external k')
      (heq : y.machine = returned x.machine e v (k'.setTask l.tid { task with phase := .user })) :
      ChatPhysInv l y.machine ∧
      armedCount y.machine.external = armedCount x.machine.external ∧
      Img.image.blockAddr f cont = some (Machine.ThreadContext.capture y.machine).RIP := by
    have ⟨hinv, hc⟩ := h.of_pipeReply pend.current htask hret hpost heq
    have hrip : (Machine.ThreadContext.capture y.machine).RIP = (e.complete v).RIP := by
      rw [heq]; rfl
    exact ⟨hinv, hc, hrip.symm ▸ (hback v).1⟩
  have finishBody {body : SysM Outcome} {v : BitVec 64} {k' : KernelData} {rest : List Answer}
      (dispatch : ∃ fn, Syscalls.catalog.lookup (e.context.get .rax &&& 0xffffffff) = some fn ∧
        fn (pipeArgs e) = growingStacks body)
      (hrun : ∀ cpu, body.run ⟨x.machine.external, a, [], some [], cpu⟩ =
        .ok (.returns v, ⟨k', rest, [], some [], cpu⟩))
      (hpost : PipeKernelPost x.machine.external k')
      (hrestart : Errno.restartCode? v = none) :
      ChatPhysInv l y.machine ∧
      armedCount y.machine.external = armedCount x.machine.external ∧
      Img.image.blockAddr f cont = some (Machine.ThreadContext.capture y.machine).RIP := by
    have hf := hpost.fields
    have hkvm' : NoKvm k' := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.kernel.noKvm
    have hcur' : k'.current = some l.tid := hf.1.trans pend.current
    have htask' : k'.task? l.tid = some task := by simpa only [KernelData.task?, hf.2.1] using htask
    have here : k'.currentTask?.isSome = true := by simp [KernelData.currentTask?, hcur', htask']
    have hexec cpu := Pipe.execute_rest dispatch (hrun cpu) hkvm'.allKvmReferenced here
    by_cases hdone : rest = []
    · subst hdone
      have hvis := Pipe.visible_return pend.current htask hph' h.kernel.quiet h.safe.completions
        (fun cpu => by simpa using hexec cpu) hrestart hf.1 hf.2.1
      rw [hstep] at hvis
      have heq := (Step.Result.next.inj hvis.1).1
      exact finish hpost heq
    · have hrej := engine_reply_input x.machine _ _ _ _ .extra pend.current htask hph'
        (h.kernel.quiet _ _ htask).filters (by simpa [hdone] using hexec profileCpu)
      rw [hrej] at hstep; cases hstep
  have handleVector {body : SysM Outcome} {file : OpenFileId} {opened : OpenFile} {id : PipeId}
      {n : BitVec 32} {writing : Bool} {bs : List UserBuffer}
      (dispatch : ∃ fn, catalog.lookup (e.context.get .rax &&& 0xffffffff) = some fn ∧
        fn (pipeArgs e) = growingStacks body)
      (vfs : ∀ cpu, let ctx : Context := ⟨x.machine.external, a, [], some [], cpu⟩
        body.run ctx = (Syscalls.Pipe.vector file opened id (pipeArgs e).arg2 n writing).run ctx)
      (vec : PipeVector x.machine r.space e bs) (count : n.toNat = (pipeArgs e).arg3.toNat)
      (fast : n.toNat ≤ fastIovCount)
      (positive : ∀ rest, (bs.map (·.length)).sum ≠ 0 →
        (∀ cpu, (importUserIovecs (pipeArgs e).arg2 n.toNat).run ⟨x.machine.external, a, [], some [], cpu⟩ =
          .ok (.imported ⟨bs, (bs.map (·.length)).sum⟩, ⟨x.machine.external, rest, [], some [], cpu⟩)) →
        ChatPhysInv l y.machine ∧
        armedCount y.machine.external = armedCount x.machine.external ∧
        Img.image.blockAddr f cont = some (Machine.ThreadContext.capture y.machine).RIP) :
      ChatPhysInv l y.machine ∧
      armedCount y.machine.external = armedCount x.machine.external ∧
      Img.image.blockAddr f cont = some (Machine.ThreadContext.capture y.machine).RIP := by
    obtain ⟨raw, len, range, array, imported⟩ := vec
    have eq := count.trans len.symm
    have imp cpu := Pipe.import_mapped x.machine.external r.space (pipeArgs e).arg2 raw a (some []) cpu
      r.selected (eq ▸ fast) range array
    rw [← eq] at imp
    cases packet : Pipe.copyAnswers raw a with
    | error err =>
      have hrej := Pipe.refused_body hp h.kernel.quiet dispatch
        ((vfs profileCpu).trans ((Pipe.vector_import writing (t := ⟨x.machine.external, [], [], none, profileCpu⟩)).2.2
          (.input err) (by simpa [packet] using imp profileCpu)))
        (Pipe.copyAnswers_reject packet)
      rw [hrej] at hstep; cases hstep
    | ok pair =>
      obtain ⟨error, rest⟩ := pair
      cases error with
      | some errno =>
        have hret cpu := (vfs cpu).trans
          ((Pipe.vector_import (file := file) (opened := opened) (id := id) writing
            (t := ⟨x.machine.external, rest, [], some [], cpu⟩)).2.1 errno
            (by simpa only [packet, Pipe.finishCopy] using imp cpu))
        rcases Pipe.copyAnswers_errno packet with rfl | rfl <;>
          exact finishBody dispatch hret (PipeKernelPost.refl _) (by decide)
      | none =>
        by_cases zero : (bs.map (·.length)).sum = 0
        · exact finishBody dispatch (fun cpu =>
            (vfs cpu).trans ((Pipe.vector_import writing).1
              (by simpa only [packet, imported, zero, ite_true, Pipe.finishCopy] using imp cpu)))
            (PipeKernelPost.refl _) (by decide)
        · exact positive rest zero (fun cpu => by
            simpa only [packet, imported, zero, ite_false, Pipe.finishCopy] using imp cpu)
  have classify {writing bs} (hshape : PipeShape x.machine r.space e writing bs)
      (hwr : r.writing = writing) (hbs : r.buffers = bs) :
      ChatPhysInv l y.machine ∧
      armedCount y.machine.external = armedCount x.machine.external ∧
      Img.image.blockAddr f cont = some (Machine.ThreadContext.capture y.machine).RIP := by
    cases hshape with
    | read nr fd =>
      let arg := Read.Arguments.decode (pipeArgs e)
      let n := min arg.count.toNat maxRwCount
      let body := Read.execute arg
      obtain ⟨_, ft, d, df, opened⟩ := Pipe.resolve_fd pend.current h.pipe.stdin
      obtain ⟨q, queue⟩ := h.pipe.source
      have num := Pipe.number_of_nat (n := Read.number) nr
      have dispatch : ∃ fn, catalog.lookup (e.context.get .rax &&& 0xffffffff) = some fn ∧
          fn (pipeArgs e) = growingStacks body := ⟨_, by rw [num]; rfl, rfl⟩
      have dfd : arg.descriptor.toNat = d.descriptor := by rw [df]; simp [arg, Read.Arguments.decode, fd]
      have vfs (cpu) := Pipe.read_pipe (⟨x.machine.external, a, [], some [], cpu⟩ : Context) d arg
        dfd ft r.selected (id := l.ports.source) (by rw [opened]; rfl)
        (by rw [opened]; change (pipeFile 0 0).Readable; decide)
      by_cases valid : AddressSpace.isUserRange arg.buffer.toNat arg.count.toNat = true
      · by_cases active : (n == 0 || q.isEmpty) = true
        · exact finishBody dispatch (fun cpu => by
            rw [show body = Read.execute arg from rfl, vfs cpu, ite_eq_left valid,
              Pipe.source_read _ _ _ queue h.pipe.closed]
            change Pipe.sourceResult _ _ _ _ n = _; simp [Pipe.sourceResult, active]; rfl)
            (PipeKernelPost.refl _) (by decide)
        · have sum : (r.buffers.map (·.length)).sum = n := by simp [hbs, scalarBuffers, n, arg, Read.Arguments.decode]
          have hvia cpu : body.run ⟨x.machine.external, a, [], some [], cpu⟩ =
              Pipe.sourceResult ⟨x.machine.external, a, [], some [], cpu⟩ l.ports.source q
                r.buffers (r.buffers.map (·.length)).sum := by
            rw [show body = Read.execute arg from rfl, vfs cpu, ite_eq_left valid, sum, hbs]
            exact Pipe.source_read _ _ _ queue h.pipe.closed _ _
          have hact : ((r.buffers.map (·.length)).sum == 0 || q.isEmpty) = false := by
            rw [sum]; simpa using active
          have hcurTask : x.machine.external.currentTask? = some task := by
            simp [KernelData.currentTask?, pend.current, htask]
          have hsp : x.machine.external.space? task.space = some r.space := by
            simpa only [KernelData.currentSpace?, hcurTask, Option.bind_some] using r.selected
          have hacc := r.access
          simp only [hwr, Bool.false_eq_true, ite_false] at hacc
          have hsrcBytes : pipeBytes x.machine l.ports.source = q.buffers.flatMap (·.bytes) := by
            simp [pipeBytes, queue]
          have hlim : (q.peek (r.buffers.map (·.length)).sum).length ≤ (pipeBytes x.machine l.ports.source).length := by
            simp only [LinuxUser.Pipe.peek, hsrcBytes, List.length_take]; exact Nat.min_le_right ..
          have hslices := Pipe.writable_of_site h.safe htask hsp r.buffers _ _ hlim hacc
          rcases Pipe.scatter_answers_with_packet r.buffers (q.peek (r.buffers.map (·.length)).sum)
              a hcurTask hsp hslices with ⟨err, code, hfault⟩ | ⟨copied, bk, rest, hcap, _, hstored, _, hscat⟩
          · have hrej := Pipe.refused_body hp h.kernel.quiet dispatch (by
              rw [hvia profileCpu]; simp only [Pipe.sourceResult, hact, Bool.false_eq_true, ite_false, hfault]; rfl) code
            rw [hrej] at hstep; cases hstep
          · let used := q.consumedLength (r.buffers.map (·.length)).sum copied
            let v := if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used
            have hfits : copied ≤ (r.buffers.map (·.length)).sum := by
              simp only [LinuxUser.Pipe.peek, List.length_take] at hcap; omega
            have hbk : bk = Pipe.applyWrites r.space x.machine.external.backing (Pipe.sourceWrites r copied) := by
              rw [← hstored]; simp only [Pipe.sourceWrites, hsrcBytes, LinuxUser.Pipe.peek,
                List.take_take, Nat.min_eq_left hfits]
            have hsz : used ≤ maxRwCount := Nat.le_trans (Pipe.consumed_le q _ copied).1 (by rw [sum]; exact Nat.min_le_right ..)
            have hres : Errno.restartCode? v = none := by
              by_cases z : used = 0
              · rw [show v = Errno.EFAULT.result by simp [v, z]]; decide
              · simpa [v, z] using restartCode?_ofNat hsz
            exact finishBody dispatch (fun cpu => by
              rw [hvia cpu]; simp only [Pipe.sourceResult, hact, Bool.false_eq_true, ite_false, hscat]; rfl)
              (PipeKernelPost.of_afterRead r hwr h.kernel.filesApart q used copied hbk) hres
      · exact finishBody dispatch (fun cpu => by
          simpa only [body, valid, Bool.false_eq_true, ite_false] using vfs cpu)
          (PipeKernelPost.refl _) (by decide)
    | readv nr fd arity vec =>
      obtain ⟨q, queue⟩ := h.pipe.source
      let arg := Readv.Arguments.decode (pipeArgs e)
      let body := Readv.execute arg
      obtain ⟨_, ft, d, df, ofile⟩ := Pipe.resolve_fd pend.current h.pipe.stdin
      have num := Pipe.number_of_nat (n := Readv.number) nr
      have dispatch : ∃ fn, catalog.lookup (e.context.get .rax &&& 0xffffffff) = some fn ∧
          fn (pipeArgs e) = growingStacks body := ⟨_, by rw [num]; rfl, rfl⟩
      have hcnt : arg.count.toNat = 2 := by simp [arg, Readv.Arguments.decode, arity]
      have hsize : arg.count.toNat = (pipeArgs e).arg3.toNat := by rw [hcnt, arity]; rfl
      have vfs (cpu) := LinuxUserProofs.EngineProjection.PipeVector.readv_pipe
        (⟨x.machine.external, a, [], some [], cpu⟩ : Context) d arg
        (by rw [df]; simp [arg, Readv.Arguments.decode, fd]) ft r.selected
        (id := l.ports.source) (by rw [ofile]; rfl)
        (by rw [ofile]; change (pipeFile 0 0).Readable; decide)
      obtain ⟨raw, hlen, hrange, hdec, himp⟩ := hbs ▸ vec
      have hbound := (Pipe.import_bounds (raw := raw) (by rw [hlen, arity]; decide) himp).1
      apply handleVector (body := body) (file := d.entry.openFileId) (opened := d.openFile)
        (id := l.ports.source) (n := arg.count) (writing := false) (bs := r.buffers)
        dispatch vfs ⟨raw, hlen, hrange, hdec, himp⟩ hsize (by rw [hcnt]; decide)
      intro rest hnz himped
      by_cases heof : q.isEmpty = true
      · exact finishBody dispatch (fun cpu => by
          rw [vfs cpu, show arg.vector = (pipeArgs e).arg2 from rfl,
            Pipe.source_readv _ _ _ _ queue h.pipe.closed _ _ _ (himped cpu)]
          simp [Pipe.sourceResult, heof]; rfl) (PipeKernelPost.refl _) (by decide)
      · have hvia cpu : body.run ⟨x.machine.external, a, [], some [], cpu⟩ =
            Pipe.sourceResult ⟨x.machine.external, rest, [], some [], cpu⟩ l.ports.source q
              r.buffers (r.buffers.map (·.length)).sum :=
          (vfs cpu).trans (Pipe.source_readv _ _ _ _ queue h.pipe.closed _ _ _ (himped cpu))
        have hact : ((r.buffers.map (·.length)).sum == 0 || q.isEmpty) = false := by
          simp [hnz, heof]
        have hcurTask : x.machine.external.currentTask? = some task := by
          simp [KernelData.currentTask?, pend.current, htask]
        have hsp : x.machine.external.space? task.space = some r.space := by
          simpa only [KernelData.currentSpace?, hcurTask, Option.bind_some] using r.selected
        have hacc := r.access
        simp only [hwr, Bool.false_eq_true, ite_false] at hacc
        have hsrcBytes : pipeBytes x.machine l.ports.source = q.buffers.flatMap (·.bytes) := by
          simp [pipeBytes, queue]
        have hlim : (q.peek (r.buffers.map (·.length)).sum).length ≤ (pipeBytes x.machine l.ports.source).length := by
          simp only [LinuxUser.Pipe.peek, hsrcBytes, List.length_take]; exact Nat.min_le_right ..
        have hslices := Pipe.writable_of_site h.safe htask hsp r.buffers _ _ hlim hacc
        rcases Pipe.scatter_answers_with_packet r.buffers (q.peek (r.buffers.map (·.length)).sum)
            rest hcurTask hsp hslices with ⟨err, code, hfault⟩ | ⟨copied, bk, rest', hcap, _, hstored, _, hscat⟩
        · have hrej := Pipe.refused_body hp h.kernel.quiet dispatch (by
            rw [hvia profileCpu]; simp only [Pipe.sourceResult, hact, Bool.false_eq_true, ite_false, hfault]; rfl) code
          rw [hrej] at hstep; cases hstep
        · let used := q.consumedLength (r.buffers.map (·.length)).sum copied
          let v := if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used
          have hfits : copied ≤ (r.buffers.map (·.length)).sum := by
            simp only [LinuxUser.Pipe.peek, List.length_take] at hcap; omega
          have hbk : bk = Pipe.applyWrites r.space x.machine.external.backing (Pipe.sourceWrites r copied) := by
            rw [← hstored]; simp only [Pipe.sourceWrites, hsrcBytes, LinuxUser.Pipe.peek,
              List.take_take, Nat.min_eq_left hfits]
          have hsz : used ≤ maxRwCount := Nat.le_trans (Pipe.consumed_le q _ copied).1 hbound
          have hres : Errno.restartCode? v = none := by
            by_cases z : used = 0
            · rw [show v = Errno.EFAULT.result by simp [v, z]]; decide
            · simpa [v, z] using restartCode?_ofNat hsz
          exact finishBody dispatch (fun cpu => by
            rw [hvia cpu]; simp only [Pipe.sourceResult, hact, Bool.false_eq_true, ite_false, hscat]; rfl)
            (PipeKernelPost.of_afterRead r hwr h.kernel.filesApart q used copied hbk) hres
    | write nr fd =>
      let arg := Write.Arguments.decode (pipeArgs e)
      let body := Write.execute arg
      obtain ⟨_, ft, d, df, ofile⟩ := Pipe.resolve_fd pend.current (Pipe.sink_fd h.pipe fd)
      obtain ⟨q, queue, packed⟩ := h.pipe.sink
      have num := Pipe.number_of_nat (n := Write.number) nr
      have dispatch : ∃ fn, catalog.lookup (e.context.get .rax &&& 0xffffffff) = some fn ∧
          fn (pipeArgs e) = growingStacks body := ⟨_, by rw [num]; rfl, rfl⟩
      have vfs (cpu) := Pipe.write_pipe (⟨x.machine.external, a, [], some [], cpu⟩ : Context) d arg
        df.symm ft r.selected (id := l.ports.sink) (by rw [ofile]; rfl)
        (by rw [ofile]; change (pipeFile 0 1).Writable; decide)
      by_cases hz : (pipeArgs e).arg3 = 0
      · have hcnt : arg.count = 0 := hz
        by_cases hr' : AddressSpace.isUserRange arg.buffer.toNat arg.count.toNat = true
        · exact finishBody dispatch (fun cpu => by
            rw [show body = Write.execute arg from rfl, vfs cpu, ite_eq_left hr', hcnt]
            simp only [Syscalls.Pipe.write]; rfl)
            (PipeKernelPost.refl _) (by decide)
        · exact finishBody dispatch (fun cpu => by
            rw [show body = Write.execute arg from rfl, vfs cpu, ite_eq_right hr'])
            (PipeKernelPost.refl _) (by decide)
      · by_cases hrange : AddressSpace.isUserRange arg.buffer.toNat arg.count.toNat = true
        · let n := min arg.count.toNat maxRwCount
          have hsum : (r.buffers.map (·.length)).sum = n := by simp [hbs, scalarBuffers, n, arg, Write.Arguments.decode]
          have hsmall : (r.buffers.map (·.length)).sum ≤ LinuxUser.Pipe.pageSize := r.short hwr
          have hnz : arg.count.toNat ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq h0)
          have hpos : 0 < n := Nat.lt_min.mpr ⟨Nat.pos_of_ne_zero hnz, by decide⟩
          obtain ⟨hsize, segs, hgather⟩ := Pipe.site_gather r hwr (by simp [hbs, scalarBuffers]) (by rw [hsum]; omega)
          have hbound : Pipe.queued q + n ≤ Spec.Llama2c.outMax := by
            obtain ⟨ch⟩ := r.charge hwr
            rw [Pipe.queued_eq queue, ← hsum, ← ch.demand]; have := ch.bound; omega
          have hvia cpu : body.run ⟨x.machine.external, a, [], some [], cpu⟩ =
              Pipe.writePacket ⟨x.machine.external, a, [], some [], cpu⟩ l.ports.sink q
                r.bytes.length segs r.bytes := by
            rw [show body = Write.execute arg from rfl, vfs cpu, ite_eq_left hrange]
            rw [hsum] at hsmall hsize
            rw [hsize]
            apply (Pipe.packet_write (ctx := ⟨x.machine.external, a, [], some [], cpu⟩) (opened := d.openFile)
              queue h.pipe.reader packed (by rw [ofile]; simp [pipeFile, OpenFile.hasFlag]; decide) hpos hsmall hbound hsize).1 arg.buffer arg.count rfl
            intro tail fault; simpa [hbs, scalarBuffers, arg, Write.Arguments.decode, n] using hgather tail fault cpu
          rcases PipeWrite.packet queue segs a (some []) profileCpu with hbad | ⟨v', out', rest', heff', hrun'⟩
          · have hrej := Pipe.refused_body hp h.kernel.quiet dispatch
              ((hvia profileCpu).trans hbad) (.inr rfl)
            rw [hrej] at hstep; cases hstep
          · have hrunAll : ∀ cpu, body.run ⟨x.machine.external, a, [], some [], cpu⟩ =
                .ok (.returns v', ⟨out', rest', [], some [], cpu⟩) := by
              intro cpu
              rw [hvia cpu]
              unfold Pipe.writePacket at hrun' ⊢
              cases hc : Pipe.writeChoice a with
              | invalid => rw [hc] at hrun'; cases hrun'
              | memory r' =>
                rw [hc] at hrun'; dsimp only at hrun' ⊢; split at hrun'
                · rename_i hf; simp only [hf]; cases hrun'; rfl
                · cases hrun'
              | gather f' r' =>
                rw [hc] at hrun'; cases f' with
                | none => dsimp only at hrun' ⊢; cases hrun'; rfl
                | some i =>
                  dsimp only at hrun' ⊢; split at hrun'
                  · rename_i hf; simp only [hf, ↓reduceIte]; cases hrun'; rfl
                  · cases hrun'
            have hpost' : PipeKernelPost x.machine.external out' := by
              cases heff' with
              | importFault | empty => exact PipeKernelPost.refl _
              | full | noMemory | copyFault => exact PipeKernelPost.of_afterWrite ..
            exact finishBody dispatch hrunAll hpost'
              (heff'.restart (Nat.le_trans (Nat.le_trans (Nat.le_of_eq hsize) hsmall) (by decide)))
        · exact finishBody dispatch (fun cpu => by
            simpa only [body, hrange, Bool.false_eq_true, ite_false] using vfs cpu)
            (PipeKernelPost.refl _) (by decide)
    | writev nr fd arity vec =>
      let arg := Writev.Arguments.decode (pipeArgs e)
      let body := Writev.execute arg
      obtain ⟨_, ft, d, df, ofile⟩ := Pipe.resolve_fd pend.current (Pipe.sink_fd h.pipe fd)
      obtain ⟨q, queue, packed⟩ := h.pipe.sink
      have num := Pipe.number_of_nat (n := Writev.number) nr
      have dispatch : ∃ fn, catalog.lookup (e.context.get .rax &&& 0xffffffff) = some fn ∧
          fn (pipeArgs e) = growingStacks body := ⟨_, by rw [num]; rfl, rfl⟩
      have vfs (cpu) := LinuxUserProofs.EngineProjection.PipeVector.writev_pipe
        (⟨x.machine.external, a, [], some [], cpu⟩ : Context) d arg df.symm ft r.selected
        (id := l.ports.sink) (by rw [ofile]; rfl)
        (by rw [ofile]; change (pipeFile 0 1).Writable; decide)
      have hcnt : arg.count.toNat = (pipeArgs e).arg3.toNat := by
        change ((pipeArgs e).arg3.setWidth 32).toNat = _
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
      by_cases hz : (pipeArgs e).arg3 = 0
      · exact finishBody dispatch (fun cpu => by
          have h0 : arg.count = 0 := by
            apply BitVec.eq_of_toNat_eq; rw [hcnt, hz]; rfl
          rw [show body = Writev.execute arg from rfl, vfs cpu]
          simp [Syscalls.Pipe.vector, h0]; rfl) (PipeKernelPost.refl _) (by decide)
      · obtain ⟨raw, hlen, hrange, hdec, himp⟩ := hbs ▸ vec
        have hbounds := Pipe.import_bounds (show raw.length ≤ 2 by omega) himp
        have hblen : r.buffers.length ≤ 2 := Nat.le_trans (Nat.le_of_eq hbounds.2) (by omega)
        apply handleVector (body := body) (file := d.entry.openFileId) (opened := d.openFile)
          (id := l.ports.sink) (n := arg.count) (writing := true) (bs := r.buffers)
          dispatch vfs ⟨raw, hlen, hrange, hdec, himp⟩ hcnt
          (by rw [hcnt]; exact Nat.le_trans arity (by decide))
        intro rest hnz himped
        have hsmall : (r.buffers.map (·.length)).sum ≤ LinuxUser.Pipe.pageSize := r.short hwr
        obtain ⟨hsize, segs, hgather⟩ := Pipe.site_gather r hwr hblen hnz
        have hpos : 0 < (r.buffers.map (·.length)).sum := Nat.pos_of_ne_zero hnz
        have hbound : Pipe.queued q + (r.buffers.map (·.length)).sum ≤ Spec.Llama2c.outMax := by
          obtain ⟨ch⟩ := r.charge hwr
          rw [Pipe.queued_eq queue, ← ch.demand]; have := ch.bound; omega
        have hvia cpu : body.run ⟨x.machine.external, a, [], some [], cpu⟩ =
            Pipe.writePacket ⟨x.machine.external, rest, [], some [], cpu⟩ l.ports.sink q
              r.bytes.length segs r.bytes := by
          rw [show body = Writev.execute arg from rfl, vfs cpu, hsize]
          exact (Pipe.packet_write (ctx := ⟨x.machine.external, rest, [], some [], cpu⟩) (opened := d.openFile)
            queue h.pipe.reader packed (by rw [ofile]; simp [pipeFile, OpenFile.hasFlag]; decide) hpos hsmall hbound hsize).2
            _ _ _ _ (himped cpu) rfl (fun t fault => hgather t fault cpu)
        rcases PipeWrite.packet queue segs rest (some []) profileCpu with hbad | ⟨v', out', rest', heff', hrun'⟩
        · have hrej := Pipe.refused_body hp h.kernel.quiet dispatch
            ((hvia profileCpu).trans hbad) (.inr rfl)
          rw [hrej] at hstep; cases hstep
        · have hrunAll : ∀ cpu, body.run ⟨x.machine.external, a, [], some [], cpu⟩ =
              .ok (.returns v', ⟨out', rest', [], some [], cpu⟩) := by
            intro cpu
            rw [hvia cpu]
            unfold Pipe.writePacket at hrun' ⊢
            cases hc : Pipe.writeChoice rest with
            | invalid => rw [hc] at hrun'; cases hrun'
            | memory r' =>
              rw [hc] at hrun'; dsimp only at hrun' ⊢; split at hrun'
              · rename_i hf; simp only [hf]; cases hrun'; rfl
              · cases hrun'
            | gather f' r' =>
              rw [hc] at hrun'; cases f' with
              | none => dsimp only at hrun' ⊢; cases hrun'; rfl
              | some i =>
                dsimp only at hrun' ⊢; split at hrun'
                · rename_i hf; simp only [hf, ↓reduceIte]; cases hrun'; rfl
                · cases hrun'
          have hpost' : PipeKernelPost x.machine.external out' := by
            cases heff' with
            | importFault | empty => exact PipeKernelPost.refl _
            | full | noMemory | copyFault => exact PipeKernelPost.of_afterWrite ..
          exact finishBody dispatch hrunAll hpost'
            (heff'.restart (Nat.le_trans (Nat.le_trans (Nat.le_of_eq hsize) hsmall) (by decide)))
  exact classify r.shape rfl rfl

/-! ## 5. Non-pipe chat syscalls (`ioctl`, `lseek`, `brk`, `mprotect`, `mmap`, `munmap`) -/

/-- Classification of the six non-pipe syscalls issued inside `chat`:
    stdout `ioctl(1, TIOCGWINSZ)`, Llama2c.stdin `lseek(0, _, SEEK_CUR)`, and
    mallocng's four memory syscalls (`brk`, `mprotect`, anonymous `mmap`, `munmap`). -/
inductive ChatNonPipeSyscall (l : Launch) (s : KernelState) (e : SyscallEntry) : Prop where
  | ioctl (num : e.context.get .rax &&& 0xffffffff = 16)
      (fd : (Engine.syscallArguments e.context).arg1 = 1)
      (cmd : (Engine.syscallArguments e.context).arg2 = TIOCGWINSZ)
  | lseek (num : e.context.get .rax &&& 0xffffffff = 8)
      (fd : (Engine.syscallArguments e.context).arg1 = 0)
      (mode : (Engine.syscallArguments e.context).arg3 = SEEK_CUR)
  | brk (num : e.context.get .rax &&& 0xffffffff = 12)
      (low : ∀ answers val dest,
        Syscalls.execute s.external 12 (Engine.syscallArguments e.context) answers profileCpu =
          .ok ⟨.returns val, dest, []⟩ → LaunchState.LowPages (Memory.space dest))
  | mprotect (num : e.context.get .rax &&& 0xffffffff = 10)
      (page : Mallocng.HeapProtectPage s.external (Engine.syscallArguments e.context))
  | mmap (num : e.context.get .rax &&& 0xffffffff = 9)
      (args : Mallocng.HeapMmapArgs (Engine.syscallArguments e.context))
      (low : ∀ answers val dest,
        Syscalls.execute s.external 9 (Engine.syscallArguments e.context) answers profileCpu =
          .ok ⟨.returns val, dest, []⟩ → LaunchState.LowPages (Memory.space dest))
  | munmap (num : e.context.get .rax &&& 0xffffffff = 11)
      (outside : Basic.Space.Outside
        ((Engine.syscallArguments e.context).arg1.toNat / BackingStore.pageSize)
        (Range.pageCount (Engine.syscallArguments e.context).arg2) 0x400000)

private theorem mprotect_lowPages {k dest : KernelData} {task sp raw answers cpu val}
    (cur : k.currentTask? = some task) (sel : k.currentSpace? = some sp) (clean : NoKvm k)
    (ok : Basic.Space.RegionsOk sp) (page : Mallocng.HeapProtectPage k raw)
    (hlow : LaunchState.LowPages (Memory.space k))
    (ran : Syscalls.execute k Mprotect.number raw answers cpu = .ok ⟨.returns val, dest, []⟩) :
    LaunchState.LowPages (Memory.space dest) := by
  let a := Mprotect.Arguments.decode raw
  have nx : a.permissions.execute = false := by
    change (raw.arg3 &&& PROT_EXEC != 0) = false; rw [page.protection]; decide
  have found : k.space? task.space = some sp := by
    simpa only [KernelData.currentSpace?, cur, Option.bind_some] using sel
  have hmem0 : Memory.space k = sp := by simp [Memory.space, sel]
  by_cases supported : Mprotect.supported sp a = true
  · rcases Basic.Space.mprotect_every k task sp raw answers cpu cur sel clean nx supported with
      ⟨_, bad⟩ | ⟨choice, eff, eqn, done_⟩
    · rw [ran] at bad; contradiction
    subst eff; rw [ran] at done_; cases done_
    cases valid : Mprotect.validate a with
    | some errno =>
      dsimp only [a] at valid
      simpa only [Mprotect.effect, valid, Effect.returning] using hlow
    | none =>
      have one : Range.pageCount a.length = 1 := by rw [show a.length = 4096 from page.length]; rfl
      have pos : (a.length == 0) = false := by rw [show a.length = 4096 from page.length]; rfl
      obtain ⟨next, _, dst, _, _, _, _, rel, _, _⟩ :=
        Basic.Space.mprotect_space cur found ok (eff := Mprotect.effect k task.space sp a choice)
          (choice := choice) rfl valid pos one
      have hmapEq (pg : Nat) :
          (Memory.space (Mprotect.effect k task.space sp a choice).kernel).mapping? pg = sp.mapping? pg ∨
          (Memory.space (Mprotect.effect k task.space sp a choice).kernel).mapping? pg =
            (sp.mapping? pg).map fun mp => { mp with permissions := a.permissions } := by
        have hrel := rel (pg * BackingStore.pageSize)
        rw [dst]
        have hdiv : pg * BackingStore.pageSize / BackingStore.pageSize = pg :=
          Nat.mul_div_cancel _ (by decide)
        simpa only [AddressSpace.mappingAt?, hdiv] using hrel
      refine ⟨?_, ?_⟩
      · rcases hmapEq 0x400 with hsame | hmod
        · rw [hsame]; exact hmem0 ▸ hlow.header
        · rw [hmod]
          intro hnone
          exact (hmem0 ▸ hlow.header) (Option.map_eq_none_iff.mp hnone)
      · intro pg hpg mp hmp
        rcases hmapEq pg with hsame | hmod
        · rw [hsame] at hmp; exact (hmem0 ▸ hlow.nonStack) pg hpg mp hmp
        · rw [hmod] at hmp
          obtain ⟨old, hold, rfl⟩ := Option.map_eq_some_iff.mp hmp
          exact (hmem0 ▸ hlow.nonStack) pg hpg old hold
  · have apic := Basic.Space.apicOverlaps_noKvm clean task.space a.address.toNat (Range.byteLength a.length)
    have bad : (Outcome.returns <$> Mprotect.execute a).run ⟨k, answers, [], none, cpu⟩ = .error .unsupported := by
      simp [Mprotect.execute, KernelData.driverProtects, apic, nx, supported, getCurrentTask,
        getAddressSpace, cur, sel, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
        StateT.get, pure, StateT.pure, Except.bind, Except.pure, Functor.map, StateT.map]
      rfl
    change runOutcome k answers (withDriverReleaseOnReturn (Outcome.returns <$> Mprotect.execute a)) cpu = _ at ran
    rw [runOutcome_release_error _ _ _ _ bad] at ran; contradiction

private theorem munmap_lowPages {k dest : KernelData} {task sp raw answers cpu val}
    (cur : k.currentTask? = some task) (sel : k.currentSpace? = some sp) (clean : NoKvm k)
    (ok : Basic.Space.RegionsOk sp) (hlow : LaunchState.LowPages (Memory.space k))
    (hout : Basic.Space.Outside (raw.arg1.toNat / BackingStore.pageSize) (Range.pageCount raw.arg2) 0x400000)
    (ran : Syscalls.execute k Munmap.number raw answers cpu = .ok ⟨.returns val, dest, []⟩) :
    LaunchState.LowPages (Memory.space dest) := by
  have found : k.space? task.space = some sp := by
    simpa only [KernelData.currentSpace?, cur, Option.bind_some] using sel
  rcases Musl.Mman.Unmap.execute_every k task sp raw cpu cur sel clean answers with ⟨_, bad⟩ | ⟨ch, done_⟩
  · rw [ran] at bad; contradiction
  rw [ran] at done_; cases done_
  let a := Munmap.Arguments.decode raw
  let eff := Musl.Mman.Unmap.eff k task a ch
  have fr := Basic.Space.munmap cur found ok a ch
  have keep {x mp} (at_ : (Memory.space eff.kernel).mappingAt? x = some mp) :
      (Memory.space k).mappingAt? x = some mp := by
    by_cases failed : eff.value ≠ 0
    · exact (Musl.Mman.Unmap.effect_failed_mapping cur found ok a ch failed x).symm.trans at_
    by_cases out : Basic.Space.Outside (a.address.toNat / BackingStore.pageSize) (Range.pageCount a.length) x
    · exact (fr.mappings x out).symm.trans at_
    have gone := Musl.Mman.Unmap.effect_released_mapping cur found ok a ch (Classical.not_not.mp failed) x out
    rw [show (Memory.space eff.kernel).mappingAt? x = none from gone] at at_; contradiction
  refine ⟨?_, ?_⟩
  · have h400 : (Memory.space eff.kernel).mapping? 0x400 = (Memory.space k).mapping? 0x400 := by
      simpa only [AddressSpace.mappingAt?, show 0x400000 / BackingStore.pageSize = 0x400 by decide] using
        fr.mappings 0x400000 hout
    rw [h400]; exact hlow.header
  · intro pg hpg mp hmp
    have hmpAt : (Memory.space eff.kernel).mappingAt? (pg * BackingStore.pageSize) = some mp := by
      simpa only [AddressSpace.mappingAt?, Nat.mul_div_cancel _ (by decide : 0 < BackingStore.pageSize)] using hmp
    have hold := keep hmpAt
    have hold' : (Memory.space k).mapping? pg = some mp := by
      simpa only [AddressSpace.mappingAt?, Nat.mul_div_cancel _ (by decide : 0 < BackingStore.pageSize)] using hold
    exact hlow.nonStack pg hpg mp hold'

private theorem execute_of_reply_step {s z : KernelState} {tid : Tid} {task : Task}
    {e : SyscallEntry} {a : List Answer}
    (hcur : s.external.current = some tid) (htask : s.external.task? tid = some task)
    (hph : task.phase = .syscall e) (hfilt : task.seccompFilters = [])
    (hstep : Engine.step Spec.P s (.reply a) = .next z []) :
    ∃ res, Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff)
        (Engine.syscallArguments e.context) a profileCpu = .ok res ∧
      Engine.completeSyscall Spec.P s tid res = .next z [] := by
  obtain ⟨call, hcall, hctask, hcentry⟩ := pendingSyscall?_of hcur htask hph
  simp only [Engine.step, hcur, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hcall, Engine.replySyscall, Engine.seccompVerdict, hctask, hfilt, hcentry, syscallNumber_eq] at hstep
  cases hex : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) a profileCpu with
  | error stop =>
    rw [hex] at hstep
    cases stop <;> simp [Step.Result.ofStop] at hstep
  | ok res =>
    rw [hex] at hstep
    exact ⟨res, rfl, hstep⟩

private def BrkKeeps {α} (body : SysM α) : Prop :=
  ∀ c v u, body.run c = .ok (v, u) → MemoryOnly c.kernel u.kernel ∧ u.events = c.events

private theorem brkKeeps_bind {α β} {op : SysM α} {f : α → SysM β}
    (one : BrkKeeps op) (rest : ∀ x, BrkKeeps (f x)) : BrkKeeps (op >>= f) := by
  intro ctx value out ran
  rw [StateT.run_bind] at ran
  cases got : op.run ctx with
  | error stop => rw [got] at ran; contradiction
  | ok pair =>
    obtain ⟨v, mid⟩ := pair
    rw [got] at ran
    have before := one _ _ _ got
    have after := rest v _ _ _ ran
    exact ⟨before.1.trans after.1, after.2.trans before.2⟩

private theorem brkKeeps_pure {α} (v : α) : BrkKeeps (pure v) := by
  intro _ _ _ ran; cases ran; exact ⟨rfl, rfl⟩
private theorem brkKeeps_throw {α} (e : Stop) : BrkKeeps (throw e : SysM α) := by
  intro _ _ _ ran; cases ran
private theorem brkKeeps_get : BrkKeeps (get : SysM Context) := by
  intro _ _ _ ran; cases ran; exact ⟨rfl, rfl⟩
private theorem brkKeeps_answer : BrkKeeps readAnswer := by
  intro ctx _ _ ran
  cases ctx with
  | mk kernel answers events growths cpu => cases answers <;> cases ran; exact ⟨rfl, rfl⟩
private theorem brkKeeps_modify (f : KernelData → KernelData) (only : ∀ k, MemoryOnly k (f k)) :
    BrkKeeps (modifyKernel f) := by
  intro ctx _ _ ran; cases ran; exact ⟨only _, rfl⟩
private theorem brkKeeps_ite {α} (p : Prop) [Decidable p] {left right : SysM α}
    (hl : BrkKeeps left) (hr : BrkKeeps right) : BrkKeeps (if p then left else right) := by
  split <;> assumption

private theorem brk_body_keeps (a : Brk.Arguments) : BrkKeeps (Brk.execute a) := by
  unfold Brk.execute getCurrentTask getProcess getAddressSpace
  unfold_brk_data_checks
  repeat' first
    | apply brkKeeps_ite
    | exact brkKeeps_get
    | exact brkKeeps_answer
    | apply brkKeeps_pure
    | apply brkKeeps_throw
    | exact brkKeeps_modify _ (fun _ => rfl)
    | (apply brkKeeps_bind; rotate_left; intro; rotate_left)
    | dsimp (config := { failIfUnchanged := true }) only
    | split

private theorem brk_execute_shape {k : KernelData} {task : Task} {raw answers cpu res}
    (hcur : k.currentTask? = some task)
    (hkvm : NoKvm k)
    (hex : Syscalls.execute k Brk.number raw answers cpu = .ok res) :
    ∃ val dest, res = ⟨.returns val, dest, []⟩ := by
  let body := Brk.execute ⟨raw.arg1⟩
  let ctx : Context := ⟨k, answers, [], none, cpu⟩
  change runOutcome k answers (withDriverReleaseOnReturn (Outcome.returns <$> body)) cpu = .ok res at hex
  cases hrun : body.run ctx with
  | error e =>
    have bad : (Outcome.returns <$> body).run ctx = .error e := by rw [StateT.run_map, hrun]; rfl
    rw [runOutcome_release_error _ _ _ _ bad] at hex; cases hex
  | ok pair =>
    obtain ⟨rawVal, ⟨next, left, evs, gr, cpu'⟩⟩ := pair
    obtain ⟨hmem, hev⟩ := brk_body_keeps _ _ _ _ hrun
    change evs = [] at hev
    subst hev
    have hmap : (Outcome.returns <$> body).run ctx =
        .ok (.returns rawVal, ⟨next, left, [], gr, cpu'⟩) := by
      rw [StateT.run_map, hrun]; rfl
    have hpresent : next.currentTask?.isSome = true := by
      unfold KernelData.currentTask? KernelData.task? at hcur ⊢
      rw [hmem.fields.1, hmem.fields.2.1, hcur]; rfl
    rcases runOutcome_release_every (fun _ _ => True) trivial hmap
        (hmem.noKvm hkvm).allKvmReferenced hpresent with ⟨_, bad⟩ | ⟨val, dest, _, hok⟩
    · rw [hex] at bad; cases bad
    · rw [hex] at hok; cases hok; exact ⟨val, dest, rfl⟩

/-- Preserve `ChatPhysInv`, `armedCount`, and continuation RIP across every
    accepted non-pipe chat syscall reply. -/
theorem nonPipeReply_step {l : Launch} {x y : State Img.image} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs} {e : SyscallEntry} {a : List Answer} {u' : Thread KernelData}
    (h : ChatPhysInv l x.machine)
    (ag : Agrees Img.instrs.lifting x)
    (pend : PendingCall x l.tid f site cont stack regs)
    (hcall : ChatNonPipeSyscall l x.machine e)
    (htaskE : ∃ task, x.machine.external.task? l.tid = some task ∧ task.phase = .syscall e)
    (hgo : (linuxUserVM Img.image Img.instrs.knows).step x (.reply a) = .next y [])
    (hrun : Running y l.tid u') :
    ChatPhysInv l y.machine ∧
    armedCount y.machine.external = armedCount x.machine.external ∧
    Img.image.blockAddr f cont = some (Machine.ThreadContext.capture y.machine).RIP := by
  obtain ⟨task, e', htask, hph', _, _, hback⟩ := pend.entry
  obtain ⟨task0, htask0, hph0⟩ := htaskE
  obtain rfl := Option.some.inj (htask.symm.trans htask0)
  have heEq : e' = e := by rw [hph'] at hph0; cases hph0; rfl
  subst e'
  have hstep : Engine.step Spec.P x.machine (.reply a) = .next y.machine [] := (step_next hgo).1
  have hcurTask : x.machine.external.currentTask? = some task := by
    simp [KernelData.currentTask?, pend.current, htask]
  obtain ⟨sp, hsp, hok1, hok2⟩ := h.kernel.space
  have hpf := h.toPhysicalFacts pend.current
  obtain ⟨uTask, huTask, huUser⟩ := hrun.user
  have huserY : Main.BuildTokenizerSampler.UserOrSyscall y.machine l.tid := ⟨uTask, huTask, .inl huUser⟩
  have hagY : Agrees Img.instrs.lifting y := ag.of_step Img.instrs.runRule hgo
  have hspY : ∃ sp', y.machine.external.currentSpace? = some sp' := by
    obtain ⟨⟨sid, code, spaces⟩, _, _⟩ := hagY.machine ⟨l.tid, _, hrun.position⟩
    obtain ⟨_, ft, same⟩ := spaces l.tid _ hrun.position
    rw [huTask] at ft; cases ft
    obtain ⟨sp', mapped, _⟩ := id code
    exact ⟨sp', by
      simp only [KernelData.currentSpace?, KernelData.currentTask?, hrun.current,
        Option.bind_some, huTask, same, mapped]⟩
  have hq := h.kernel.quiet l.tid task htask
  have finishMem {num : BitVec 64} {val : BitVec 64} {dest : KernelData}
      (hnum : e.context.get .rax &&& 0xffffffff = num)
      (hexec : Syscalls.execute x.machine.external num (Engine.syscallArguments e.context) a profileCpu =
        .ok ⟨.returns val, dest, []⟩)
      (hmem : MemoryOnly x.machine.external dest)
      (hupd : Calls.AllocatorReplies.Update l.ports.model x.machine.external dest)
      (hapart : Basic.Space.FilesApart dest)
      (hlow : LaunchState.LowPages (Memory.space dest)) :
      ChatPhysInv l y.machine ∧
      armedCount y.machine.external = armedCount x.machine.external ∧
      Img.image.blockAddr f cont = some (Machine.ThreadContext.capture y.machine).RIP := by
    have hexec' : Syscalls.execute x.machine.external (e.context.get .rax &&& 0xffffffff)
        (Engine.syscallArguments e.context) a profileCpu = .ok ⟨.returns val, dest, []⟩ := by
      rw [hnum]; exact hexec
    have hnoRestart := engine_reply_restart pend.current htask hph' hq.filters hexec' rfl hstep
    have hrawFound : dest.task? l.tid = some task := by
      simpa only [KernelData.task?, hmem.fields.2.1] using htask
    have hactual := engine_reply_returns x.machine l.tid task task e e a _ val pend.current htask hph'
      hq.filters hexec' rfl hnoRestart (hmem.fields.1.trans pend.current) hrawFound hph'
      hq.signals hq.notify (h.kernel.quiet.noRseq.of_tasks hmem.fields.2.1).areasKept
    rw [hstep] at hactual
    have hmach : y.machine = returned x.machine e val (dest.setTask l.tid { task with phase := .user }) :=
      (Step.Result.next.inj hactual).1
    have hrip : Img.image.blockAddr f cont = some (Machine.ThreadContext.capture y.machine).RIP := by
      rw [hmach]; exact (hback val).1
    have hphCh : PhaseChanged dest y.machine.external l.tid :=
      ⟨task, .user, hrawFound, by simp [Task.heldWait, hph'], rfl, by rw [hmach]; rfl⟩
    have ⟨hupd', hapart'⟩ := hupd.afterPhase (hmem.fields.1.trans pend.current) hphCh
    have hmp : Calls.AllocatorReplies.MemoryPhase l.tid x.machine.external y.machine.external :=
      Calls.AllocatorReplies.MemoryPhase.ofReply hmem hphCh
    have hlowY : LaunchState.LowPages (Memory.space y.machine.external) := by
      have hm := (hphCh.memory (hmem.fields.1.trans pend.current)).1
      have hspEq : Memory.space y.machine.external = Memory.space dest :=
        congrArg (fun o : Option AddressSpace => o.getD {}) hm
      exact hspEq.symm ▸ hlow
    have ⟨hinvY, hcY⟩ := h.of_memoryReply pend.current hrun.current huserY hspY hmp hupd'
      (hapart' hapart) hlowY
    exact ⟨hinvY, hcY, hrip⟩
  obtain ⟨res, hex, hcomp⟩ := execute_of_reply_step pend.current htask hph' hq.filters hstep
  cases hcall with
  | ioctl hnum hfd hcmd =>
    have hdisp := Main.Exit.stdoutProbeDispatch pend.current h.pipe.stdout h.kernel.noKvm
      (Engine.syscallArguments e.context) hfd hcmd a profileCpu
    rw [hnum] at hex
    by_cases ha : a = []
    · simp only [ha, ite_true] at hdisp
      exact finishMem hnum (by simpa only [ha] using hdisp) rfl
        (Calls.AllocatorReplies.Update.refl hpf.space) h.kernel.filesApart h.kernel.low
    · simp only [ha, ite_false] at hdisp
      rw [hdisp] at hex; cases hex
  | lseek hnum hfd hmode =>
    have hdisp := Main.Cleanup.stdinSeekDispatch h.pipe pend.current h.kernel.noKvm
      (Engine.syscallArguments e.context) hfd hmode a profileCpu
    rw [hnum] at hex
    by_cases ha : a = []
    · simp only [ha, ite_true] at hdisp
      exact finishMem hnum (by simpa only [ha] using hdisp) rfl
        (Calls.AllocatorReplies.Update.refl hpf.space) h.kernel.filesApart h.kernel.low
    · simp only [ha, ite_false] at hdisp
      rw [hdisp] at hex; cases hex
  | brk hnum hlow =>
    rw [hnum] at hex
    obtain ⟨val, dest, rfl⟩ := brk_execute_shape hcurTask h.kernel.noKvm hex
    have hmem := brkFrame hcurTask h.kernel.noKvm hex
    have ⟨hupd, hapart⟩ := Calls.AllocatorReplies.brk hcurTask hsp h.kernel.noKvm hpf.space hex
    exact finishMem hnum hex hmem hupd (hapart h.kernel.filesApart) (hlow a val dest hex)
  | mprotect hnum hpage =>
    rw [hnum] at hex
    change execute x.machine.external Mprotect.number (Engine.syscallArguments e.context) a profileCpu = .ok res at hex
    let arg := Mprotect.Arguments.decode (Engine.syscallArguments e.context)
    have hnx : arg.permissions.execute = false := by
      change ((Engine.syscallArguments e.context).arg3 &&& PROT_EXEC != 0) = false
      rw [hpage.protection]; decide
    by_cases hsup : Mprotect.supported sp arg = true
    · rcases Basic.Space.mprotect_every x.machine.external task sp (Engine.syscallArguments e.context)
          a profileCpu hcurTask hsp h.kernel.noKvm hnx hsup with ⟨_, hbad⟩ | ⟨_, _, _, hok⟩
      · rw [hbad] at hex; cases hex
      · rw [hok] at hex; cases hex
        have hmem := protectFrame hcurTask hsp h.kernel.noKvm hpage.protection hok
        have ⟨hupd, hapart⟩ := Calls.AllocatorReplies.mprotect hcurTask hsp h.kernel.noKvm hpage hpf.space hok
        have hlow := mprotect_lowPages hcurTask hsp h.kernel.noKvm ⟨hok1, hok2⟩ hpage h.kernel.low hok
        exact finishMem hnum hok hmem hupd (hapart h.kernel.filesApart) hlow
    · have hapic := Basic.Space.apicOverlaps_noKvm h.kernel.noKvm task.space arg.address.toNat (Range.byteLength arg.length)
      have hbad : (Outcome.returns <$> Mprotect.execute arg).run
          ⟨x.machine.external, a, [], none, profileCpu⟩ = .error .unsupported := by
        simp [Mprotect.execute, KernelData.driverProtects, hapic, hnx, hsup, getCurrentTask,
          getAddressSpace, hcurTask, hsp, StateT.run, bind, StateT.bind, get, getThe,
          MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind, Except.pure,
          Functor.map, StateT.map]
        rfl
      change runOutcome x.machine.external a
        (withDriverReleaseOnReturn (Outcome.returns <$> Mprotect.execute arg)) profileCpu = _ at hex
      rw [runOutcome_release_error _ _ _ _ hbad] at hex; cases hex
  | mmap hnum hargs hlow =>
    rw [hnum] at hex
    change execute x.machine.external Mmap.number (Engine.syscallArguments e.context) a profileCpu = .ok res at hex
    rcases Basic.Space.mmapAnon_every x.machine.external task sp (Engine.syscallArguments e.context)
        a profileCpu hcurTask hsp h.kernel.noKvm hargs.2.1 with ⟨_, hbad⟩ | ⟨_, hok⟩
    · rw [hbad] at hex; cases hex
    · rw [hok] at hex; cases hex
      have hmem := anonFrame hcurTask hsp h.kernel.noKvm hargs.2.1 hok
      have ⟨hupd, hapart⟩ := Calls.AllocatorReplies.mmap hcurTask hsp h.kernel.noKvm hargs hpf.space hok
      exact finishMem hnum hok hmem hupd (hapart h.kernel.filesApart) (hlow a _ _ hok)
  | munmap hnum hout =>
    rw [hnum] at hex
    change execute x.machine.external Munmap.number (Engine.syscallArguments e.context) a profileCpu = .ok res at hex
    rcases Musl.Mman.Unmap.execute_every x.machine.external task sp (Engine.syscallArguments e.context)
        profileCpu hcurTask hsp h.kernel.noKvm a with ⟨_, hbad⟩ | ⟨_, hok⟩
    · rw [hbad] at hex; cases hex
    · rw [hok] at hex; cases hex
      have hmem := unmapFrame hcurTask hsp h.kernel.noKvm hok
      have ⟨hupd, hapart⟩ := Calls.AllocatorReplies.munmapUpdate hcurTask hsp h.kernel.noKvm hpf.space hok
      have hlow := munmap_lowPages hcurTask hsp h.kernel.noKvm ⟨hok1, hok2⟩ h.kernel.low hout hok
      exact finishMem hnum hok hmem hupd (hapart h.kernel.filesApart) hlow


end ProvableZdr.Llama2c.ChatLoop
