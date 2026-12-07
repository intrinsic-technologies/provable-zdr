import ProvableZdr.Gate.Proof.Machine.Extra.CopyGrowth
import ProvableZdr.Gate.Proof.Machine.Extra.RunCopies
import ProvableZdr.Gate.Proof.Machine.Quiet.StepSafe

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls SavedDebug

/-- A pending pause on either task consumes an empty packet and saves the
issuing context in a pause wait. Surplus answers are rejected. -/
theorem pause_handler {k : KernelData} {tid} (call : KernelData.PendingSyscall k tid)
    (raw : RawArguments) (answers : List Answer) (cpu : CpuInfo) :
    Syscalls.execute k 34 raw answers cpu = if answers.isEmpty then
      .ok ⟨.blocked,k.setTask tid {call.task with phase := .blocked call.entry .pause},[]⟩ else .error (.input .extra) := by
  obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
  have which : catalog.lookup 34 = some (fun _ => Pause.execute) := rfl
  unfold Syscalls.execute
  rw [which]
  simp [runOutcome,withDriverReleaseOnReturn,Pause.execute,block,getSyscallEntry,
    modifyCurrentTask,getCurrentTask,getCurrent,KernelData.currentTask?,call.selected,row,phase,setKernel,modifyKernel,
    StateT.run,get,getThe,MonadStateOf.get,StateT.get,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,
    bind,StateT.bind,Except.bind,pure,StateT.pure,Except.pure,throw,throwThe,MonadExceptOf.throw]

/-- Installing a wait that holds no file changes only the caller's phase.
The handler supplies the wait operands from the pending entry. -/
theorem formed_after_growth {h s u d es tid wait grown} (stop : KernelStop h s) (call : KernelData.PendingSyscall s.external tid)
    (updated : Task) (raw : updated.phase = .blocked call.entry wait)
    (plain : wait = .pause ∨ (∃ target addr usage, wait = .child target addr usage) ∨ ∃ sl, wait = .sleep sl)
    (args : waitArgs u tid updated call.entry wait)
    (childArgs : tid ≠ pid1 → childWait call.entry wait)
    (parentArgs : tid = pid1 → ParentWaitArgs call.entry wait)
    (robust : updated.robustHead = call.task.robustHead) (owner : updated.process = call.task.process)
    (pending : updated.pendingSignals = call.task.pendingSignals)
    (growth : KernelFrame.Grows s.external grown)
    (kernel : u.external = {grown with tasks := u.external.tasks,current := none,time := u.external.time})
    (here : u.external.task? tid = some updated) (other : ∀ id, id ≠ tid → u.external.task? id = s.external.task? id) :
    KernelStop (h ++ [⟨s,d,u,es⟩]) u := by
  obtain ⟨_,old,phase⟩ := pendingSyscall_lookup call
  have grownFields := CopyGrowth.kernel_after_growth growth
  have storage {α : Type} {f : KernelData → α}
      (same : ∀ (tasks : Std.TreeMap Tid Task compare) (time : TimeState) (spaces : Std.TreeMap AddressSpaceId AddressSpace compare) (backing : BackingStore),
        f {s.external with tasks,current := none,time,spaces,backing} = f s.external) : f u.external = f s.external := by
    calc f u.external = f {grown with tasks := u.external.tasks,current := none,time := u.external.time} := congrArg f kernel
         _ = _ := by
           rw [grownFields]
           exact same _ _ _ _
  have files := storage (f := KernelData.openFiles) (fun _ _ _ _ => rfl)
  have sockets := storage (f := KernelData.sockets) (fun _ _ _ _ => rfl)
  have pipes := storage (f := KernelData.pipes) (fun _ _ _ _ => rfl)
  have ids := storage (f := KernelData.nextPidIdentity) (fun _ _ _ _ => rfl)
  have groups := storage (f := KernelData.processes) (fun _ _ _ _ => rfl)
  have spaces : u.external.spaces = grown.spaces := by rw [kernel]
  have fs := storage (f := KernelData.fileSystem) (fun _ _ _ _ => rfl)
  have scope {id t} (prev : s.external.task? id = some t) (next : u.external.task? id = some t) :
      childExecutable u id = childExecutable s id := by
    simpa only [childExecutable,prev,next,Option.bind_some,KernelData.space?,spaces] using growth.quiet.exe t.space
  refine ⟨?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_, by
    simpa only [SocketOwnership, SocketIdsBelowNext, KernelData.socket?, files,sockets] using stop.ownership⟩
  · apply debug_of_saved
    · intro id t row
      by_cases eq : id = tid
      · subst id; cases Option.some.inj (here.symm.trans row)
        have good := saved_of_stop stop _ _ old
        rw [phase] at good
        rw [raw]; exact good
      · exact saved_of_stop stop _ _ ((other _ eq).symm.trans row)
    · intro _ _ _ _ on; rw [kernel] at on; cases on
  · intro id t e row saved
    have prior : ∃ p, s.external.task? id = some p ∧ entryOf p.phase = some e := by
      by_cases eq : id = tid
      · subst id; cases Option.some.inj (here.symm.trans row); rw [raw] at saved; exact ⟨_,old,phase ▸ saved⟩
      · exact ⟨t,(other _ eq).symm.trans row,saved⟩
    obtain ⟨p,was,before⟩ := prior
    exact issued_next (stop.issue _ _ _ was before) _ ⟨_,was,before⟩ ⟨_,row,saved⟩
  · simpa only [usableFiles,KernelData.pipe?,KernelData.socket?,files,pipes,sockets] using stop.files
  · apply List.all_eq_true.mpr
    rintro ⟨id,t⟩ mem
    have row : u.external.task? id = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    by_cases eq : id = tid
    · subst id; cases Option.some.inj (here.symm.trans row)
      rcases plain with rfl | ⟨_,_,_,rfl⟩ | ⟨_,rfl⟩ <;> simp [Task.heldWait,raw]
    · have was := (other _ eq).symm.trans row
      simpa only [sockets,files,ids] using List.all_eq_true.mp stop.sockets.1 (id,t) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr was)
  · simpa only [socketErrors,KernelData.socket?,sockets] using stop.sockets.2
  · intro id t w row held
    by_cases eq : id = tid
    · subst id; cases Option.some.inj (here.symm.trans row); simp [Task.heldWait,raw] at held; subst w
      rcases plain with rfl | ⟨_,_,_,rfl⟩ | ⟨_,rfl⟩ <;> intro _ impossible <;> cases impossible
    · simpa only [retainedFile,files] using stop.held _ _ _ ((other _ eq).symm.trans row) held
  · intro id t e w row blocked side
    by_cases eq : id = tid
    · subst id; cases Option.some.inj (here.symm.trans row); cases raw.symm.trans blocked
      exact ⟨args, trivial, childArgs, parentArgs⟩
    · have was := (other _ eq).symm.trans row
      obtain ⟨args,reset,child⟩ := stop.blocked _ _ _ _ was blocked (scope was row ▸ side)
      exact ⟨waitArgs_of_space (s := {s with external := grown}) (by simp only [KernelData.space?,spaces])
        (by rw [fs]; exact (congrArg KernelData.fileSystem grownFields).symm) (CopyGrowth.waitArgs_after_growth growth args),by simpa only [resetError,files,sockets] using reset,child⟩
  · intro id t p row group i queued
    have was : s.external.process? t.process = some p := by simpa only [KernelData.process?,groups] using group
    by_cases eq : id = tid
    · subst id; cases Option.some.inj (here.symm.trans row)
      exact stop.signals _ _ _ old (owner ▸ was) _ (pending ▸ queued)
    · exact stop.signals _ _ _ ((other _ eq).symm.trans row) was i queued
  · intro id t row
    by_cases eq : id = tid
    · subst id; cases Option.some.inj (here.symm.trans row)
      exact ⟨robust.trans (stop.exitWork _ _ old).1,fun w eq => by simp [Task.exitWork,raw] at eq⟩
    · exact stop.exitWork _ _ ((other _ eq).symm.trans row)

/-- The wait installation without a preceding stack retry uses the source mappings. -/
theorem formed {h s u d es tid wait} (stop : KernelStop h s) (call : KernelData.PendingSyscall s.external tid)
    (updated : Task) (raw : updated.phase = .blocked call.entry wait)
    (plain : wait = .pause ∨ (∃ target addr usage, wait = .child target addr usage) ∨ ∃ sl, wait = .sleep sl)
    (args : waitArgs u tid updated call.entry wait)
    (childArgs : tid ≠ pid1 → childWait call.entry wait)
    (parentArgs : tid = pid1 → ParentWaitArgs call.entry wait)
    (robust : updated.robustHead = call.task.robustHead) (owner : updated.process = call.task.process)
    (pending : updated.pendingSignals = call.task.pendingSignals)
    (kernel : u.external = {s.external with tasks := u.external.tasks,current := none})
    (here : u.external.task? tid = some updated) (other : ∀ id, id ≠ tid → u.external.task? id = s.external.task? id) :
    KernelStop (h ++ [⟨s,d,u,es⟩]) u :=
  formed_after_growth stop call updated raw plain args childArgs parentArgs robust owner pending .refl
    (by rw [kernel]) here other

theorem pause_reply_step {h s u tid answers r es} (stop : KernelStop h s) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 34)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  have parent : tid = pid1 → ParentWaitArgs call.entry .pause := fun _ => by simp [ParentWaitArgs,number]
  have child : tid ≠ pid1 → childWait call.entry .pause := fun _ => .inl ⟨number,rfl⟩
  rw [number,pause_handler call] at ran
  cases answers <;> cases ran
  let t := {call.task with phase := Task.Phase.blocked call.entry .pause}
  let k := s.external.setTask tid t
  have row : k.task? tid = some t := by simp [k,task?_setTask]
  change Engine.completeSyscall P s tid ⟨.blocked,k,[]⟩ = .next u es at done_
  have current : k.current = some tid := call.selected
  simp only [Engine.completeSyscall,Rseq.guardTransition,Quiet.areasKept_of_source mi.childCalls.rseq,ite_true,
    current,beq_self_eq_true,Bool.and_true] at done_
  split at done_
  · cases done_
    apply formed stop call t rfl (.inl rfl) True.intro child parent rfl rfl rfl rfl row
    intro id neq; change k.task? id = _; simp [k,task?_setTask,neq.symm]
  · simp only [row] at done_
    dsimp only [t] at done_
    simp only [bne_self_eq_false,Bool.false_eq_true,ite_false] at done_
    cases done_
    apply formed stop call (Rseq.scheduleRefresh t) rfl (.inl rfl) True.intro child parent rfl rfl rfl rfl
    · change (k.modifyTask tid _).task? tid = _
      simp [task?_modifyTask,row]
    · intro id neq
      change (k.modifyTask tid _).task? id = _
      simp [task?_modifyTask,neq.symm,k,task?_setTask]

end ProvableZdr.Gate.Proof.Extra.KernelStop
