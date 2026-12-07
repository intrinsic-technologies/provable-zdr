import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.OpenObjects
import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenFault
import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenGrowth
import ProvableZdr.Gate.Proof.Sub.IoRetry.Frame

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files

/-- Every actual retry of an open grows the selected task's address space. -/
private theorem open_growth {s : KernelState} {tid raw u} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (growth : Files.ModelWrite.Grown (Open.execute (.decode raw)) s.external u) :
    Sub.IoRetry.Grown call.task.space s.external u ∧ ∃ sp, u.space? call.task.space = some sp := by
  obtain ⟨_,facts⟩ := mi.procs
  obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
  obtain ⟨sp,vm⟩ := (KernelFrame.task_resources facts.tasks row (by simp [Task.holdsResources,Task.exitWork,phase])).2.1
  induction growth with
  | same => exact ⟨.refl _ _,sp,vm⟩
  | @grow mid sid start count rem stack _ failed boundary ih =>
    obtain ⟨frame,space,has⟩ := ih
    obtain ⟨ctx,rfl,fault⟩ := failed
    have active : ctx.kernel.currentTask? = some call.task := by
      simp only [KernelData.currentTask?, KernelData.task?, frame.current, frame.tasks,call.selected,Option.bind_some]
      exact row
    have id := (ChildTrack.open_fault_page active has fault).1
    have same : (⟨sid⟩ : AddressSpaceId) = call.task.space := by rw [id]
    rw [same]
    exact ⟨frame.trans (.grow ..),(ChildTrack.open_growth_space has start count stack.permissions stack.kind).imp
      (fun _ h => h.1)⟩

private def SelectedFields (k u : KernelData) : Prop :=
  u.current = k.current ∧ u.nextPidIdentity = k.nextPidIdentity ∧ u.spaces = k.spaces

private theorem choice_nontrunc {k rs req} (safe : ∀ device, req.truncates device = false)
    (choice : Open.Choice k rs req) : SelectedFields k (Open.effect k rs req choice).kernel := by
  cases choice with
  | openedExisting _ _ _ _ _ _ _ _ _ opened =>
    obtain ⟨rfl,_⟩ := Opens.opened_source opened
    simp only [Open.effect,Files.truncate_on_open_eq,safe,Bool.false_and,Bool.false_eq_true,ite_false]
    exact ⟨rfl,rfl,rfl⟩
  | created => exact ⟨rfl,rfl,rfl⟩
  | failed err why =>
    cases why <;> first | exact ⟨rfl,rfl,rfl⟩ | (exfalso; simpa [safe] using (by assumption : req.truncates _ = true))

/-- The open handler always keeps both task tables and the host facts. To
complete its row frame it suffices to describe its changes to address spaces. -/
theorem open_rows_of_spaces {s : KernelState} {tid raw answers cpu r}
    (call : KernelData.PendingSyscall s.external tid) (run : Syscalls.execute s.external 2 raw answers cpu = .ok r)
    (current : r.kernel.current = s.external.current) (ident : r.kernel.nextPidIdentity = s.external.nextPidIdentity)
    (exe : ∀ sid, (r.kernel.space? sid).bind (·.executable) = (s.external.space? sid).bind (·.executable))
    (peers : ∀ sid, sid ≠ call.task.space → r.kernel.space? sid = s.external.space? sid) : IoRows s.external r.kernel := by
  obtain ⟨tasks,_,_,groups,_⟩ := Files.open_dispatch_process_tables run
  have row (id) : r.kernel.task? id = s.external.task? id := by simp only [KernelData.task?,tasks]
  refine ⟨current,fun id => by simp only [KernelData.process?,groups],exe,?_,ident,
    congrArg (·.nestedPidNamespace) (Files.open_dispatch_hostFacts run)⟩
  intro caller old selected found
  obtain rfl := Option.some.inj (call.selected.symm.trans selected)
  obtain rfl := Option.some.inj ((Option.get_mem call.present).symm.trans found)
  exact ⟨fun id _ => row id,peers,_,(row _).trans found,rfl,rfl,rfl,rfl,fun i mem => .inl mem,.inl rfl⟩

/-- A non-truncating open can install a description, and its retry can grow the
caller's space. Other spaces, every task and every process keep their rows. -/
theorem nontrunc_open_rows {s : KernelState} {tid raw answers cpu r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (safe : ∀ device, (Open.Arguments.decode raw).toRequest.truncates device = false)
    (run : Syscalls.execute s.external 2 raw answers cpu = .ok r) : IoRows s.external r.kernel := by
  have which : catalog.lookup 2 = some (Handler.returning fun raw => growingStacks (Open.execute (.decode raw))) := rfl
  obtain ⟨v,last,space,post,body,_,sweep,result⟩ := Files.dispatch_return which run
  change Kvm.releaseUnheld space last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (Procs.OpenCall.body_referenced mi body)] at sweep
  cases sweep
  obtain ⟨k,rs,choice,grew,actual,_⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Files.ModelOpenKernel ProvableZdr.Gate.Proof.Files.ModelOpen.retry)
      (Open.Arguments.decode raw).toRequest .same body
  have g := (open_growth mi call grew).1
  have tables : SelectedFields k r.kernel := by rw [result,actual]; exact choice_nontrunc safe choice
  apply open_rows_of_spaces call run (tables.1.trans g.current) (tables.2.1.trans g.ident)
  · intro sid
    simpa only [KernelData.space?,tables.2.2] using g.exe sid
  · intro sid ne
    simpa only [KernelData.space?,tables.2.2] using g.peers sid ne

/-- The full reply frame for the engine's read-only open and PID 1's marker,
device and exclusive-creation opens. None of those flags permit truncation. -/
theorem openReply_nontrunc_flags {s : KernelState} {tid raw answers cpu r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (flags : raw.arg2 = Llama2c.openFlagsRO ∨ raw.arg2 = 0x80000 ∨ raw.arg2 = 0x80002 ∨ raw.arg2 = 0x800c1)
    (run : Syscalls.execute s.external 2 raw answers cpu = .ok r) :
    RowsSocketsDescriptions r.outcome tid raw s.external r.kernel := by
  intro _
  refine ⟨nontrunc_open_rows mi call ?_ run,openSocketsDescriptions mi run⟩
  intro device
  rcases flags with f | f | f | f <;>
    simp only [Open.Arguments.decode,Open.Arguments.toRequest,f,Open.Request.truncates,Open.Request.build] <;>
    cases device <;> decide +kernel

theorem childOpenReply {s : KernelState} {tid answers cpu r} (mi : MachineInv s) (child : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 2)
    (run : Syscalls.execute s.external 2 (Engine.syscallArguments call.entry.context) answers cpu = .ok r) :
    RowsSocketsDescriptions r.outcome tid (Engine.syscallArguments call.entry.context) s.external r.kernel :=
  openReply_nontrunc_flags mi call (.inl ((mi.childCalls.noWriteOpen tid child call).2.2.2.2.2 nr).2.1) run

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
