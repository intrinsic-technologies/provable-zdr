import ProvableZdr.Gate.Proof.Machine.CallPolicyWriteOrigin
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Calls
import ProvableZdr.Gate.Proof.Sub.KfFields.ParentActiveReply
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Resources

/-! A blocked pipe transfer retains the identity of its issuing open description. The child
status writer carries that identity in its incarnation row. For PID 1, a newly blocked
read or write still owns the description in its descriptor table. -/

namespace ProvableZdr.Gate.Proof.Quiet.Handlers.PipeWaitSlots
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Sub.KfFields.ParentSession Contracts.Reply ForkHistory

/-- A blocked scalar transfer of PID 1 keeps its first reference in its own table. -/
def ParentHeads (s : KernelState) : Prop :=
  ∀ {t e w f}, s.external.task? pid1 = some t → t.phase = .blocked e w →
    (Engine.syscallNumber e.context = 0 ∨ Engine.syscallNumber e.context = 1) →
    w.references.head? = some f → OwnSlot s.external t f

/-- The pre-exec child's only wait with a reference is its scalar status write. -/
theorem child_of_source {h s w tid task entry wait file} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (safe : Llama2c.PrefixConfined engineElf)
    (other : tid ≠ pid1) (found : s.external.task? tid = some task)
    (phase : task.phase = .blocked entry wait) (mem : file ∈ wait.references) :
    Pid1DescriptorRetains s file := by
  by_cases engine : childExecutable s tid = some 4
  · exact (src.extra.replay.noWaiting safe other found engine entry
      (.inl ⟨wait, phase⟩)).elim
  obtain ⟨_, _, _, ch, _, _, _, _, walk⟩ := Extra.ChildTrack.incarnation
    src.extra.childTrack inv.endpoint.refined.lifetime.domain other found
  rcases walk.last.1.2 engine _ _ _ found phase with ⟨_, _, rfl⟩ | ⟨_, _, id, slot, rfl⟩
  · cases mem
  · obtain rfl : file = id := List.mem_singleton.mp mem
    simp only [descriptorId, found, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at slot
    obtain ⟨table, tab, desc, hit, eq⟩ := slot
    exact ⟨task.fileTable, table, ch.statusFd, desc, tab, hit, eq⟩

theorem read_reply {s u : KernelState} {answers es r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 0)
    (ran : Syscalls.execute s.external 0 (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r) (blocked : r.outcome = .blocked)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es)
    {t e w f} (found : u.external.task? pid1 = some t) (phase : t.phase = .blocked e w)
    (head : w.references.head? = some f) : OwnSlot u.external t f := by
  have cur := (pendingSyscall_lookup call).1
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have targets := ChildCases.callerTargets mi call
  obtain ⟨handler,normal⟩ := Handlers.closed ready mi.sockets targets (ChildCases.ioctlSite mi call)
    (show (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers by rw [nr]; decide)
    (nr ▸ ran)
  have quiet := ScheduleRows.complete (handler.ready ready) normal.1 done_
  obtain ⟨before, hit, kept⟩ := (ChildKept.complete (handler.ready ready) normal.1 done_).tasks pid1 t found
  obtain ⟨old, row, oldPhase⟩ := quiet.waits pid1 e w ⟨t, found, phase⟩
  cases Option.some.inj (row.symm.trans hit)
  obtain ⟨ctx,table,desc,tables,tabled,slot,effect⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ParentReadFirst ProvableZdr.Gate.Proof.read_dispatch_parks)
      targets mi.sockets ran blocked
  have current := tables.current.trans cur
  have finish {tid b en reason} (sel : ctx.kernel.current = some tid) (atB : ctx.kernel.task? tid = some b)
      (update : r.kernel = ctx.kernel.setTask tid {b with phase := .blocked en reason})
      (ref : reason.references.head? = some desc.openFileId) : OwnSlot u.external t f := by
    cases Option.some.inj (current.symm.trans sel)
    rw [update, task?_setTask, ite_eq_left rfl] at row
    cases row
    cases oldPhase
    obtain rfl := Option.some.inj (ref.symm.trans head)
    refine ⟨table, _, desc, ?_, slot, rfl⟩
    change u.external.fileTables.get? t.fileTable = some table
    rw [quiet.tables, kept.2.1, update]
    simpa only [KernelData.currentFileTable?, KernelData.currentTask?, current, atB, Option.bind_some,
      KernelData.fileTable?, KernelData.setTask] using tabled
  rcases effect with ⟨tid,b,en,reason,sel,atB,_,pipe,update⟩ | ⟨it,name,effect⟩
  · apply finish sel atB update
    rcases pipe with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> rfl
  · cases effect with
    | blocked sel atB _ update =>
      apply finish sel atB update
      exact congrArg some name

theorem write_reply {s u : KernelState} {answers es r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 1)
    (ran : Syscalls.execute s.external 1 (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r) (blocked : r.outcome = .blocked)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es)
    (frame : Pid1FdsEq s.external u.external) {t e w f}
    (found : u.external.task? pid1 = some t) (phase : t.phase = .blocked e w)
    (head : w.references.head? = some f) : OwnSlot u.external t f := by
  obtain ⟨cur,was,ph⟩ := pendingSyscall_lookup call
  let n := ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat
  obtain ⟨ofd,target,view,_⟩ := mi.fds.writePending (number := n) ⟨call.task,was,ph,nr,rfl⟩
  have resolved := view.pending _ was ph
  simp only [descriptorId,was,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at resolved
  obtain ⟨table,tabled,desc,slot,rfl⟩ := resolved
  obtain ⟨file,opened,rfl⟩ := view.opened
  let d : Syscalls.Files.DescriptorContext s.external table := ⟨n,desc,file,slot,opened⟩
  have current : s.external.currentFileTable? = some table := by
    simpa only [KernelData.currentFileTable?,KernelData.currentTask?,cur,was,Option.bind_some] using tabled
  have src : OwnSlot s.external call.task desc.openFileId := ⟨table,n,desc,tabled,slot,rfl⟩
  suffices id : w.references.head? = some desc.openFileId by
    cases Option.some.inj (head.symm.trans id)
    exact OwnSlot.forth frame was found src
  rcases Sub.KfFields.ParentSession.blocking_target d rfl current
    (ChildCases.callerTargets mi call) ran blocked with ⟨_,pipe⟩ | ⟨_,sock⟩
  · obtain ⟨b,_,_,row,ph,wait⟩ := blocked_pipe_reply d rfl current pipe ran blocked done_
    cases Option.some.inj (found.symm.trans row)
    cases (Task.Phase.blocked.inj (phase.symm.trans ph)).2
    exact wait.held
  · obtain ⟨b,_,_,row,ph,it,rfl,id⟩ := completed_park blocked
      (socket_write_park d rfl current sock mi.sockets ran blocked) done_
    cases Option.some.inj (found.symm.trans row)
    cases (Task.Phase.blocked.inj (phase.symm.trans ph)).2
    exact congrArg some id

end ProvableZdr.Gate.Proof.Quiet.Handlers.PipeWaitSlots
