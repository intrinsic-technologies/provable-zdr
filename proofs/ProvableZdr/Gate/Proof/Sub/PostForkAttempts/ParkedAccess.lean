import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReadSlot
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ReadEndsLedger

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket Contracts.Wire Walk Transfers

/-- The VFS has already checked read access when a scalar read parks. The pipe or
socket wait keeps the very description for which the check succeeded. -/
private theorem readParkAccess {ctx last : Context} {args : Read.Arguments}
    (targets : CallerTargets ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (ran : (Read.execute args).run ctx = .ok (.blocked,last)) :
    ∃ key f, ctx.kernel.openFiles.openFiles.get? key = some f ∧ f.Readable ∧
      (ChildFds.PipeReadParked ctx.kernel last.kernel key ∨
       ∃ it : SocketTransfer, it.file = key ∧ ReceiveKernel it ctx.kernel last.kernel .blocked) := by
  unfold Read.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table,space,d,mid,tabled,_,same,checked⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ChildReadHandler ProvableZdr.Gate.Proof.ChildFds.read_front)
      tail (fun _ _ => BlockEntry.NeverBlocks.returns _)
  obtain ⟨access,start,test,method⟩ := run_bind_ok checked
  have kernel := (checkedRead _ _ _ _ test).trans same
  cases access with
  | error err => cases method
  | ok access =>
    refine ⟨_,_,d.openFilePresent,access.readable,?_⟩
    have kinds := targets table d.descriptor d.entry d.openFile tabled d.descriptorPresent d.openFilePresent
    have effect := (privconst% ProvableZdr.Gate.Proof.Machine.ParentReadFirst ProvableZdr.Gate.Proof.read_target_parks)
        d space args.buffer args.count access (kernel ▸ sockets) kinds method
    rw [kernel] at effect
    exact effect

/-- Every first reference in PID 1's blocked scalar read was opened for reading. -/
def ParkedAccess (s : KernelState) : Prop :=
  ∀ {t en wait key f}, s.external.task? pid1 = some t → t.phase = .blocked en wait →
    Engine.syscallNumber en.context = 0 → wait.references.head? = some key →
    s.external.openFiles.openFiles.get? key = some f → f.Readable

theorem parkedAtReply {s u : KernelState} {answers es r}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external pid1)
    (nr : Engine.syscallNumber call.entry.context = 0)
    (ran : Syscalls.execute s.external 0 (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r) (blocked : r.outcome = .blocked)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) : ParkedAccess u := by
  intro t en wait key f found phase _ head opened
  have cur := (pendingSyscall_lookup call).1
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have targets := ChildCases.callerTargets mi call
  obtain ⟨handler,normal⟩ := Handlers.closed ready mi.sockets targets (ChildCases.ioctlSite mi call)
    (show (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers by rw [nr]; decide)
    (nr ▸ ran)
  have quiet := ScheduleRows.complete (handler.ready ready) normal.1 done_
  obtain ⟨old,row,oldPhase⟩ := quiet.waits pid1 en wait ⟨t,found,phase⟩
  obtain ⟨ctx,last,⟨tables,kinds,vsocks⟩,body,kernel⟩ := blocked_catalog_body_at
    (op := fun a => Read.execute (Read.Arguments.decode a))
    (fun k => CallerTargets k ∧ OnlyVsockSockets k) ⟨targets,mi.sockets⟩
    (fun g id start n perm kind h => ⟨h.1.grow id start n perm kind,by
      unfold StackGrowth.grow; split <;> exact h.2⟩) rfl ran blocked
  obtain ⟨file,original,atFile,access,effect⟩ := readParkAccess kinds vsocks body
  rw [← kernel] at effect
  have finish {tid : Tid} {b : Task} {entry : SyscallEntry} {reason : Wait} (sel : ctx.kernel.current = some tid)
      (update : r.kernel = ctx.kernel.setTask tid {b with phase := .blocked entry reason})
      (ref : reason.references.head? = some file) : f.Readable := by
    cases Option.some.inj ((tables.current.trans cur).symm.trans sel)
    rw [update,task?_setTask,ite_eq_left rfl] at row
    cases row
    cases oldPhase
    cases Option.some.inj (ref.symm.trans head)
    have hit : ctx.kernel.openFiles.openFiles.get? key = some f := by
      simpa only [quiet.opened,update,KernelData.setTask] using opened
    exact Option.some.inj (atFile.symm.trans hit) ▸ access
  rcases effect with ⟨tid,b,en,reason,sel,atB,_,pipe,update⟩ | ⟨it,name,effect⟩
  · apply finish sel update
    rcases pipe with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> rfl
  · cases effect with
    | blocked sel atB _ update =>
      exact finish sel update (congrArg some name)

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
