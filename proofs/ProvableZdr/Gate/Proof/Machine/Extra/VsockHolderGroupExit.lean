import ProvableZdr.Gate.Proof.Machine.Extra.VsockConnectExit
import ProvableZdr.Gate.Proof.Machine.Extra.VsockHolderMemory
import ProvableZdr.Gate.Proof.Machine.Extra.ExitGroupFrame

namespace ProvableZdr.Gate.Proof.VsockConnect.GroupExit
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls Procs Walk Extra.ExitGroupFrame

private theorem stage {base : KernelData} : PreservesStage (Kept base) := by
  intro child c last tid t work clear out a old off cur row ph ran
  change Kept base last.kernel
  change Kept base c.kernel at old
  apply Kept.trans (m := c.kernel) old
  cases st : work.stage with
  | cleanup => exact (Kept.cleanup_body a.handler.facts.waits cur row ph st ran).2
  | release =>
    obtain ⟨_,_,_,tasks,_⟩ := exit_release_body a.handler a.sockets cur row ph st ran
    apply Kept.trans (m := VM.finishExitStage c.kernel tid work .notify) _ (Kept.tables tasks)
    exact (Kept.refl _).modify _ _ (fun _ _ _ held => by cases held)
  | notify =>
    obtain ⟨_,status,reported,_,ret,finish⟩ := exit_notify_exact a.handler.facts off cur row st ran
    exact Kept.notify ⟨c.kernel,status,reported,.refl,ret,
      ret.finish_choices a.handler.facts a.init a.quiet a.handler.ready.actions off finish⟩

/-- Both the yielding and the synchronous exit_group keep each held connect
with its original task, through cleanup, release and publication. -/
theorem handler {s : KernelState} {tid a r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external 231 (Engine.syscallArguments call.entry.context) a (Engine.cpuInfo P) = .ok r) :
    Kept s.external r.kernel := by
  obtain ⟨child,facts⟩ := mi.procs
  obtain ⟨cur,found,ph⟩ := pendingSyscall_lookup call
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending found ph
    have listed := regs.1.allowed
    rw [nr] at listed
    exact absurd listed (by decide)
  have prior : ExitGroupCall.Active child s.external := .of_machine mi facts
  apply Kept.dispatchHandler (handler := fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) rfl _ ran
  intro last out body
  apply KernelFrame.stack_retries (Q := fun _ k => Kept s.external k) _ body
  intro c last out growth run
  have active := growth.induct_state prior (fun _ _ _ _ _ _ h => h.grow ..)
  have rows : Kept s.external c.kernel := Kept.tables growth.quiet.tasks
  apply (group (Q := Kept s.external) stage (fun _ held _ _ p st => held.trans (Kept.groupExit _ _ p st))
    active rows (growth.quiet.current.trans cur) (task := call.task) _ off run).2
  simpa only [KernelData.task?,growth.quiet.tasks] using found

end ProvableZdr.Gate.Proof.VsockConnect.GroupExit
