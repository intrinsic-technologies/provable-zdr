import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeCases
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReply
import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryBuffers

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Procs.Retry.Write

/-- A returned value and an intact PID-1 task row discharge the engine's
ordinary return checks, including pending signals and rseq notification. -/
theorem parentReturn {h s r v} (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (out : r.outcome = .returns v)
    (normal : Errno.restartCode? v = none) (selected : r.kernel.current = some pid1)
    (task : r.kernel.task? pid1 = some call.task) : replySafe.Direct pid1 r := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨next,atNext,same,_⟩ := pendingSyscall?_of selected task phase
  simp only [replySafe.Direct,out]
  exact ⟨normal,next,atNext,same ▸ src.machine.pid1.pid1Quiet.not_pending found,
    same ▸ src.extra.prefixRest.noNotify _ _ found⟩

theorem reservationNormal (e : Syscalls.Files.DescriptorReservationError) :
    Errno.restartCode? e.toErrno.result = none := by
  cases e with
  | descriptorTableFull => decide
  | growthFailed why => cases why <;> decide

private theorem pipeValue (addr flags) :
    Produces (Pipe.create addr flags) (fun v => Errno.restartCode? v = none) := by
  unfold Pipe.create
  repeat' first
    | (with_reducible apply produces_ret; decide)
    | (with_reducible apply produces_ret; exact reservationNormal _)
    | with_reducible apply produces_throw
    | with_reducible refine produces_bind (fun x => ?_)
    | split
    | dsimp only
  all_goals
    apply produces_ret
    -- lean-x86: `Pipe.Allocation.read` carries `error = ENFILE ∨ error = ENOMEM`.
    first
      | (rcases ‹_ = Errno.ENFILE ∨ _ = Errno.ENOMEM› with eq | eq <;> rw [eq] <;> decide)
      | (rename_i choice
         simp only [Bool.or_eq_true, beq_iff_eq] at choice
         rcases choice with eq | eq <;> rw [eq] <;> decide)

theorem pipe2Completed : Completed 293 := by
  intro h s w tid answers r inv src call pending turn number ran ready nonrestore check
  obtain rfl := pid1_of_reply_number src.machine turn call.selected call (by rw [number]; decide)
  obtain ⟨v,mid,space,post,acted,returned,sweep,final⟩ := Files.dispatch_return
    (show catalog.lookup 293 = some (Handler.returning fun raw =>
      growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32))) from rfl) ran
  obtain ⟨normal,grown,growth,done⟩ : Errno.restartCode? v = none ∧ ∃ grown, KernelFrame.Grows s.external grown ∧
      PipeReply.Done grown call.task.space mid.kernel := by
    apply KernelFrame.stack_retries (Q := fun x k => Errno.restartCode? x = none ∧
      ∃ g, KernelFrame.Grows s.external g ∧ PipeReply.Done g call.task.space k) _ acted
    intro c last x growth body
    exact ⟨pipeValue _ _ body,_,growth,PipeReply.pipe_done (ReplyCopy.current_of_growth growth call) _ _ (.refl ..) body⟩
  change Kvm.releaseUnheld space mid = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (done.noKvm growth src.machine.pid1.noKvm).allKvmReferenced] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  have rows : mid.kernel.current = grown.current ∧ mid.kernel.tasks = grown.tasks := by
    rcases done with copied | ⟨m,caller,fd1,fd2,f1,f2,flag,copied,_,_,_,shape⟩
    · have cur := congrArg KernelData.current copied.kernel
      have tasks := congrArg KernelData.tasks copied.kernel
      exact ⟨cur,tasks⟩
    · have cur := congrArg KernelData.current copied.kernel
      have tasks := congrArg KernelData.tasks copied.kernel
      rw [shape]
      exact ⟨cur,tasks⟩
  apply False.elim ∘ check
  apply parentReturn src call returned normal
  · rw [final,rows.1,growth.quiet.current,call.selected]
  · simpa only [final, KernelData.task?, rows.2, growth.quiet.tasks] using (pendingSyscall_lookup call).2.1

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
