import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafePipe
import ProvableZdr.Gate.Proof.Machine.Extra.IoctlReply

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Procs.Retry.Write Walk Transfers

private theorem nsmValue (cmd addr) : Produces (Nsm.ioctl cmd addr) (fun v => Errno.restartCode? v = none) := by
  unfold Nsm.ioctl
  repeat' first
    | (rintro _ _ _ ⟨⟩; done)
    | (with_reducible apply produces_ret; decide)
    | with_reducible apply produces_throw
    | with_reducible refine produces_bind (fun x => ?_)
    | split
    | dsimp only
  all_goals
    apply produces_ret
    rename_i valid
    first
      | (exfalso; apply valid; decide)
      | (rename_i err
         -- lean-x86: `Nsm.Choice.failed` carries `error ∈ Nsm.failureErrnos`.
         have mem : err ∈ [Errno.ENOMEM, .ENOSPC, .EIO, .ETIMEDOUT, .ENODATA] := valid
         simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
         rcases mem with eq | eq | eq | eq | eq <;> subst err <;> decide)
      | (rename_i err
         have mem : err ∈ [Errno.ENOMEM, .ENOSPC, .EIO, .ETIMEDOUT, .ENODATA] := by
           apply List.contains_iff_mem.mp
           cases flag : [Errno.ENOMEM, .ENOSPC, .EIO, .ETIMEDOUT, .ENODATA].contains err
           · rw [flag] at valid
             exact (valid rfl).elim
           · rfl
         simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
         rcases mem with eq | eq | eq | eq | eq <;> subst err <;> decide)

/-- The non-device branches reject the descriptor or request. The NSM branch
returns zero or one of the explicit copy and device errors. -/
private theorem ioctlValue (args : Ioctl.Arguments) {c last : Context} {out : Outcome}
    (site : IoctlSite args.descriptor.toNat c.kernel) (ran : (Ioctl.execute args).run c = .ok (out,last)) :
    ∃ v, out = .returns v ∧ Errno.restartCode? v = none := by
  unfold Ioctl.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table,mid,got,tail⟩ := run_bind_ok tail
  obtain ⟨rfl,found⟩ := run_getFileTable got
  obtain ⟨d,next,desc,tail⟩ := run_bind_ok tail
  cases d with
  | none => cases tail; exact ⟨_,rfl,by decide⟩
  | some d =>
    have kind := site table d.entry d.openFile found ((run_descriptorContext desc) ▸ d.descriptorPresent) d.openFilePresent
    dsimp only at tail
    -- lean-x86: `Ioctl.execute` has no VFS-handled request check before the file's ioctl.
    unfold LinuxUser.Syscalls.Files.FileOperations.ioctl at tail
    rcases kind with ⟨_,eq⟩ | ⟨_,eq⟩
    · simp only [eq] at tail
      split at tail
      · cases tail; exact ⟨_,rfl,by decide⟩
      change ((Outcome.returns <$> Nsm.ioctl _ _).run next) = _ at tail
      rw [StateT.run_map] at tail
      cases body : (Nsm.ioctl (args.request.setWidth 64) args.argument).run next with
      | error e => rw [body] at tail; cases tail
      | ok pair =>
        obtain ⟨v,mid⟩ := pair
        rw [body] at tail
        cases tail
        exact ⟨v,rfl,nsmValue _ _ body⟩
    · simp only [eq] at tail
      split at tail <;> cases tail
      exact ⟨_,rfl,by decide⟩

theorem ioctlCompleted : Completed 16 := by
  intro h s w tid answers r inv src call pending turn number ran ready nonrestore check
  obtain rfl := pid1_of_reply_number src.machine turn call.selected call (by rw [number]; decide)
  let args := Ioctl.Arguments.decode (Engine.syscallArguments call.entry.context)
  have site := ChildCases.ioctlSite src.machine call number
  have which : catalog.lookup 16 = some (fun raw => growingStacks (Ioctl.execute (.decode raw))) := rfl
  obtain ⟨last,acted,_,_,release⟩ := Cleanup.OpenEvents.dispatch_outcome_release which ran
  obtain ⟨v,grown,out,normal,growth,copied⟩ : ∃ v grown, r.outcome = .returns v ∧ Errno.restartCode? v = none ∧
      KernelFrame.Grows s.external grown ∧ ReplyCopy.Frame grown last.kernel call.task.space := by
    apply KernelFrame.stack_retries (Q := fun out k => ∃ v grown, out = .returns v ∧ Errno.restartCode? v = none ∧
      KernelFrame.Grows s.external grown ∧ ReplyCopy.Frame grown k call.task.space) _ acted
    intro c after out growth body
    have atFd := growth.induct_state (A := IoctlSite args.descriptor.toNat) site
      (fun _ id start count region _ prior => prior.grow id start count region.permissions region.kind)
    obtain ⟨v,rfl,normal⟩ := ioctlValue args atFd body
    obtain ⟨_,eq,same | ⟨start,source,nsm⟩⟩ := ioctl_result args atFd body
    · exact ⟨v,_,rfl,normal,growth,same ▸ ReplyCopy.Frame.refl ..⟩
    · refine ⟨v,_,rfl,normal,growth,?_⟩
      exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.IoctlReply
        ProvableZdr.Gate.Proof.Extra.KernelStop.nsm_copy) c.kernel call.task (ReplyCopy.current_of_growth growth call) _ _
        (source ▸ ReplyCopy.Frame.refl ..) nsm
  have final := release (copied.noKvm growth src.machine.pid1.noKvm)
  have current := congrArg KernelData.current copied.kernel
  have tasks := congrArg KernelData.tasks copied.kernel
  apply False.elim ∘ check
  apply parentReturn src call out normal
  · exact final ▸ current.trans (growth.quiet.current.trans call.selected)
  · change last.kernel.tasks = grown.tasks at tasks
    simpa only [final, KernelData.task?, tasks, growth.quiet.tasks] using (pendingSyscall_lookup call).2.1

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
