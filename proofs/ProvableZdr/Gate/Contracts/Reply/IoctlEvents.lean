import ProvableZdr.Gate.Contracts.Reply.HandlerEvents
import ProvableZdr.Gate.Proof.ProcFrames

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files HandlerEvents

private theorem nsmEvents (command address : BitVec 64) : KeepsEvents (LinuxUser.Nsm.ioctl command address) := by
  have read (addr n) : KeepsEvents (readUserBytes addr n) := by
    unfold readUserBytes readSucceedsOr
    repeat' first | apply keepAccess | apply keepSpace | handler_event_step
  unfold LinuxUser.Nsm.ioctl modifyKernel
  repeat' first | apply read | apply keepWrite | handler_event_step

private theorem ioctlBody {ctx last : Context} {v} (raw : RawArguments) (site : NsmDescriptorAt raw ctx.kernel)
    (ran : (Ioctl.execute (Ioctl.Arguments.decode raw)).run ctx = .ok (v,last)) : last.events = ctx.events := by
  obtain ⟨table,d,node,files,num,target⟩ := site
  have tables : getFileTable.run ctx = .ok (table,ctx) := by simp [getFileTable,StateT.run_bind,files]; rfl
  have lookup : (descriptorContext? ctx.kernel table d.descriptor).run ctx = .ok (some d,ctx) := by
    cases d with
    | mk n entry opened fdFound fileFound => exact LinuxUserProofs.VM.descriptorContext_run _ _ n entry opened ctx fdFound fileFound
  simp only [Ioctl.execute,Ioctl.Arguments.decode,StateT.run_bind,StateT.run_get,pure_bind,tables,
    ok_bind_step,num,lookup,FileOperations.ioctl,target,DriverFile.ioctl] at ran
  repeat' split at ran
  all_goals first
    | (cases ran; rfl)
    | (rw [StateT.run_map] at ran
       dsimp only [Functor.map,Except.map] at ran
       split at ran <;> try contradiction
       rename_i pair tested
       obtain ⟨x,after⟩ := pair
       cases ran
       exact nsmEvents _ _ tested)

private theorem growingIoctl {ctx last v} (raw : RawArguments) (site : NsmDescriptorAt raw ctx.kernel)
    (ran : (growingStacks (Ioctl.execute (Ioctl.Arguments.decode raw))).run ctx = .ok (v,last)) :
    last.events = ctx.events := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize hf : ctx.answers.length + 1 = fuel at ran
  generalize hk : ctx.kernel = k at ran site
  generalize ha : ctx.answers = ans at ran
  clear hf hk ha
  induction fuel generalizing k ans with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran <;> first
        | exact ih _ ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.nsm_grow) raw _ _ _ _ _ _ site) _ ran
        | contradiction
    · rename_i value mid ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact ioctlBody (last := mid) (ctx := ⟨k,ans,ctx.events,some [],ctx.cpu⟩) raw site ok
    · contradiction

/-- The measured NSM ioctl records its request in the NSM device state and emits no socket event. -/
theorem ioctl_reply_events {h s w u es answers args} {r : Result}
    (inv : Invariant installed h s w) (site : NsmDescriptorAt args s.external)
    (ran : Syscalls.execute s.external 16 args answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) : es = [] := by
  have route : catalog.lookup 16 = some (fun raw => growingStacks (Ioctl.execute (Ioctl.Arguments.decode raw))) := rfl
  obtain ⟨last,body,events⟩ := Cleanup.OpenEvents.dispatch_outcome_events route ran
  obtain ⟨frame,n,returned⟩ := nsm_dispatch site ran
  obtain ⟨_,found,_⟩ := inv.endpoint.pid1Process.task
  have off := (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.off_of_signal_view) found
    (inv.endpoint.pid1Quiet.not_pending found) (frame.tasks pid1)
  exact (quiet_return_events returned off done_).trans (events.trans (growingIoctl _ site body))

end ProvableZdr.Gate.Contracts.Reply
