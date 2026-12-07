import ProvableZdr.Gate.Proof.Sub.IoRetry.BodyVsock

/-! # Retried transfers: the VSOCK walks

`Vsock.resumeTransfer` from the started kernel of PID 1 ends in the post-state of its outcome.
Only PID 1 waits on a VSOCK transfer (`BodySource.childPipe`), so the broken-pipe `SIGPIPE` is
never fatal here. -/

namespace ProvableZdr.Gate.Proof.Sub.IoRetry
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

namespace BodyWalk

section
variable {g : KernelData} {tid : Tid} {task : Task} {entry : SyscallEntry}

local macro "base_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible refine Ends.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Ends.ret _
  | ((with_reducible refine Ends.retOf ?_); exact ⟨_, rfl⟩)
  | with_reducible apply Ends.stop
  | with_reducible apply Ends.block
  | with_reducible apply Ends.bindPure
  | with_reducible refine Ends.loopRange _ _ _ (fun _ _ => ?_) (fun _ => ?_) (fun _ _ => ?_)
  | with_reducible refine Ends.loop _ _ _ (fun _ _ => ?_) (fun _ => ?_) (fun _ _ => ?_)
  | with_reducible refine Ends.seq ?_ (fun _ => ?_)
  | with_reducible apply keeps_held
  | with_reducible apply keeps_setConnected
  | with_reducible apply keeps_emit
  | with_reducible apply keeps_gather
  | with_reducible apply keeps_scatter
  | with_reducible exact keeps_count
  | with_reducible exact keeps_read (Walk.Reads.errors _)
  | with_reducible exact keeps_read Walk.Reads.getState
  | with_reducible exact keeps_read Walk.Reads.task
  | with_reducible exact keeps_read Walk.Reads.answer
  | with_reducible exact keeps_current
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | ((with_reducible refine KeepsWith.ret ?_); intro _ h; cases h; try exact ⟨_, rfl⟩)
  | with_reducible apply KeepsWith.stop
  | with_reducible refine KeepsWith.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine KeepsWith.seq ?_ (fun _ => ?_)
  | assumption
  | split
  | contradiction)

theorem ends_waitFor (iter : SocketTransfer) (w : VsockWait) :
    Ends g tid task entry (running tid entry)
      ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) iter w) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' base_walk

theorem ends_brokenPipe (isInit : tid = pid1)
    (solo : ∀ id t, g.task? id = some t → t.process = task.process → id = tid) (completed : Nat) (flags : BitVec 32) :
    Ends g tid task entry (running tid entry) (LinuxUser.Syscalls.Socket.Stream.brokenPipe completed flags) := by
  unfold LinuxUser.Syscalls.Socket.Stream.brokenPipe
  dsimp only
  refine Ends.ite _ (fun _ => ?_) (fun _ => ?_)
  · refine Ends.sigpipe solo (fun _ => ?_) (fun ne => absurd isInit ne)
    dsimp only
    exact Ends.retOf ⟨_, rfl⟩
  · exact Ends.retOf ⟨_, rfl⟩

theorem ends_receive (isInit : tid = pid1) (iter : SocketTransfer) :
    Ends g tid task entry (running tid entry) (LinuxUser.Syscalls.Socket.Vsock.receive iter true) := by
  unfold LinuxUser.Syscalls.Socket.Vsock.receive
  repeat' first | with_reducible apply ends_waitFor | base_walk

theorem ends_send (isInit : tid = pid1)
    (solo : ∀ id t, g.task? id = some t → t.process = task.process → id = tid) (iter : SocketTransfer) :
    Ends g tid task entry (running tid entry) (LinuxUser.Syscalls.Socket.Vsock.send iter) := by
  unfold LinuxUser.Syscalls.Socket.Vsock.send
  repeat' first | with_reducible apply ends_waitFor | with_reducible apply ends_brokenPipe | base_walk

theorem ends_resumeTransfer (isInit : tid = pid1)
    (solo : ∀ id t, g.task? id = some t → t.process = task.process → id = tid) (iter : SocketTransfer)
    (sending interrupt : Bool) :
    Ends g tid task entry (running tid entry) (LinuxUser.Syscalls.Socket.Vsock.resumeTransfer iter sending interrupt) := by
  unfold LinuxUser.Syscalls.Socket.Vsock.resumeTransfer
  repeat' first | with_reducible apply ends_send | with_reducible apply ends_receive | base_walk

set_option maxHeartbeats 1400000 in
/-- The chosen body of a VSOCK transfer wait of PID 1. -/
theorem ends_chosen_vsock (isInit : tid = pid1)
    (solo : ∀ id t, g.task? id = some t → t.process = task.process → id = tid)
    {wait : Wait} {body : SysM Outcome} (pick : Resume.ChosenBody tid task entry wait body)
    (sock : (∃ it, wait = .socket (.vsock (.send it))) ∨ (∃ it, wait = .socket (.vsock (.receive it)))) :
    Ends g tid task entry (running tid entry) body := by
  rcases sock with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases pick <;> rename_i eq <;> cases eq <;>
    exact ends_resumeTransfer isInit solo _ _ _

end
end BodyWalk
end ProvableZdr.Gate.Proof.Sub.IoRetry
