import ProvableZdr.Gate.Proof.Files.SocketRelease
import LinuxUserProofs.VM.SyscallCommon

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM

private theorem close_effect_release {k t tab fd effect es}
    (ran : Close.effectE k t (table := tab) fd .complete = .ok (effect,es)) :
    ∃ next, effect = .returning 0 next ∧
      (k.modifyFileTable t.fileTable (·.erase fd.descriptor)).releaseOpenFileCheckedE
        fd.entry.openFileId = .ok (next,es) := by
  unfold Close.effectE at ran
  dsimp only at ran
  cases released : (k.modifyFileTable t.fileTable (·.erase fd.descriptor)).releaseOpenFileCheckedE fd.entry.openFileId with
  | error err => rw [released] at ran; contradiction
  | ok pair =>
    obtain ⟨next,out⟩ := pair
    rw [released] at ran
    cases ran
    exact ⟨_,rfl,rfl⟩

/-- The close handler either leaves the kernel alone or drops the selected
descriptor and runs the kernel's checked OFD release. -/
theorem close_run_selected {ctx after : Context} (args : Close.Arguments) {value}
    (done_ : (Close.execute args).run ctx = .ok (value,after)) :
    after.kernel = ctx.kernel ∨ ∃ caller file events, ctx.kernel.currentTask? = some caller ∧
      (ctx.kernel.modifyFileTable caller.fileTable (·.erase args.descriptor.toNat)).releaseOpenFileCheckedE file =
        .ok (after.kernel,events) := by
  cases ht : ctx.kernel.currentFileTable? with
  | none => simp [Close.execute_eq, Close.executeE, getFileTable, StateT.run_bind, StateT.run_get, ht] at done_; cases done_
  | some table =>
    simp only [Close.execute_eq, Close.executeE, getFileTable, StateT.run_bind, StateT.run_get, pure_bind, ht, StateT.run_pure] at done_
    cases fd : table.descriptors.get? args.descriptor.toNat with
    | none =>
      simp only [descriptorContext_run_none _ _ _ _ fd, pure_bind] at done_
      cases done_; exact .inl rfl
    | some entry =>
      cases hf : ctx.kernel.openFiles.openFiles.get? entry.openFileId with
      | none =>
        simp only [descriptorContext_run_dangling _ _ _ _ _ fd hf, pure_bind] at done_
        cases done_; exact .inl rfl
      | some file =>
        let d : DescriptorContext ctx.kernel table := ⟨_,entry,file,fd,hf⟩
        simp only [descriptorContext_run _ _ _ _ _ _ fd hf, pure_bind, getCurrentTask,
          StateT.run_bind, StateT.run_get] at done_
        cases taskAt : ctx.kernel.currentTask? with
        | none => simp only [taskAt] at done_; cases done_
        | some task =>
          simp only [taskAt, StateT.run_pure, pure_bind] at done_
          split at done_
          · cases done_
          · rw [StateT.run_bind] at done_
            cases read : Close.Choice.read.run ctx with
            | error stop => rw [read] at done_; cases done_
            | ok pair =>
              obtain ⟨choice,mid⟩ := pair
              cases choice
              rw [read] at done_
              cases release : Close.effectE ctx.kernel task d .complete with
              | error stop =>
                simp [liftM, monadLift, MonadLift.monadLift, StateT.lift, bind, StateT.bind,
                  StateT.run, Except.bind, d, release] at done_
              | ok result =>
                obtain ⟨effect,notes⟩ := result
                obtain ⟨next,rfl,released⟩ := close_effect_release release
                simp only [liftM, monadLift, MonadLift.monadLift, StateT.lift, bind, StateT.bind,
                  StateT.run, Except.bind, d] at release done_
                simp [release, applyEffect, setKernel, modify, modifyGet, MonadStateOf.modifyGet,
                  StateT.modifyGet, bind, StateT.bind, pure, StateT.pure, Except.pure,
                  Except.bind] at done_
                obtain ⟨_, rfl⟩ := done_
                exact .inr ⟨task, _, _, rfl, released⟩

theorem close_run_release {ctx after : Context} (args : Close.Arguments) {value}
    (done_ : (Close.execute args).run ctx = .ok (value,after)) :
    after.kernel = ctx.kernel ∨ ∃ table descriptor file events,
      (ctx.kernel.modifyFileTable table (·.erase descriptor)).releaseOpenFileCheckedE file =
        .ok (after.kernel,events) := by
  rcases close_run_selected args done_ with same | ⟨_, _, _, _, released⟩
  · exact .inl same
  · exact .inr ⟨_, _, _, _, released⟩

/-- Full syscall 3 dispatch for either PID. A close can remove a VSOCK socket
and emit a close event. Every socket still present at an ID is the old record. -/
theorem close_dispatch_survivors {k raw answers cpu r} (prior : OnlyVsockSockets k)
    (ran : Syscalls.execute k 3 raw answers cpu = .ok r) : SocketSurvivors k r.kernel := by
  have which : catalog.lookup 3 = some (Handler.returning fun raw =>
    Close.execute (Close.Arguments.decode raw)) := rfl
  obtain ⟨v,last,body,_,socketEq,_,_⟩ := dispatch_effect which ran
  have kept : SocketSurvivors k last.kernel := by
    obtain same | ⟨table,descriptor,file,events,released⟩ := close_run_release _ body
    · rw [same]; exact .refl _
    · exact release_open_survivors (k := k.modifyFileTable table (·.erase descriptor)) prior released
  intro id sock found
  exact kept id sock (by simpa only [KernelData.socket?,socketEq] using found)

end ProvableZdr.Gate.Proof.Files
