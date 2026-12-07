import ProvableZdr.Gate.Proof.Sub.CatalogFrames.Pipes
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRelease
import ProvableZdr.Gate.Contracts.Sink.Close
import LinuxUserProofs.VM.SyscallCommon

/-! # One pipe across a PID-1 handler

`SinkSub sink k u`: the pipe `sink` of `u` is that of `k`, or `u` has dropped it. It is a preorder;
a handler that keeps the pipe table (`PipesEq`) or keeps a part of it (`SinkRelease.PipesSub`)
keeps it. `close` keeps a part of the pipe table (`close_sub`): it erases a descriptor and releases
its description. -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SinkWalk
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers
open ProvableZdr.Gate.Proof.Sub.CatalogFrames
open SinkRelease (PipesSub)

/-- The pipe `sink` is kept or dropped. -/
def SinkSub (sink : PipeId) (k u : KernelData) : Prop := u.pipe? sink = k.pipe? sink ∨ u.pipe? sink = none

namespace SinkSub
variable {sink : PipeId}

theorem refl (k : KernelData) : SinkSub sink k k := .inl rfl

theorem trans {a b c : KernelData} (ab : SinkSub sink a b) (bc : SinkSub sink b c) : SinkSub sink a c := by
  unfold SinkSub at *
  rcases bc with bc | bc
  · rw [bc]; exact ab
  · exact .inr bc

instance : Pre (SinkSub sink) := ⟨refl, trans⟩

theorem of_eq {k u : KernelData} (same : PipesEq k u) : SinkSub sink k u := by
  left; unfold KernelData.pipe?; rw [same]

theorem of_sub {k u : KernelData} (sub : PipesSub k u) : SinkSub sink k u := by
  unfold SinkSub
  cases h : u.pipe? sink with
  | none => exact .inr rfl
  | some p => exact .inl (sub sink p h).symm

end SinkSub

namespace CloseCopy
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM
open LinuxUserPrelude ProvableZdr.Spec.Gate ProvableZdr.Gate.Proof ProvableZdr.Gate.Contracts.Sink

/- Copy of `Contracts.Sink.close_handler_cases` (`Contracts/Sink/CloseReply.lean`), whose module
imports `Machine.Invariant`; the copy keeps this walk below the history induction. -/
/-- Invert a successful scalar close, including EBADF for a missing descriptor
or dangling open-file ID. The checked release may also notify epoll waiters. -/
theorem close_handler_cases {ctx after : Context} (args : Close.Arguments) {value : BitVec 64}
    {R : KernelData → Prop} (unchanged : R ctx.kernel)
    (finish : ∀ table entry file, ctx.kernel.currentFileTable? = some table →
      ∀ (fd : table.descriptors.get? args.descriptor.toNat = some entry)
        (hf : ctx.kernel.openFiles.openFiles.get? entry.openFileId = some file) task effect notes,
      Close.effectE ctx.kernel task ⟨_,entry,file,fd,hf⟩ .complete = .ok (effect,notes) →
      ∃ next, effect = .returning 0 next ∧ R next)
    (done_ : (Close.execute args).run ctx = .ok (value,after)) : R after.kernel := by
  rw [Close.execute_eq] at done_
  cases ht : ctx.kernel.currentFileTable? with
  | none => simp [Close.executeE, getFileTable, StateT.run_bind, StateT.run_get, ht] at done_; cases done_
  | some table =>
    simp only [Close.executeE, getFileTable, StateT.run_bind, StateT.run_get, pure_bind, ht, StateT.run_pure] at done_
    cases fd : table.descriptors.get? args.descriptor.toNat with
    | none =>
      simp only [descriptorContext_run_none _ _ _ _ fd, pure_bind] at done_
      cases done_; exact unchanged
    | some entry =>
      cases hf : ctx.kernel.openFiles.openFiles.get? entry.openFileId with
      | none =>
        simp only [descriptorContext_run_dangling _ _ _ _ _ fd hf, pure_bind] at done_
        cases done_; exact unchanged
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
                obtain ⟨next, rfl, kept⟩ := finish table entry file ht fd hf task _ _ release
                simp only [liftM, monadLift, MonadLift.monadLift, StateT.lift, bind, StateT.bind,
                  StateT.run, Except.bind, d] at release done_
                simp [release, applyEffect, setKernel, modify, modifyGet, MonadStateOf.modifyGet,
                  StateT.modifyGet, bind, StateT.bind, pure, StateT.pure, Except.pure,
                  Except.bind] at done_
                obtain ⟨_, rfl⟩ := done_
                exact kept

end CloseCopy

/-- `close` keeps a part of the pipe table: it erases one descriptor and releases its
description. -/
theorem close_sub (args : Files.Close.Arguments) {ctx after : Context} {value : BitVec 64}
    (done_ : (Files.Close.execute args).run ctx = .ok (value, after)) : PipesSub ctx.kernel after.kernel := by
  apply CloseCopy.close_handler_cases args (R := fun u => PipesSub ctx.kernel u) (PipesSub.refl _) _ done_
  intro table entry file _ fd hf task effect notes accepted
  let closed := ctx.kernel.modifyFileTable task.fileTable (·.erase args.descriptor.toNat)
  obtain ⟨next, rfl, freed⟩ := Files.Close.effectE_ok accepted
  exact ⟨next, rfl, (PipesSub.of_eq (k := ctx.kernel) (u := closed) rfl).trans
    (SinkRelease.releaseOpenFileChecked freed)⟩

end ProvableZdr.Gate.Proof.Sub.KfFields.SinkWalk
