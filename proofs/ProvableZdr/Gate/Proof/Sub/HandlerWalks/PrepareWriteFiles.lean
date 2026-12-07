import ProvableZdr.Gate.Proof.Machine.ChildTransfers
import ProvableZdr.Gate.Proof.Files.WriteActions
import ProvableZdr.Gate.Proof.ReplyCatalogBlockEntry
import ProvableZdr.Gate.Contracts.Reply.PipeWriteEvents
import ProvableZdr.Gate.Contracts.Reply.PipeWrite

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Walk
open ProvableZdr.Gate.Proof.Files.WriteActions

private abbrev SameFiles (fs : FileSystem) {α : Type} (op : SysM α) :=
  KernelKeeps (fun k => k.fileSystem = fs) op

private theorem files_loop {fs α β} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, SameFiles fs (f x a)) : SameFiles fs (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact KernelKeeps.ret (base := fun k => k.fileSystem = fs) _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply KernelKeeps.seq (base := fun k => k.fileSystem = fs) (each x z)
    rintro (_ | _) <;> first | exact KernelKeeps.ret (base := fun k => k.fileSystem = fs) _ | exact ih _

private theorem fs_modify {fs : FileSystem} (f : KernelData → KernelData)
    (kept : ∀ k, (f k).fileSystem = k.fileSystem) : SameFiles fs (modifyKernel f) := by
  rintro ctx _ _ pre ⟨⟩
  exact (kept ctx.kernel).trans pre

private theorem fs_discard {fs : FileSystem} : SameFiles fs (discard readAnswer) := by
  rintro ⟨_,answers,_,_,_⟩ _ _ pre ran
  cases answers <;> cases ran
  exact pre

local macro "fs_step" : tactic =>
  `(tactic| (try dsimp only) <;> first
    | with_reducible exact KernelKeeps.getState
    | with_reducible exact KernelKeeps.answer
    | with_reducible exact fs_discard
    | with_reducible apply KernelKeeps.ret
    | with_reducible apply KernelKeeps.stop
    | with_reducible apply KernelKeeps.task
    | with_reducible apply KernelKeeps.current
    | with_reducible apply KernelKeeps.access
    | (with_reducible apply fs_modify; intro; rfl)
    | with_reducible refine files_loop _ _ _ (fun _ _ => ?_)
    | with_reducible apply KernelKeeps.branch
    | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
    | split)
local macro "pipe_unfold " n:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe n.getId.eraseMacroScopes)))

local macro "pipe_unfold_at " n:ident h:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe n.getId.eraseMacroScopes)) at $h:ident)

private theorem buffers_fs {fs : FileSystem} (bs n f) : SameFiles fs (LinuxUser.Syscalls.Files.readBuffers bs n f) := by
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first | fs_step | (intro c last v pre ran; rw [Reads.space ran]; exact pre)

private theorem notify_fs {fs : FileSystem} (id first) : SameFiles fs
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  pipe_unfold LinuxUser.Syscalls.Pipe.notifyAfterWrite
  pipe_unfold LinuxUser.Syscalls.Pipe.notifyReaders
  pipe_unfold LinuxUser.Syscalls.Pipe.notifyWriters
  repeat' first | fs_step | (rintro ctx _ _ pre ⟨⟩; exact pre)

private theorem block_fs {fs : FileSystem} (wait) : SameFiles fs (block wait) := by
  intro c last v pre ran
  obtain ⟨_,_,_,_,_,_,_,kernel⟩ := Contracts.Attempt.block_run_frame ran
  rw [kernel]
  exact pre

private theorem choice_fs {fs : FileSystem} (n) : SameFiles fs (Pipe.WriteChoice.read n) := by
  unfold Pipe.WriteChoice.read peekAnswers
  repeat' first | fs_step | (rintro _ _ _ pre ⟨⟩; exact pre)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 800000 in
private theorem write_pass_fs {ctx last : Context} {v} (file opened id bs count written first)
    (rd : ctx.kernel.pipeHasReader id = true) (ran :
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) file opened id bs count written first).run ctx =
        .ok (v,last)) : last.kernel.fileSystem = ctx.kernel.fileSystem := by
  rw [Contracts.Reply.pipe_write_pass_def] at ran
  obtain ⟨_,mid,look,rest⟩ := Contracts.Attempt.run_bind_ok ran
  have same : mid = ctx := by
    pipe_unfold_at LinuxUser.Syscalls.Pipe.pipeOf look
    have actual := Transfers.run_get_bind look
    split at actual <;> cases actual
    rfl
  subst mid
  have tail := Transfers.run_get_bind rest
  rw [ite_eq_right (by simp [rd])] at tail
  have use {op : SysM Outcome} (actual : op.run ctx = .ok (v,last))
      (keeps : SameFiles ctx.kernel.fileSystem op) : last.kernel.fileSystem = ctx.kernel.fileSystem :=
    keeps rfl actual
  apply use tail
  repeat' first
    | with_reducible apply buffers_fs
    | with_reducible apply notify_fs
    | with_reducible apply block_fs
    | with_reducible apply choice_fs
    | pipe_unfold LinuxUser.Syscalls.Pipe.notifyReaders
    | pipe_unfold LinuxUser.Syscalls.Pipe.setPipe
    | fs_step
    | (rintro _ _ _ pre ⟨⟩; exact pre)

theorem pipe_write_files {ctx last : Context} {file opened id addr count v}
    (rd : ctx.kernel.pipeHasReader id = true) (ran : (Pipe.write file opened id addr count).run ctx = .ok (v,last)) :
    last.kernel.fileSystem = ctx.kernel.fileSystem := by
  unfold Pipe.write at ran
  dsimp only at ran
  split at ran
  · cases ran
    rfl
  · exact write_pass_fs _ _ _ _ _ _ _ rd ran

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
