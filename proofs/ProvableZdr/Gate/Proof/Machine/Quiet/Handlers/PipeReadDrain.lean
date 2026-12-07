import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferFrame
import LinuxUserProofs.Musl.WrapperCompose

namespace ProvableZdr.Gate.Proof.Quiet.Handlers.PipeReadDrain
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Sub.KfFields Sub.CatalogFrames

/-- A read that changes a pipe reports a positive, signed-representable count and keeps the task rows. -/
structure Taken (k u : KernelData) (out : Outcome) : Prop where
  count : ∃ n : Nat, 0 < n ∧ n < 2^63 ∧ out = .returns (BitVec.ofNat 64 n)
  tasks : u.tasks = k.tasks

abbrev Changed (id : PipeId) (k u : KernelData) := pbytes u id ≠ pbytes k id

set_option quotPrecheck false
local notation "ReadPass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass
local notation "ReadIterator" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator

private theorem pass {sink : PipeId} (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (bufs : List UserBuffer) (n : Nat) (first : Bool) {ctx last : Context} {out : Outcome}
    (bound : n ≤ Files.maxRwCount) (ran : (ReadPass file opened id bufs n first).run ctx = .ok (out,last))
    (changed : Changed sink ctx.kernel last.kernel) : id = sink ∧ Taken ctx.kernel last.kernel out := by
  obtain ⟨other, shape⟩ := SinkRWPipe.readPass_sink sink file opened id bufs n first ran
  have here : id = sink := Classical.byContradiction fun ne =>
    changed (SinkRead.bytesOf_of_pipe (other (Ne.symm ne)))
  rcases shape with keep | ⟨⟨m, pos, le, val⟩, tasks⟩
  · exact (changed (here ▸ keep)).elim
  · exact ⟨here, ⟨m, pos, Nat.lt_of_le_of_lt (Nat.le_trans le bound) (by decide), val⟩, tasks⟩

private theorem iterator {sink : PipeId} (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (bufs : List UserBuffer) (n : Nat) {ctx last : Context} {out : Outcome}
    (bound : n ≤ Files.maxRwCount) (ran : (ReadIterator file opened id bufs n).run ctx = .ok (out,last))
    (changed : Changed sink ctx.kernel last.kernel) : id = sink ∧ Taken ctx.kernel last.kernel out := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  intro ran
  split at ran
  · cases ran; exact (changed rfl).elim
  · obtain ⟨_, _, lookup, rest⟩ := Walk.run_bind_ok ran
    obtain ⟨rfl, _⟩ := SinkRead.pipeOf_run lookup
    have run := Transfers.run_get_bind rest
    split at run
    · cases run; exact (changed rfl).elim
    · exact pass _ _ _ _ _ _ bound run changed

theorem scalar {sink : PipeId} (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (addr count : BitVec 64) {ctx last : Context} {out : Outcome}
    (ran : (Pipe.read file opened id addr count).run ctx = .ok (out,last))
    (changed : Changed sink ctx.kernel last.kernel) : id = sink ∧ Taken ctx.kernel last.kernel out :=
  iterator _ _ _ _ _ (Nat.min_le_right ..) ran changed

private theorem imported_bound {ctx last : Context} {address count iter}
    (ran : (Files.importUserIovecs address count).run ctx = .ok (.imported iter,last)) :
    iter.request ≤ Files.maxRwCount := by
  unfold Files.importUserIovecs at ran
  split at ran <;> first | (cases ran; done) | skip
  split at ran <;> first | (cases ran; done) | skip
  obtain ⟨allocation, c, _, tail⟩ := Walk.run_bind_ok ran
  cases allocation <;> first | (cases tail; done) | skip
  obtain ⟨copied, mid, _, one⟩ := Walk.run_bind_ok tail
  cases copied <;> first | (cases one; done) | skip
  dsimp only at one
  split at one <;> first | (cases one; done) | skip
  rename_i vec ok
  split at one <;> first | (cases one; done) | skip
  cases one
  exact ((privconst% LinuxUserProofs.Musl.WrapperCompose LinuxUserProofs.Musl.import_clamped) ok).2

theorem vector {sink : PipeId} (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (addr : BitVec 64) (count : BitVec 32) {ctx last : Context} {out : Outcome}
    (ran : (Pipe.vector file opened id addr count false).run ctx = .ok (out,last))
    (changed : Changed sink ctx.kernel last.kernel) : id = sink ∧ Taken ctx.kernel last.kernel out := by
  unfold Pipe.vector at ran
  obtain ⟨choice, mid, get, rest⟩ := Walk.run_bind_ok ran
  have equal := ProvableZdr.Gate.Proof.Walk.Reads.importIovecs addr count.toNat get
  rw [← equal] at changed ⊢
  cases choice with
  | failed _ | empty => cases rest; exact (changed rfl).elim
  | imported iter => exact iterator _ _ _ _ _ (imported_bound get) rest changed

theorem resume {sink : PipeId} (file : OpenFileId) (bufs : List UserBuffer) (n : Nat)
    {ctx last : Context} {out : Outcome} (bound : n ≤ Files.maxRwCount)
    (ran : (Pipe.resumeRead file bufs n).run ctx = .ok (out,last))
    (changed : Changed sink ctx.kernel last.kernel) :
    ∃ opened, ctx.kernel.openFiles.openFiles.get? file = some opened ∧ opened.target = .pipe sink ∧
      Taken ctx.kernel last.kernel out := by
  obtain ⟨opened, id, found, target, body⟩ := SinkResumeRead.getPipe_bind ran
  obtain ⟨rfl, take⟩ := pass _ _ _ _ _ _ bound body changed
  exact ⟨opened, found, target, take⟩

end ProvableZdr.Gate.Proof.Quiet.Handlers.PipeReadDrain
