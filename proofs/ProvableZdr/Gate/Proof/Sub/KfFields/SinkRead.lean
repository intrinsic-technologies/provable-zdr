import ProvableZdr.Gate.Proof.Sub.CatalogFrames.Pipes
import ProvableZdr.Gate.LinuxLemmas.PipeRead
import ProvableZdr.Gate.Contracts.Sink.Queue

/-! # A read of a pipe drains it only with a positive return

`readPass` on pipe `id` either leaves the bytes queued on `id` as they were, or consumes `n > 0` of
them and returns `n` (`readPass_bytes`): a read of an empty pipe returns 0 or blocks, a copy that
faults at once returns `EFAULT` and consumes nothing. -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SinkRead
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk
open ProvableZdr.Gate.Proof.Sub.CatalogFrames

set_option maxRecDepth 8000

/-- The bytes queued on pipe `id` (`Llama2c.pipeBytes` on the kernel data). -/
def bytesOf (k : KernelData) (id : PipeId) : List UInt8 :=
  ((k.pipe? id).map fun p => p.buffers.flatMap (·.bytes)).getD []

theorem bytesOf_of_pipe {k u : KernelData} {id : PipeId} (same : u.pipe? id = k.pipe? id) :
    bytesOf u id = bytesOf k id := by
  unfold bytesOf; rw [same]

theorem bytesOf_of_pipes {k u : KernelData} {id : PipeId} (same : PipesEq k u) :
    bytesOf u id = bytesOf k id := by
  unfold bytesOf KernelData.pipe?; rw [same]

/-- Consuming nothing keeps the queued bytes. -/
theorem consume_zero (p : LinuxUser.Pipe) :
    (p.consume 0).buffers.flatMap (·.bytes) = p.buffers.flatMap (·.bytes) := by
  unfold LinuxUser.Pipe.consume
  dsimp only
  generalize p.buffers = bs
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold LinuxUser.Pipe.consume.go
    by_cases empty : b.bytes.length ≤ 0
    · have : b.bytes = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp only [empty, ite_true, Nat.zero_sub]
      rw [ih]; simp [this]
    · simp only [empty, ite_false, List.drop_zero, Nat.add_zero, List.flatMap_cons]

/-- A walk's frame from its own start. -/
theorem from_run {R : KernelData → KernelData → Prop} [Pre R] {α : Type} {op : SysM α}
    {ctx last : Context} {v : α} (h : ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From R ctx.kernel op) (ran : op.run ctx = .ok (v, last)) :
    R ctx.kernel last.kernel :=
  h (Pre.refl _) ran

set_option quotPrecheck false
local notation "PipeOf" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf
local notation "SetPipe" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe
local notation "ReadPass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass

theorem pipeOf_run {id : PipeId} {ctx mid : Context} {p : LinuxUser.Pipe}
    (ran : (PipeOf id).run ctx = .ok (p, mid)) : mid = ctx ∧ ctx.kernel.pipe? id = some p := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  intro ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  split at ran <;> (cases ran; try exact ⟨rfl, by assumption⟩)

theorem setPipe_run {id : PipeId} {p : LinuxUser.Pipe} {ctx mid : Context} {v : Unit}
    (ran : (SetPipe id p).run ctx = .ok (v, mid)) :
    mid.kernel = {ctx.kernel with pipes := ctx.kernel.pipes.insert id p} := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.setPipe))))
  intro ran
  cases ran
  rfl

set_option maxHeartbeats 2000000 in
/-- `readPass` keeps the bytes of its pipe, or consumes `n > 0` of them and returns `n`. -/
theorem readPass_bytes (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count : Nat) (first : Bool) {ctx last : Context} {out : Outcome}
    (ran : (ReadPass file opened id buffers count first).run ctx = .ok (out, last)) :
    bytesOf last.kernel id = bytesOf ctx.kernel id ∨
      ∃ n : Nat, 0 < n ∧ n ≤ count ∧ out = .returns (BitVec.ofNat 64 n) := by
  rw [LinuxLemmas.PipeRead.readPass_eq] at ran
  unfold LinuxLemmas.PipeRead.oldReadPass at ran
  obtain ⟨pipe, mid, got, rest⟩ := run_bind_ok ran
  obtain ⟨rfl, found⟩ := pipeOf_run got
  split at rest
  · left
    exact bytesOf_of_pipes (from_run (R := PipesEq) (by repeat' hwalk) rest)
  · obtain ⟨copied, sc, scat, rest⟩ := run_bind_ok rest
    have pe := from_run (R := PipesEq) (by repeat' hwalk) scat
    obtain ⟨_, c1, setp, rest⟩ := run_bind_ok rest
    have c1k := setPipe_run setp
    have pe2 := from_run (R := PipesEq) (by repeat' hwalk) rest
    have outEq : out = .returns (if (pipe.consumedLength count copied == 0) = true then Errno.EFAULT.result
        else BitVec.ofNat 64 (pipe.consumedLength count copied)) := by
      dsimp only at rest
      split at rest
      · obtain ⟨_, c2, _, rest⟩ := run_bind_ok rest
        split at rest
        · obtain ⟨_, c3, _, rest⟩ := run_bind_ok rest
          cases rest; rfl
        · cases rest; rfl
      · split at rest
        · obtain ⟨_, c3, _, rest⟩ := run_bind_ok rest
          cases rest; rfl
        · cases rest; rfl
    have lastPipe : last.kernel.pipe? id = some (pipe.consume (pipe.consumedLength count copied)) := by
      unfold KernelData.pipe?
      rw [pe2, c1k]
      simp
    have bound := Contracts.Sink.consumedLength_bounds pipe count copied
    by_cases zero : pipe.consumedLength count copied = 0
    · left
      unfold bytesOf
      rw [lastPipe, found]
      simp only [Option.map_some, Option.getD_some, zero]
      exact consume_zero pipe
    · right
      refine ⟨_, Nat.pos_of_ne_zero zero, Nat.le_trans bound (Nat.min_le_left _ _), ?_⟩
      rw [outEq]
      simp [zero]

end ProvableZdr.Gate.Proof.Sub.KfFields.SinkRead
