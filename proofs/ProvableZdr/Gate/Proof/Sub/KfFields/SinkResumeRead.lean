import ProvableZdr.Gate.Proof.Sub.KfFields.SinkDispatch
import ProvableZdr.Gate.Proof.Machine.ChildTransfers

/-! # The sink across the steps of a blocked pipe call

A blocked pipe call's step first finds the pipe end its wait holds (`getPipe_bind`): an open
description on a pipe. A retried read (`readPass`) keeps the sink's bytes, or consumes from a
nonempty pipe and returns a positive count (`readPass_keep`); the read's interrupt step keeps the
pipe table (`interruptRead_pipes`). A positive count below `2^63` is no restart code
(`restart_none`) and reads as a nonnegative integer (`toInt_nonneg`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SinkResumeRead
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk
open ProvableZdr.Gate.Proof.Sub.CatalogFrames
open SinkDispatch (KeepB)
open SinkRead (bytesOf from_run)

set_option maxRecDepth 8000

set_option quotPrecheck false
local notation "GetPipe" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe
local notation "ReadPass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass

theorem getPipe_run {file : OpenFileId} {ctx mid : Context} {opened : OpenFile} {id : PipeId}
    (ran : (GetPipe file).run ctx = .ok ((opened, id), mid)) :
    mid = ctx ∧ ctx.kernel.openFiles.openFiles.get? file = some opened ∧ opened.target = .pipe id := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  intro ran
  have tail := ProvableZdr.Gate.Proof.Transfers.run_get_bind ran
  clear ran
  try dsimp only at tail
  split at tail
  · rename_i held present
    split at tail
    · rename_i pipe tested
      cases tail
      refine ⟨rfl, present, ?_⟩
      cases target : opened.target <;> simp [OpenTarget.testPipe, target] at tested
      rw [tested]
    · cases tail
    · cases tail
  · cases tail

/-- A step that starts by finding its pipe end. -/
theorem getPipe_bind {α : Type} {file : OpenFileId} {f : OpenFile × PipeId → SysM α} {ctx last : Context}
    {v : α} (ran : (GetPipe file >>= f).run ctx = .ok (v, last)) :
    ∃ opened id, ctx.kernel.openFiles.openFiles.get? file = some opened ∧ opened.target = .pipe id ∧
      (f (opened, id)).run ctx = .ok (v, last) := by
  obtain ⟨⟨opened, id⟩, mid, got, rest⟩ := run_bind_ok ran
  obtain ⟨same, openedAt, target⟩ := getPipe_run got
  rw [same] at rest
  exact ⟨opened, id, openedAt, target, rest⟩

set_option maxHeartbeats 4000000 in
/-- `readPass` keeps the sink's bytes, or reads a nonempty pipe and returns a positive count. -/
theorem readPass_keep (sink : PipeId) (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffers : List UserBuffer) (count : Nat) (first : Bool) {ctx last : Context} {out : Syscalls.Outcome}
    (ran : (ReadPass file opened id buffers count first).run ctx = .ok (out, last)) :
    KeepB sink ctx.kernel last.kernel ∨
      ((∃ n : Nat, 0 < n ∧ n ≤ count ∧ out = .returns (BitVec.ofNat 64 n)) ∧
        ∃ q, ctx.kernel.pipe? id = some q ∧ q.isEmpty = false) := by
  have bytes := SinkRead.readPass_bytes file opened id buffers count first ran
  -- lean-x86: the counted copy is three steps; walk the pass in its old shape.
  rw [LinuxLemmas.PipeRead.readPass_eq] at ran
  unfold LinuxLemmas.PipeRead.oldReadPass at ran
  obtain ⟨pipe, mid, got, rest⟩ := run_bind_ok ran
  obtain ⟨same, found⟩ := SinkRead.pipeOf_run got
  rw [same] at rest
  split at rest
  · left
    exact KeepB.of_eq (from_run (R := PipesEq) (by repeat' hwalk) rest)
  · rename_i nonempty
    obtain ⟨copied, sc, scat, rest⟩ := run_bind_ok rest
    have pe := from_run (R := PipesEq) (by repeat' hwalk) scat
    obtain ⟨_, c1, setp, rest⟩ := run_bind_ok rest
    have c1k := SinkRead.setPipe_run setp
    have pe2 := from_run (R := PipesEq) (by repeat' hwalk) rest
    by_cases hs : sink = id
    · subst hs
      rcases bytes with b | b
      · exact .inl (KeepB.of_bytes b)
      · exact .inr ⟨b, pipe, found, by simpa using nonempty⟩
    · left
      have h1 : last.kernel.pipe? sink = c1.kernel.pipe? sink := by
        unfold KernelData.pipe?; rw [pe2]
      have h2 : ctx.kernel.pipe? sink = sc.kernel.pipe? sink := by
        unfold KernelData.pipe?; rw [pe]
      have lastPipe : last.kernel.pipe? sink = ctx.kernel.pipe? sink := by
        rw [h1, h2, c1k]
        simp [KernelData.pipe?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, Ne.symm hs]
      exact .inl (SinkRead.bytesOf_of_pipe lastPipe)

set_option maxHeartbeats 4000000 in
/-- The interrupt step of a blocked pipe read keeps the pipe table. -/
theorem interruptRead_pipes {file : OpenFileId} {ctx last : Context} {out : Syscalls.Outcome}
    (ran : (Pipe.interruptRead file).run ctx = .ok (out, last)) : PipesEq ctx.kernel last.kernel := by
  unfold Pipe.interruptRead at ran
  obtain ⟨opened, id, _, _, rest⟩ := getPipe_bind ran
  try dsimp only at rest
  obtain ⟨p, m2, po, rest⟩ := run_bind_ok rest
  obtain ⟨e2, _⟩ := SinkRead.pipeOf_run po
  rw [e2] at rest
  exact from_run (R := PipesEq) (by repeat' hwalk) rest

/-! ## Values -/

theorem toInt_nonneg {n : Nat} (lt : n < 2^63) : 0 ≤ (BitVec.ofNat 64 n).toInt := by
  have e : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans lt (by decide))]
  have two : (2:Nat)^64 = 2 * 2^63 := by decide
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [e]; omega), e]
  exact Int.natCast_nonneg n

/-- A raw syscall error reads as a negative integer (`MTruncate.errno_toInt_neg`). -/
theorem errno_toInt_neg (e : Errno) : e.result.toInt < 0 := by
  obtain ⟨v, h1, h2⟩ := e
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [Errno.result, BitVec.toNat_ofInt]
  have m : (-Int.ofNat v) % ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) - v := by
    simp only [Int.ofNat_eq_natCast, Int.natCast_pow]
    omega
  split <;> omega

theorem restart_none {n : Nat} (lt : n < 2^63) : Errno.restartCode? (BitVec.ofNat 64 n) = none := by
  have ne : ∀ e : Errno, e.result ≠ BitVec.ofNat 64 n := by
    intro e eq
    have neg := errno_toInt_neg e
    rw [eq] at neg
    have := toInt_nonneg lt
    omega
  unfold Errno.restartCode?
  rw [List.find?_eq_none]
  intro e _
  simpa using ne e

end ProvableZdr.Gate.Proof.Sub.KfFields.SinkResumeRead
