import ProvableZdr.Gate.Proof.Sub.MTruncate.NoTruncate

/-! The physical form of the reap order at PID 1's truncating open.

`wait4` reaps a zombie child before it copies out the status word, and the environment may fail
that copy (`writeUserScalar` takes a `.error EFAULT` answer). So a truncating open can follow a
real reap while `outstandingChild` still names the child. What does hold is that the child named
at the truncating open no longer exists afterwards (`TruncateGone`). `Sub/MTruncate/Source.lean`
derives it from an earlier failed wait and `ChildLifetime.gone`. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open Launch

/-- Once PID 1 completes its truncating open, the child that was outstanding at that open has no
task at the endpoint `j`. -/
def TruncateGone (h : List Edge) (j : KernelState) : Prop :=
  ∀ k e answers c tid, h[k]? = some e → e.decision = .reply answers → e.call = some c →
    c.tid = pid1 → c.nr = 2 → c.args.arg2 = 0x80201 → outstandingChild (h.take k) = some tid →
    j.external.task? tid = none

private theorem childAfter_noFork (o : Option Tid) (x : Edge)
    (safe : ∀ c n, x.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False) :
    childAfter o x = o ∨ childAfter o x = none := by
  unfold childAfter
  cases got : x.call with
  | none => exact .inl rfl
  | some c =>
    by_cases parent : c.tid = pid1
    · simp only [parent, ne_eq, not_true_eq_false, ite_false]
      split
      · rename_i n fork result
        exact (safe c n got parent fork result).elim
      · split
        · split
          · exact .inr rfl
          · exact .inl rfl
        · exact .inr rfl
      · exact .inl rfl
    · exact .inl (by simp [parent])

/-- A history segment with no completed PID-1 fork keeps or clears the outstanding child. -/
theorem fold_noFork (xs : List Edge) (o : Option Tid)
    (safe : ∀ x ∈ xs, ∀ c n, x.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False) :
    xs.foldl childAfter o = o ∨ xs.foldl childAfter o = none := by
  induction xs generalizing o with
  | nil => exact .inl rfl
  | cons x xs ih =>
    rw [List.foldl_cons]
    rcases childAfter_noFork o x (safe x List.mem_cons_self) with same | gone
    · rw [same]; exact ih o (fun y hy => safe y (List.mem_cons_of_mem _ hy))
    · rw [gone]
      rcases ih none (fun y hy => safe y (List.mem_cons_of_mem _ hy)) with r | r <;> exact .inr r

/-- The child outstanding at the end of a history that contains a completed PID-1 truncating open
was already outstanding at that open. -/
theorem outstanding_at_truncate {h : List Edge} {s : KernelState} {w : Cursor} {k : Nat} {e : Edge}
    {c : Call} {tid : Tid}
    (inv : Invariant installed h s w)
    (at_ : h[k]? = some e) (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 2)
    (flags : c.args.arg2 = 0x80201) (answers : List Syscalls.Answer) (reply : e.decision = .reply answers)
    (child : outstandingChild h = some tid) :
    outstandingChild (h.take k) = some tid := by
  have later := truncate_no_later_fork inv at_ call pid nr flags answers reply
  have split : outstandingChild h = (h.drop k).foldl childAfter (outstandingChild (h.take k)) := by
    unfold outstandingChild
    rw [← List.foldl_append, List.take_append_drop]
  rw [split] at child
  rcases fold_noFork (h.drop k) (outstandingChild (h.take k)) later with same | gone
  · rw [same] at child; exact child
  · rw [gone] at child; cases child

/-- The fact `Sub.KfFields.file7_end_or_archived_truncate` needs, in physical form: while the
recorded child is outstanding and still has a task at the endpoint, its archived-truncate
disjunct is empty. -/
theorem no_archived_truncate {h : List Edge} {j : KernelState} {w : Cursor} {q : Attempt}
    {run : ChildRun} {weights : ByteArray}
    (inv : Invariant installed h j w) (gone : TruncateGone h j)
    (child : outstandingChild h = some run.tid) (alive : (j.external.task? run.tid).isSome = true) :
    ¬ ∃ e ∈ h.drop (projectionExecIndex (history h) q run.tid + 1), ∃ answers c,
      e.decision = .reply answers ∧ e.call = some c ∧ c.tid = pid1 ∧ c.nr = 2 ∧
      c.args.arg2 = 0x80201 ∧ memory e.before pid1 c.args.arg1.toNat 3 = some ("/m".toUTF8.push 0) ∧
      (fileEndFacts e.before.external 7).2 = some weights.toList.length ∧
      (fileEndFacts e.before.external 7).2 ≠ (fileEndFacts e.after.external 7).2 := by
  rintro ⟨e,member,answers,c,reply,call,pid,nr,flags,-⟩
  obtain ⟨k,at_⟩ := List.getElem?_of_mem (List.mem_of_mem_drop member)
  have before := outstanding_at_truncate inv at_ call pid nr flags answers reply child
  have absent := gone k e answers c run.tid at_ reply call pid nr flags before
  rw [absent] at alive
  cases alive

end ProvableZdr.Gate.Proof.Sub.MTruncate
