import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.ReplyStatement
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseZero
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseMachine
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv

/-! # Carrying the DOC phase

`Carry h doc`: the session sent the DOC frame of `doc` at a prefix of `h`, and no PID-1 call
completed after it, so it still does (`quiet_stretch`). Quiet edges come from rows (no measured
SYSCALL on the spans: `row_quiet'`) and from legs (PID 1 shown on the callee body:
`quiet_of_selected`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser LinuxUser.Machine Sub.Kept
open Sub.SealSite (QuietEdge)

def Carry (h : List Edge) (doc : ByteArray) : Prop :=
  ∃ pre post, h = pre ++ post ∧ SendsDoc pre doc ∧ ∀ y ∈ post, QuietEdge y

theorem Carry.extend {h : List Edge} {doc : ByteArray} (c : Carry h doc) {more : List Edge}
    (q : ∀ y ∈ more, QuietEdge y) : Carry (h ++ more) doc := by
  obtain ⟨pre, post, eq, sends, quiet⟩ := c
  refine ⟨pre, post ++ more, by rw [eq, List.append_assoc], sends, fun y mem => ?_⟩
  rcases List.mem_append.mp mem with m | m
  · exact quiet y m
  · exact q y m

theorem Carry.sends {h : List Edge} {doc : ByteArray} (c : Carry h doc) : SendsDoc h doc := by
  obtain ⟨pre, post, rfl, ⟨next, phase⟩, quiet⟩ := c
  exact ⟨next, Sub.SealSite.quiet_stretch post phase quiet⟩

theorem Carry.of_eq {h h' : List Edge} {doc : ByteArray} (c : Carry h doc) (eq : h' = h) :
    Carry h' doc := eq ▸ c

/-- A shown PID 1 has no completing call. -/
theorem quiet_of_selected {y : Edge} (sel : Control.selected y.before) : QuietEdge y :=
  fun _ hc tid => absurd tid (Sub.SealSite.no_call_of_shown (Control.activeContext sel.1 sel.2) hc)

/-- No measured SYSCALL on a row's spans (the `off` check of `row_quiet'`). -/
abbrev NoSyscall (r : Row) : Prop :=
  Coverage.syscallRows.all (fun row =>
    !((r.live ++ r.anchors).any (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi)))) = true

/-- Copy of `stay_nocall` (`Sub/SealSite/ReleaseWake.lean`). -/
theorem stay_nocall' {r : Row} (off : NoSyscall r)
    {hist s w} (inv : Invariant installed hist s w) {h0 : List Edge} {e0 : Edge} {rest : List Edge}
    (split : hist = h0 ++ e0 :: rest)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) :
    ∀ y ∈ rest, ∀ c, y.call = some c → c.tid ≠ pid1 := by
  intro y mem c call pid
  obtain ⟨a, b, eq⟩ := List.append_of_mem mem
  obtain ⟨_, invY⟩ := inv_split inv (show hist = (h0 ++ e0 :: a) ++ y :: b by simp [split, eq])
  obtain ⟨task, entry, pc, found, carries, ret, row, here, rip⟩ :=
    Sub.SealSite.call_site (parts_of_inv invY).machine call pid
  have reached := List.all_eq_true.mp Sub.SealSite.rows_reached _ row
  dsimp only at reached
  obtain ⟨p, pm, lo, hi, _⟩ := stay a y b eq _ here (by rw [rip]; exact reached)
  rw [rip] at lo hi
  have o := List.all_eq_true.mp off _ row
  have onAny : (r.live ++ r.anchors).any
      (fun q => decide (q.lo ≤ pc.toNat) && decide (pc.toNat ≤ q.hi)) = true :=
    List.any_eq_true.mpr ⟨p, pm, by simp [lo, hi]⟩
  dsimp only at o
  rw [onAny] at o
  exact absurd o (by decide)

/-- After `row_quiet` (`Sub/SealSite/FrameRecord.lean`): a row's anchor step (PID 1
selected) and its stay are quiet. -/
theorem row_quiet' {r : Row} (off : NoSyscall r)
    {h0 : List Edge} {e0 : Edge} {rest : List Edge} {s w}
    (inv : Invariant installed (h0 ++ e0 :: rest) s w) (sel0 : Control.selected e0.before)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) :
    ∀ y ∈ e0 :: rest, QuietEdge y := by
  have quietRest := stay_nocall' off inv rfl stay
  intro y mem c call pid
  rcases List.mem_cons.mp mem with eq | m
  · subst eq
    exact quiet_of_selected sel0 c call pid
  · exact (quietRest y m c call pid).elim

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
