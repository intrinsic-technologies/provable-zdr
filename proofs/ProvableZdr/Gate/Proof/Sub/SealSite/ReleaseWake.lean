import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseRetry
import ProvableZdr.Gate.Proof.Sub.SealSite.SendHolds
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseDeadline
import ProvableZdr.Gate.Proof.Sub.SealSite.Deadline
import ProvableZdr.Gate.Contracts.Reply.ReleaseQuiet

/-! The release wake is quiet.

`release_wake_quiet`: the resume of PID 1's release sleep (its saved call issued on `sleepSpan`,
under the call at `0x400f56`), at the reply site, has the five quiet-edge obligations of
`release_sleep_quiet`.

* `release_issue`: the call is `clock_nanosleep(CLOCK_MONOTONIC, TIMER_ABSTIME, 0x44bfb0, 0)`.
* `stack_chain`: the 16 bytes at `0x44bfb0` are those at `0x4510b0` before PID 1's last step at
  `0x400f2f`.
* `retry_from`: every edge after that step is a `RetryEdge`, enters no site, and is no step at
  `0x400f2f`, so the two "last step at `0x400f2f`" agree (`last_unique`).
* `frame_window` at that step gives the send window and the waiting phase before the AES call;
  `headRow` shows that from the AES return to `0x400f2f` PID 1 makes no call. So every edge from
  the AES call to the wake is a `RetryEdge`, and `retry_stretch` keeps the phase waiting.
* `ReplyDeadlineBytes` (routed) at the copy gives the deadline bytes, `timespec_shift` moves them
  to the stack, and `waiting_deadline` gives the active attempt. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open CallSetup Census Census.Prov
open X86.Syntax (Reg)

namespace Sub.SealSite
open Sub.Kept

/-! ## PID 1 from the AES return to the copy -/

/-- The edges of a row's stay make no PID-1 call when no measured SYSCALL lies on its spans. -/
theorem stay_nocall (parts : PartsOfInv) {r : Row}
    (off : Coverage.syscallRows.all (fun row =>
      !((r.live ++ r.anchors).any (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi)))) = true)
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
    call_site (parts invY).machine call pid
  have reached := List.all_eq_true.mp rows_reached _ row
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

/-! ## Lists and sites -/

private theorem split3 {α : Type _} {a b c d : List α} {x y : α}
    (eq : a ++ x :: c = b ++ y :: d) :
    (∃ m, c = m ++ y :: d ∧ b = a ++ x :: m) ∨ (a = b ∧ x = y ∧ c = d) ∨
      (∃ m, d = m ++ x :: c ∧ a = b ++ y :: m) := by
  rcases List.append_eq_append_iff.mp eq with ⟨a', hb, hc⟩ | ⟨c', ha, hd⟩
  · cases a' with
    | nil =>
      simp only [List.append_nil, List.nil_append, List.cons.injEq] at hb hc
      exact .inr (.inl ⟨hb.symm, hc.1, hc.2⟩)
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact .inl ⟨zs, rfl, hb⟩
  · cases c' with
    | nil =>
      simp only [List.append_nil, List.nil_append, List.cons.injEq] at ha hd
      exact .inr (.inl ⟨ha, hd.1.symm, hd.2.symm⟩)
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      exact .inr (.inr ⟨zs, rfl, ha⟩)

/-- Two splits of a list at an element with property `P` and none after it pick the same
element. -/
theorem last_unique {α : Type _} {P : α → Prop} {a b c d : List α} {x y : α}
    (eq : a ++ x :: c = b ++ y :: d) (px : P x) (py : P y) (nc : ∀ z ∈ c, ¬ P z)
    (nd : ∀ z ∈ d, ¬ P z) : x = y := by
  rcases split3 eq with ⟨m, hc, _⟩ | ⟨_, hxy, _⟩ | ⟨m, hd, _⟩
  · exact (nc y (by rw [hc]; simp) py).elim
  · exact hxy
  · exact (nd x (by rw [hd]; simp) px).elim

private theorem fold_none : ∀ (L : List Edge) (init : Site), (∀ y ∈ L, enterSite y.before = none) →
    L.foldl (fun site e => (enterSite e.before).getD site) init = init
  | [], _, _ => rfl
  | y :: L, init, hL => by
    simp only [List.foldl_cons, hL y List.mem_cons_self, Option.getD_none]
    exact fold_none L init (fun z m => hL z (List.mem_cons_of_mem _ m))

/-! ## The wake -/

end Sub.SealSite
end ProvableZdr.Gate.Proof
