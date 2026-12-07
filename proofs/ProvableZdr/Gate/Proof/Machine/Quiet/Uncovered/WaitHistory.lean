import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.WaitFlow
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.WaitOrigin
import ProvableZdr.Gate.Proof.Sub.MTruncate.ChildPresent

namespace ProvableZdr.Gate.Proof.QuietRest.WaitAfter
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Sub.Kept Sub.MTruncate Launch

private theorem failed_snoc {h : List Edge} {e tid} (bad : FailedOn (h ++ [e]) tid) :
    FailedOn h tid ∨ ∃ c n, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 61 ∧ c.result = some n ∧
      n < 0 ∧ c.args.arg1 = BitVec.ofNat 64 tid.val := by
  obtain ⟨k,x,c,n,at_,call,rest⟩ := bad
  by_cases lt : k < h.length
  · exact .inl ⟨k,x,c,n,by rwa [List.getElem?_append_left lt] at at_,call,rest⟩
  · have len := (List.getElem?_eq_some_iff.mp at_).1
    simp only [List.length_append, List.length_singleton] at len
    have equal : k = h.length := by omega
    subst k
    have eq : e = x := by simpa using at_
    exact .inr ⟨c,n,eq ▸ call,rest⟩

private theorem first_position {h s w d u es c n tid ctx} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (live : Live h tid) (ran : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 61)
    (result : c.result = some n) (neg : n < 0) (arg : c.args.arg1 = BitVec.ofNat 64 tid.val)
    (here : Here u ctx) : Position (h ++ [⟨s,d,u,es⟩]) ctx := by
  obtain ⟨pc,⟨caller,ne⟩ | caller⟩ := firstReturn inv src live ran call who nr result neg arg here
  · refine ⟨⟨0x400272,0x400272,[0x403895]⟩,by decide,⟨by simp [pc],by simp [pc],caller⟩,?_⟩
    rw [pc]; exact ne
  · refine ⟨⟨0x400260,0x400272,[0x400446,0x4057d6]⟩,by decide,⟨by simp [pc],by simp [pc],caller⟩,?_⟩
    rw [pc]; trivial

/-- The first failed wait enters its measured continuation. Every later edge
preserves its route and the flags consumed by the remaining branches. -/
theorem history {h s w tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (tracked : outstandingChild h = some tid) (bad : FailedOn h tid) :
    ∀ ctx, Here s ctx → Position h ctx := by
  suffices ∀ {g z}, Reached installed g z → ∀ {w tid}, Invariant installed g z w →
      SourceFacts g z → outstandingChild g = some tid → FailedOn g tid →
      ∀ ctx, Here z ctx → Position g ctx from this inv.reached inv src tracked bad
  intro g z reach
  induction reach with
  | boot => intro _ _ _ _ tracked; cases tracked
  | @snoc pre state d u es _ ran ih =>
    intro w tid after facts tracked bad ctx here
    let e : Edge := ⟨state,d,u,es⟩
    obtain ⟨v,archive⟩ := after.prefix pre.length e (by simp [e])
    have inv0 : Invariant installed pre state v := by simpa [e] using archive
    have src0 := SourceFacts.last (e := e) facts
    have cases_ := childAfter_cases ((outstandingChild_snoc pre e).symm.trans tracked)
    by_cases before : FailedOn pre tid
    · have old : outstandingChild pre = some tid := by
        rcases cases_ with ⟨c,n,call,who,nr,result,_⟩ | kept
        · have term : isTerminalPhase (monAt installed ((pre ++ [e]).take pre.length)).session.phase = true := by
            simpa using terminal_of_failedWait inv0 before
          exact (no_fork_after_terminal after.endpoint.monitor
            (fun j hj => send82Quiet_of_invariant after j (Nat.le_of_lt hj)) term
            (Nat.le_refl _) (by simp [e]) call who nr result).elim
        · exact kept.1
      exact step inv0 src0 before (ih inv0 src0 old before) ran here
    · obtain ⟨c,n,call,who,nr,res,neg,arg⟩ := (failed_snoc bad).resolve_left before
      have old : outstandingChild pre = some tid := by
        rcases cases_ with ⟨cf,nf,found,_,fork,_⟩ | kept
        · have same : cf = c := Option.some.inj (found.symm.trans call)
          exact (by omega : (57 : Nat) ≠ 61) ((same ▸ fork).symm.trans nr) |>.elim
        · exact kept.1
      exact first_position inv0 src0 ⟨old,before⟩ ran call who nr res neg arg here

end ProvableZdr.Gate.Proof.QuietRest.WaitAfter
