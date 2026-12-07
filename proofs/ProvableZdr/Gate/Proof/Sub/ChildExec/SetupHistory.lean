import ProvableZdr.Gate.Proof.Sub.ChildExec.SetupDecision

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath Sub.ExecIsolation

/-- Induct on this fork's archived setup steps. The predicate can retain its
exact list of edges. A live endpoint rules out an earlier exit by the proved
outside-child frame, and supplies the measured setup operands at each source. -/
theorem setup_history {h s w pre f tail tid p j} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (spill : ForkWordSrc 0x447a98 0x44e008) (engine : ForkWordSrc 0x44e018 pathAddress)
    (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.setup j) s) (inside : ¬ Outside s tid)
    (Q : List Edge → KernelState → Prop) (born : Q [] f.after)
    (advance : ∀ {xs k n v} {e : Edge}, Invariant installed ((pre ++ [f]) ++ xs) e.before v →
      SourceFacts ((pre ++ [f]) ++ xs) e.before → outstandingChild ((pre ++ [f]) ++ xs) = some tid →
      ¬ Outside e.before tid → ¬ Outside e.after tid → SetupFrame e.before tid p →
      (∀ t en code, e.before.external.task? tid = some t → t.phase ≠ .interrupted en code) →
      Holds rules tid p (.setup k) e.before → Holds rules tid p (.setup n) e.after →
      Engine.step P e.before e.decision = .next e.after e.events → Q xs e.before → Q (xs ++ [e]) e.after) :
    Q tail s := by
  have kept : PathState.OutsideKept := OutsideFrame.outsideKept_of ReplyFrames.replyTaskFrame_closed ExitFrames.exitFrame
  generalize tag : Phase.setup j = ph at walk
  induction walk generalizing h w j with
  | born held => exact born
  | @step xs a b e prev ran change held ih =>
    subst b
    cases a with
    | setup k =>
      have hist : h = ((pre ++ [f]) ++ xs) ++ e :: [] := by simp [cut]
      obtain ⟨⟨_,before⟩,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
        ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src hist
      have childLive : ∀ n ≤ xs.length, outstandingChild ((pre ++ [f]) ++ xs.take n) = some tid := by
        intro n hn
        have bound : n ≤ (xs ++ [e]).length := by simp; omega
        simpa only [List.take_append_of_le_length hn] using live n bound
      have index := childLive xs.length (Nat.le_refl _)
      rw [List.take_length] at index
      have previous : ¬ Outside e.before tid := fun out => inside (kept before facts other index ran out)
      have short : (pre ++ [f]) ++ xs = pre ++ f :: xs := by simp
      have frame := (SetupFrame.along_uninterrupted_of_exec before facts other spill engine
        CompleteNoGrowthProof.execNoGrowth kept short birth childLive prev).resolve_left previous
      exact advance before facts index previous inside frame.1 frame.2 prev.last held ran
        (ih before facts short childLive previous (j := k) rfl)
    | reporter k | engine | engineExit | loaderDeath | killed | reporterExit | retired => cases change

end ProvableZdr.Gate.Proof.Sub.ChildExec
