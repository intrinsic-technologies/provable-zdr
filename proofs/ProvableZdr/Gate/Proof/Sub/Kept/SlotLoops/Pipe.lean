import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.PipeSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.Scrub
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4005f0

/-! # Pipe-loop register and store facts at reachable states -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup

namespace Pipe

/-- At the load and the store, `rax` points to one of the six pipe words. -/
theorem s_word_at {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (ip : s.RIP.toNat = 0x400696 ∨ s.RIP.toNat = 0x400699) :
    ∃ k < 6, (s.regValue .rax).toNat = 0x451080 + 4 * k :=
  s_word_at_src inv inv.sourceFacts sel ip

theorem s_at {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (ip : s.RIP.toNat = 0x400699) :
    0x451080 ≤ (s.regValue .rax).toNat ∧ (s.regValue .rax).toNat ≤ 0x451094 := by
  obtain ⟨k, lt, eq⟩ := s_word_at inv sel (Or.inr ip)
  omega

end Pipe

theorem pipe_keep {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (ip : s.RIP.toNat = 0x400699) (step : Engine.step P s (.run i) = .next u es) :
    ∀ a, Sub.MTruncate.ChildSlotAddress a → Control.gateByte u a = Control.gateByte s a :=
  pipe_keepS inv inv.sourceFacts sel ip step

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
