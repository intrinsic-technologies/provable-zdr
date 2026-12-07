import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFailHistory
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReturnScrub

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup Pid1Entries Sub.Kept

/-- The nonterminal FAIL writer enters scrub only after it has sent a complete recoverable FAIL. -/
theorem fail_send_scrub {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (on : Control.selected u) (pc : u.RIP = 0x40108a)
    (jump : s.RIP = 0x401084) : WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  apply fail_scrub_of_normal inv src hist sel run quiet on pc jump
  intro pre issued last
  have ip : issued.before.RIP.toNat = 0x40107b :=
    (send_history 3 inv src sel (by rw [jump]; decide)).2 last
  obtain ⟨rest,split,active,_⟩ := last
  obtain ⟨v,snap⟩ := inv.prefix pre.length issued (by simp [split])
  have inv0 : Invariant installed pre issued.before v := by simpa [split] using snap
  exact fail_call_normal inv0 (src_prefix src split) active ip

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
