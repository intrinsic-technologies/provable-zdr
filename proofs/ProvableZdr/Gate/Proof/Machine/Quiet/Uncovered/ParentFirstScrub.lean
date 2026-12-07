import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReturnScrub
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentCutCases
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFirstScrubRestSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.FileAtRecord

/-! # The first record-scrub instruction from its remaining three sources

`first_scrub_sources` lists six predecessors of `0x40108a`. `parentWire` already handles the two
public send checks (`public_send_scrub`) and the FAIL check (`fail_send_scrub`). The READY arm's
reject `0x400e2a`, the committed REP `0x400fa9` and the LOAD arm `0x401000` are
`first_scrub_rest`: `WeightsSrc.first_scrub_rest_of_file` (`ParentFirstScrubRestSrc`) at the model
file of `FileAt.weightsFileAtRecordSrc` (`Src/FileAtRecord`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The first record-scrub instruction reached from the READY arm's reject, the committed REP, or
the LOAD arm. -/
theorem first_scrub_rest {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (on : Control.selected u) (pc : u.RIP = 0x40108a)
    (from_ : s.RIP.toNat ∈ [0x400e2a, 0x400fa9, 0x401000]) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w :=
  Pid1Entries.WeightsSrc.first_scrub_rest_of_file Pid1Entries.FileAt.weightsFileAtRecordSrc
    inv src hist sel run quiet on pc from_

/-- The first record-scrub instruction away from the three send checks `parentWire` handles. -/
theorem first_scrub {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (on : Control.selected u) (pc : u.RIP = 0x40108a)
    (publicCheck : ¬ (s.RIP = 0x400d93 ∨ s.RIP = 0x400e6f)) (failCheck : s.RIP ≠ 0x401084) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  have sources := first_scrub_sources inv src sel run on pc
  apply first_scrub_rest inv src hist sel run quiet on pc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at sources ⊢
  have eq {n : Nat} (bound : n < 2^64) (at_ : s.RIP.toNat = n) : s.RIP = BitVec.ofNat 64 n :=
    BitVec.eq_of_toNat_eq (by simp [at_, Nat.mod_eq_of_lt bound])
  rcases sources with at_ | at_ | at_ | at_ | at_ | at_
  · exact (publicCheck (.inl (eq (by decide) at_))).elim
  · exact .inl at_
  · exact (publicCheck (.inr (eq (by decide) at_))).elim
  · exact .inr (.inl at_)
  · exact .inr (.inr at_)
  · exact (failCheck (eq (by decide) at_)).elim

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
