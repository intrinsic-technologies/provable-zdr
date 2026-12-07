import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Source

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack CallSetup

private theorem source_at_cut {h s w pre e tail} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (cut : h = pre ++ e :: tail) : (∃ v, Invariant installed pre e.before v) ∧ SourceFacts pre e.before := by
  have atE : h[pre.length]? = some e := by simp [cut]
  obtain ⟨v,past⟩ := inv.prefix pre.length e atE
  have old := (src.past cut).1
  refine ⟨⟨v,by simpa [cut] using past⟩,old.1,old.2,?_⟩
  intro early f middle split
  exact src.past (tail := middle ++ e :: tail) (by simp [cut,split])

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
