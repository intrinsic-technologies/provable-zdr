import ProvableZdr.Llama2c.Compute.Forward.Rope.Angle.Group0
import ProvableZdr.Llama2c.Compute.Forward.Rope.Angle.Group1
import ProvableZdr.Llama2c.Compute.Forward.Rope.Angle.Group2
import ProvableZdr.Llama2c.Compute.Forward.Rope.Angle.Group3
import ProvableZdr.Llama2c.Compute.Forward.Rope.Angle.Group4
import ProvableZdr.Llama2c.Compute.Forward.Rope.Angle.Group5
import ProvableZdr.Llama2c.Compute.Forward.Rope.Angle.Group6
import ProvableZdr.Llama2c.Compute.Forward.Rope.Angle.Group7

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Angle

/-- All 32,768 position and exponent pairs in the release. -/
theorem coverage {p j : Nat} (hp : p < 512) (hj : j < 64) :
    magnitude (Powf.Table.reciprocal j) (positionBits p) ≤ 0x4dc90fda := by
  refine fromRange ?_ hp
  by_cases h0 : j < 8
  · exact group0 (by omega) h0
  by_cases h1 : j < 16
  · exact group1 (by omega) h1
  by_cases h2 : j < 24
  · exact group2 (by omega) h2
  by_cases h3 : j < 32
  · exact group3 (by omega) h3
  by_cases h4 : j < 40
  · exact group4 (by omega) h4
  by_cases h5 : j < 48
  · exact group5 (by omega) h5
  by_cases h6 : j < 56
  · exact group6 (by omega) h6
  exact group7 (by omega) hj

end ProvableZdr.Llama2c.Compute.Forward.Rope.Angle
