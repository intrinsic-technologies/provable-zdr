import ProvableZdr.Llama2c.Compute.Forward.Rope.Angle.Short

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Angle
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem row0 : PositionRange 0 := by unfold PositionRange; decide +kernel
private theorem row1 : PositionRange 1 := by unfold PositionRange; decide +kernel
private theorem row2 : PositionRange 2 := by unfold PositionRange; decide +kernel
private theorem row3 : PositionRange 3 := by unfold PositionRange; decide +kernel
private theorem row4 : PositionRange 4 := by unfold PositionRange; decide +kernel
private theorem row5 : PositionRange 5 := by unfold PositionRange; decide +kernel
private theorem row6 : PositionRange 6 := by unfold PositionRange; decide +kernel
private theorem row7 : PositionRange 7 := by unfold PositionRange; decide +kernel

theorem group0 {j : Nat} (lo : 0 ≤ j) (hi : j < 8) : PositionRange j := by
  by_cases h0 : j = 0
  · exact h0 ▸ row0
  by_cases h1 : j = 1
  · exact h1 ▸ row1
  by_cases h2 : j = 2
  · exact h2 ▸ row2
  by_cases h3 : j = 3
  · exact h3 ▸ row3
  by_cases h4 : j = 4
  · exact h4 ▸ row4
  by_cases h5 : j = 5
  · exact h5 ▸ row5
  by_cases h6 : j = 6
  · exact h6 ▸ row6
  obtain rfl : j = 7 := by omega
  exact row7

end ProvableZdr.Llama2c.Compute.Forward.Rope.Angle
