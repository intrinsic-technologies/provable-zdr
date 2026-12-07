import ProvableZdr.Llama2c.Compute.Forward.Rope.Angle.Short

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Angle
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem row8 : PositionRange 8 := by unfold PositionRange; decide +kernel
private theorem row9 : PositionRange 9 := by unfold PositionRange; decide +kernel
private theorem row10 : PositionRange 10 := by unfold PositionRange; decide +kernel
private theorem row11 : PositionRange 11 := by unfold PositionRange; decide +kernel
private theorem row12 : PositionRange 12 := by unfold PositionRange; decide +kernel
private theorem row13 : PositionRange 13 := by unfold PositionRange; decide +kernel
private theorem row14 : PositionRange 14 := by unfold PositionRange; decide +kernel
private theorem row15 : PositionRange 15 := by unfold PositionRange; decide +kernel

theorem group1 {j : Nat} (lo : 8 ≤ j) (hi : j < 16) : PositionRange j := by
  by_cases h8 : j = 8
  · exact h8 ▸ row8
  by_cases h9 : j = 9
  · exact h9 ▸ row9
  by_cases h10 : j = 10
  · exact h10 ▸ row10
  by_cases h11 : j = 11
  · exact h11 ▸ row11
  by_cases h12 : j = 12
  · exact h12 ▸ row12
  by_cases h13 : j = 13
  · exact h13 ▸ row13
  by_cases h14 : j = 14
  · exact h14 ▸ row14
  obtain rfl : j = 15 := by omega
  exact row15

end ProvableZdr.Llama2c.Compute.Forward.Rope.Angle
