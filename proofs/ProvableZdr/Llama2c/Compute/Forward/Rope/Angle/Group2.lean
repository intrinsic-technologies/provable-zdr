import ProvableZdr.Llama2c.Compute.Forward.Rope.Angle.Short

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Angle
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem row16 : PositionRange 16 := by unfold PositionRange; decide +kernel
private theorem row17 : PositionRange 17 := by unfold PositionRange; decide +kernel
private theorem row18 : PositionRange 18 := by unfold PositionRange; decide +kernel
private theorem row19 : PositionRange 19 := by unfold PositionRange; decide +kernel
private theorem row20 : PositionRange 20 := by unfold PositionRange; decide +kernel
private theorem row21 : PositionRange 21 := by unfold PositionRange; decide +kernel
private theorem row22 : PositionRange 22 := by unfold PositionRange; decide +kernel
private theorem row23 : PositionRange 23 := by unfold PositionRange; decide +kernel

theorem group2 {j : Nat} (lo : 16 ≤ j) (hi : j < 24) : PositionRange j := by
  by_cases h16 : j = 16
  · exact h16 ▸ row16
  by_cases h17 : j = 17
  · exact h17 ▸ row17
  by_cases h18 : j = 18
  · exact h18 ▸ row18
  by_cases h19 : j = 19
  · exact h19 ▸ row19
  by_cases h20 : j = 20
  · exact h20 ▸ row20
  by_cases h21 : j = 21
  · exact h21 ▸ row21
  by_cases h22 : j = 22
  · exact h22 ▸ row22
  obtain rfl : j = 23 := by omega
  exact row23

end ProvableZdr.Llama2c.Compute.Forward.Rope.Angle
