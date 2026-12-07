import ProvableZdr.Llama2c.Compute.Forward.Rope.Angle.Short

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Angle
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem row24 : PositionRange 24 := by unfold PositionRange; decide +kernel
private theorem row25 : PositionRange 25 := by unfold PositionRange; decide +kernel
private theorem row26 : PositionRange 26 := by unfold PositionRange; decide +kernel
private theorem row27 : PositionRange 27 := by unfold PositionRange; decide +kernel
private theorem row28 : PositionRange 28 := by unfold PositionRange; decide +kernel
private theorem row29 : PositionRange 29 := by unfold PositionRange; decide +kernel
private theorem row30 : PositionRange 30 := by unfold PositionRange; decide +kernel
private theorem row31 : PositionRange 31 := by unfold PositionRange; decide +kernel

theorem group3 {j : Nat} (lo : 24 ≤ j) (hi : j < 32) : PositionRange j := by
  by_cases h24 : j = 24
  · exact h24 ▸ row24
  by_cases h25 : j = 25
  · exact h25 ▸ row25
  by_cases h26 : j = 26
  · exact h26 ▸ row26
  by_cases h27 : j = 27
  · exact h27 ▸ row27
  by_cases h28 : j = 28
  · exact h28 ▸ row28
  by_cases h29 : j = 29
  · exact h29 ▸ row29
  by_cases h30 : j = 30
  · exact h30 ▸ row30
  obtain rfl : j = 31 := by omega
  exact row31

end ProvableZdr.Llama2c.Compute.Forward.Rope.Angle
