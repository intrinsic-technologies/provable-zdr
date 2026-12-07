import ProvableZdr.Llama2c.Compute.Forward.Rope.Angle.Short

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Angle
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem row48 : PositionRange 48 := by unfold PositionRange; decide +kernel
private theorem row49 : PositionRange 49 := by unfold PositionRange; decide +kernel
private theorem row50 : PositionRange 50 := by unfold PositionRange; decide +kernel
private theorem row51 : PositionRange 51 := by unfold PositionRange; decide +kernel
private theorem row52 : PositionRange 52 := by unfold PositionRange; decide +kernel
private theorem row53 : PositionRange 53 := by unfold PositionRange; decide +kernel
private theorem row54 : PositionRange 54 := by unfold PositionRange; decide +kernel
private theorem row55 : PositionRange 55 := by unfold PositionRange; decide +kernel

theorem group6 {j : Nat} (lo : 48 ≤ j) (hi : j < 56) : PositionRange j := by
  by_cases h48 : j = 48
  · exact h48 ▸ row48
  by_cases h49 : j = 49
  · exact h49 ▸ row49
  by_cases h50 : j = 50
  · exact h50 ▸ row50
  by_cases h51 : j = 51
  · exact h51 ▸ row51
  by_cases h52 : j = 52
  · exact h52 ▸ row52
  by_cases h53 : j = 53
  · exact h53 ▸ row53
  by_cases h54 : j = 54
  · exact h54 ▸ row54
  obtain rfl : j = 55 := by omega
  exact row55

end ProvableZdr.Llama2c.Compute.Forward.Rope.Angle
