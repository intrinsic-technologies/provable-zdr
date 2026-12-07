import ProvableZdr.Llama2c.Compute.Forward.Rope.Angle.Short

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Angle
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem row56 : PositionRange 56 := by unfold PositionRange; decide +kernel
private theorem row57 : PositionRange 57 := by unfold PositionRange; decide +kernel
private theorem row58 : PositionRange 58 := by unfold PositionRange; decide +kernel
private theorem row59 : PositionRange 59 := by unfold PositionRange; decide +kernel
private theorem row60 : PositionRange 60 := by unfold PositionRange; decide +kernel
private theorem row61 : PositionRange 61 := by unfold PositionRange; decide +kernel
private theorem row62 : PositionRange 62 := by unfold PositionRange; decide +kernel
private theorem row63 : PositionRange 63 := by unfold PositionRange; decide +kernel

theorem group7 {j : Nat} (lo : 56 ≤ j) (hi : j < 64) : PositionRange j := by
  by_cases h56 : j = 56
  · exact h56 ▸ row56
  by_cases h57 : j = 57
  · exact h57 ▸ row57
  by_cases h58 : j = 58
  · exact h58 ▸ row58
  by_cases h59 : j = 59
  · exact h59 ▸ row59
  by_cases h60 : j = 60
  · exact h60 ▸ row60
  by_cases h61 : j = 61
  · exact h61 ▸ row61
  by_cases h62 : j = 62
  · exact h62 ▸ row62
  obtain rfl : j = 63 := by omega
  exact row63

end ProvableZdr.Llama2c.Compute.Forward.Rope.Angle
