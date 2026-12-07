import ProvableZdr.Llama2c.Compute.Forward.Rope.Angle.Short

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Angle
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem row32 : PositionRange 32 := by unfold PositionRange; decide +kernel
private theorem row33 : PositionRange 33 := by unfold PositionRange; decide +kernel
private theorem row34 : PositionRange 34 := by unfold PositionRange; decide +kernel
private theorem row35 : PositionRange 35 := by unfold PositionRange; decide +kernel
private theorem row36 : PositionRange 36 := by unfold PositionRange; decide +kernel
private theorem row37 : PositionRange 37 := by unfold PositionRange; decide +kernel
private theorem row38 : PositionRange 38 := by unfold PositionRange; decide +kernel
private theorem row39 : PositionRange 39 := by unfold PositionRange; decide +kernel

theorem group4 {j : Nat} (lo : 32 ≤ j) (hi : j < 40) : PositionRange j := by
  by_cases h32 : j = 32
  · exact h32 ▸ row32
  by_cases h33 : j = 33
  · exact h33 ▸ row33
  by_cases h34 : j = 34
  · exact h34 ▸ row34
  by_cases h35 : j = 35
  · exact h35 ▸ row35
  by_cases h36 : j = 36
  · exact h36 ▸ row36
  by_cases h37 : j = 37
  · exact h37 ▸ row37
  by_cases h38 : j = 38
  · exact h38 ▸ row38
  obtain rfl : j = 39 := by omega
  exact row39

end ProvableZdr.Llama2c.Compute.Forward.Rope.Angle
