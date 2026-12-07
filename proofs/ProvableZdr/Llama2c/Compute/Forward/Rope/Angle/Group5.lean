import ProvableZdr.Llama2c.Compute.Forward.Rope.Angle.Short

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Angle
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem row40 : PositionRange 40 := by unfold PositionRange; decide +kernel
private theorem row41 : PositionRange 41 := by unfold PositionRange; decide +kernel
private theorem row42 : PositionRange 42 := by unfold PositionRange; decide +kernel
private theorem row43 : PositionRange 43 := by unfold PositionRange; decide +kernel
private theorem row44 : PositionRange 44 := by unfold PositionRange; decide +kernel
private theorem row45 : PositionRange 45 := by unfold PositionRange; decide +kernel
private theorem row46 : PositionRange 46 := by unfold PositionRange; decide +kernel
private theorem row47 : PositionRange 47 := by unfold PositionRange; decide +kernel

theorem group5 {j : Nat} (lo : 40 ≤ j) (hi : j < 48) : PositionRange j := by
  by_cases h40 : j = 40
  · exact h40 ▸ row40
  by_cases h41 : j = 41
  · exact h41 ▸ row41
  by_cases h42 : j = 42
  · exact h42 ▸ row42
  by_cases h43 : j = 43
  · exact h43 ▸ row43
  by_cases h44 : j = 44
  · exact h44 ▸ row44
  by_cases h45 : j = 45
  · exact h45 ▸ row45
  by_cases h46 : j = 46
  · exact h46 ▸ row46
  obtain rfl : j = 47 := by omega
  exact row47

end ProvableZdr.Llama2c.Compute.Forward.Rope.Angle
