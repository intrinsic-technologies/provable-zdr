import ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.Numeric
import ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.Table

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Powf
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def wordMatches (j : Nat) : Bool := normalPath j == (Table.power j,false)

private theorem fromChunk {start count j : Nat}
    (table : (List.range count).all (fun i => wordMatches (start+i)) = true)
    (lo : start ≤ j) (hi : j < start+count) : wordMatches j = true := by
  have check := List.all_eq_true.mp table (j-start) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_cancel' lo] using check

private theorem chunk1 : (List.range 8).all (fun i => wordMatches (1+i)) = true := by decide +kernel
private theorem chunk9 : (List.range 8).all (fun i => wordMatches (9+i)) = true := by decide +kernel
private theorem chunk17 : (List.range 8).all (fun i => wordMatches (17+i)) = true := by decide +kernel
private theorem chunk25 : (List.range 8).all (fun i => wordMatches (25+i)) = true := by decide +kernel
private theorem chunk33 : (List.range 8).all (fun i => wordMatches (33+i)) = true := by decide +kernel
private theorem chunk41 : (List.range 8).all (fun i => wordMatches (41+i)) = true := by decide +kernel
private theorem chunk49 : (List.range 8).all (fun i => wordMatches (49+i)) = true := by decide +kernel
private theorem chunk57 : (List.range 7).all (fun i => wordMatches (57+i)) = true := by decide +kernel

/-- Each of the 63 nonzero rotary exponents takes the normal branch and produces exactly
the listed binary32 word. -/
theorem checked {j : Nat} (lo : 0 < j) (hi : j < 64) : normalPath j = (Table.power j,false) := by
  have check : wordMatches j = true := by
    by_cases bound1 : j < 9
    · exact fromChunk chunk1 (by omega) (by omega)
    by_cases bound9 : j < 17
    · exact fromChunk chunk9 (by omega) (by omega)
    by_cases bound17 : j < 25
    · exact fromChunk chunk17 (by omega) (by omega)
    by_cases bound25 : j < 33
    · exact fromChunk chunk25 (by omega) (by omega)
    by_cases bound33 : j < 41
    · exact fromChunk chunk33 (by omega) (by omega)
    by_cases bound41 : j < 49
    · exact fromChunk chunk41 (by omega) (by omega)
    by_cases bound49 : j < 57
    · exact fromChunk chunk49 (by omega) (by omega)
    exact fromChunk chunk57 (by omega) (by omega)
  exact beq_iff_eq.mp check

theorem normalRange {j : Nat} (lo : 0 < j) (hi : j < 64) :
    (normalPath j).2 = false ∧ 0x3f800000 ≤ (normalPath j).1.toNat ∧ (normalPath j).1.toNat ≤ 0x461c4000 := by
  rw [checked lo hi]
  exact ⟨rfl, Table.rangeAt hi⟩

end ProvableZdr.Llama2c.Compute.Forward.Rope.Powf
