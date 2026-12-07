import ProvableZdr.Gate.Contracts.Wire.AttestCopyStore

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs

/-- Final write to one virtual address in the ordered store list of a gate instruction. -/
def attestLastByte (a : Nat) : List (Nat × UInt8) → Option UInt8
  | [] => none
  | (dst,v) :: rest => (attestLastByte a rest).or (if dst = a then some v else none)

private theorem lastByte_spec (a : Nat) (xs : List (Nat × UInt8)) :
    match attestLastByte a xs with
    | none => ∀ x ∈ xs, x.1 ≠ a
    | some v => ∃ pre post, xs = pre ++ (a,v) :: post ∧ ∀ x ∈ post, x.1 ≠ a := by
  induction xs with
  | nil => simp [attestLastByte]
  | cons x rest ih =>
    obtain ⟨dst,v⟩ := x
    cases last : attestLastByte a rest with
    | some y =>
      rw [last] at ih
      obtain ⟨pre,post,hist,apart⟩ := ih
      simp only [attestLastByte,last]
      exact ⟨(dst,v)::pre,post,congrArg ((dst,v) :: ·) hist,apart⟩
    | none =>
      rw [last] at ih
      by_cases eq : dst = a
      · subst dst
        simp only [attestLastByte,last,↓reduceIte]
        exact ⟨[],rest,rfl,ih⟩
      · simp only [attestLastByte,last,eq,↓reduceIte,List.mem_cons]
        intro x mem
        rcases mem with rfl | m
        · exact eq
        · exact ih _ m

/-- Every gate store reads back as its last write to the queried byte, with
the pre-state supplying all addresses missing from that instruction. -/
theorem attest_store_lookup {h s u i} (m : Control.MachineControl h s) (active : Control.selected s)
    (stores : u.external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i)}) {a : Nat} (lo : 0x408000 ≤ a) (hi : a < 0x554728) :
    Control.gateByte u a = (attestLastByte a (pid1Stores s i)).or (Control.gateByte s a) := by
  have result := lastByte_spec a (pid1Stores s i)
  cases eq : attestLastByte a (pid1Stores s i) with
  | none =>
    rw [eq] at result
    exact gateByte_of_store_list m active stores result
  | some v =>
    rw [eq] at result
    obtain ⟨pre,post,one,apart⟩ := result
    exact encoder_store_byte m active stores one apart lo hi

end ProvableZdr.Gate.Contracts.Wire
