import ProvableZdr.Gate.CryptoBridge.Walk.ScalarLoad
import ProvableZdr.Gate.CryptoBridge.Walk.SecretInputStores
import ProvableZdr.Gate.CryptoBridge.Walk.SecretInputWatch

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
attribute [local instance] bodyBindings

/-- Byte offsets in the selected 32-byte input, and the seven decoded loads. -/
def secretInputLoads : List (Nat × ScalarLoad) :=
  [(2, ⟨0x101a60, 4, .base 6 (.d8 2), 8, 0⟩),
   (0, ⟨0x101a68, 3, .base 6 .none, 16, 0⟩),
   (3, ⟨0x101a70, 3, .base 6 (.d8 3), 32, 0⟩),
   (7, ⟨0x101a73, 4, .base 6 (.d8 7), 64, 1⟩),
   (15, ⟨0x101a7c, 4, .base 6 (.d8 15), 64, 1⟩),
   (23, ⟨0x101a85, 4, .base 6 (.d8 23), 64, 1⟩),
   (31, ⟨0x101a8e, 4, .base 6 (.d8 31), 8, 1⟩)]

theorem secretInputLoad_registered {off x} (site : (off, x) ∈ secretInputLoads) :
    x.Registered table ∧ off + x.bits/8 ≤ 32 ∧
      ∀ r : RamState, x.addr r = r.regValue .rsi + BitVec.ofNat 64 off := by
  simp only [secretInputLoads, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at site
  rcases site with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals refine ⟨ScalarLoad.register rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, by decide, ?_⟩
  all_goals intro r; first | rfl | simp [ScalarLoad.addr, AddrMode.addr, AddrMode.reg64, Operand.read, Displacement.value]

/-- Classify every PC from the raw input-copy proof using both finite lists in this provider. -/
theorem secretInput_classified {pc} (hit : pc ∈ P256.Proofs.SecretKeyWrapper.Copy.runRows.map _root_.Crypto.BlockRow.pc) :
    pc ∈ secretInputStorePCs ∨ ∃ off x, (off, x) ∈ secretInputLoads ∧ x.pc = pc := by
  have checked : (P256.Proofs.SecretKeyWrapper.Copy.runRows.map _root_.Crypto.BlockRow.pc).all
      (fun p => decide (p ∈ secretInputStorePCs ∨ p ∈ secretInputLoads.map (fun row => row.2.pc))) = true := rfl
  rcases of_decide_eq_true (List.all_eq_true.mp checked pc hit) with store | load
  · exact .inl store
  · obtain ⟨⟨off, x⟩, mem, eq⟩ := List.mem_map.mp load
    exact .inr ⟨off, x, mem, eq⟩

theorem secretInput_keepsRSI {pc} (hit : pc ∈ P256.Proofs.SecretKeyWrapper.Copy.runRows.map _root_.Crypto.BlockRow.pc) :
    ∃ row, table.lookup pc.toNat = some row ∧ ∀ k, .reg 6 ∉ (row.effect k).components := by
  simp only [P256.Proofs.SecretKeyWrapper.Copy.runRows, List.map_cons, List.map_nil,
    _root_.Crypto.BlockRow.ofStep, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_, rfl, fun _ => of_decide_eq_true rfl⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
