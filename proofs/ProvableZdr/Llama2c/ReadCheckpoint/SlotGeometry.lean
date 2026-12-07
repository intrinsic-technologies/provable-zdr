import ProvableZdr.Llama2c.Calls.SlotLayout
import ProvableZdr.Llama2c.Calls.Code
import ProvableZdr.Llama2c.Musl.Stdio.HeapMemory

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

namespace StdioLayout
variable {E : HeapEnv} {tp rsp : Ptr} {below above : Nat} (h : StdioLayout E tp rsp below above)

include h

theorem instructions : ∀ x ∈ E.code, FileHeap.Foreign E x.1 1 := by
  intro x hx
  rw [h.codeEq] at hx
  obtain ⟨lo, hi⟩ := code_bounds x hx
  exact ⟨(0x401000, 0x11056), h.text, lo, by change x.1.toNat + 1 ≤ 0x401000 + 0x11056; omega⟩

theorem errnoOut : Outside rsp below above (errnoAddr tp) 4 := by
  rw [h.tpEq]
  exact ⟨by decide, .inl (Nat.le_trans (by decide : (errnoAddr (0x418078 : Ptr)).toNat + 4 ≤ 0x419000) h.stackBase)⟩

end StdioLayout
end ProvableZdr.Llama2c.ReadCheckpoint
