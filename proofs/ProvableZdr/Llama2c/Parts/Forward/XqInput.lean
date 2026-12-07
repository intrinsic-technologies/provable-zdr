import ProvableZdr.Llama2c.ChatLoop.XqFaultInput
import ProvableZdr.Llama2c.ChatLoop.PositionStep
import ProvableZdr.Llama2c.Parts.Forward

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Parts.Forward Compute.Forward

/-- Adapt the xq fault input to the selected heap. -/
theorem xqInput {l : Launch} (v : PositionVisit l)
    (compute : TransformerCompute v.heap v.store (mainBase v.entry)) (null : v.buffers.q = 0 ∨ v.buffers.s = 0) :
    ForwardSite.XqFaultInput v.site v.regs v.store v.buffers.q v.buffers.s := by
  have qeq : v.buffers.q = memLoad v.store ((mainBase v.entry + 80) + 176) 64 := by
    change memLoad v.store (mainBase v.entry + 80 + 136 + 40) 64 = _
    rw [show mainBase v.entry + 80 + 136 + 40 = mainBase v.entry + 80 + 176 by bv_omega]
  have seq : v.buffers.s = memLoad v.store ((mainBase v.entry + 80) + 184) 64 := by
    change memLoad v.store (mainBase v.entry + 80 + 136 + 48) 64 = _
    rw [show mainBase v.entry + 80 + 136 + 48 = mainBase v.entry + 80 + 184 by bv_omega]
  rw [qeq, seq] at null ⊢
  exact xqFaultInput v.selected v.memory v.persistent v.facts.mainHeap
    ⟨compute.gs, compute.weights, compute.config, compute.state⟩
    (chatTrObj_of_cut v.cut) v.cut.extra.control v.limit null

end ProvableZdr.Llama2c.Parts.Forward
