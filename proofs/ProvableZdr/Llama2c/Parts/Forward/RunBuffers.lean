import ProvableZdr.Llama2c.ChatLoop.PositionStep
import ProvableZdr.Llama2c.Parts.Forward

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Parts.Forward Compute.Forward

/-- Combine checked loads and the four non-null quantizer words. -/
theorem runBuffers {l : Launch} (v : PositionVisit l)
    (compute : TransformerCompute v.heap v.store (mainBase v.entry)) (ok : QuantBuffersNonNull v.store (mainBase v.entry + 80)) :
    RunBuffersOwned v.entry v.store v.heap := by
  obtain ⟨ptr, inst, checked, alloc⟩ := compute.state
  obtain ⟨q, s, hq, hs⟩ := (arrays_nonNull v.entry v.store).mp ok
  intro f
  dsimp only
  rw [inst.slot]
  have nz : ptr f ≠ 0 := by
    cases f
    case xq => rw [← inst.slot]; exact q
    case xs => rw [← inst.slot]; exact s
    case hq => rw [← inst.slot]; exact hq
    case hs => rw [← inst.slot]; exact hs
    all_goals exact checked _ rfl
  exact ⟨nz, (alloc f).resolve_left nz⟩

end ProvableZdr.Llama2c.Parts.Forward
