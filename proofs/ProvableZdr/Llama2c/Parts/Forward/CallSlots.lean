import ProvableZdr.Llama2c.ChatLoop.PositionStep
import ProvableZdr.Llama2c.Parts.Forward

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Parts.Forward Compute.Forward

/-- Read the model argument and push the return PC. -/
theorem callSlots {l : Launch} (v : PositionVisit l)
    (geo : v.geometryAt v.store) :
    Readable v.store (word v.regs 4 + 24) 8 ∧ Writable Img.code v.store (word v.regs 4 - 8) 8 := by
  let top := mainBase v.entry + 968
  have sp : word v.regs 4 = top - BitVec.ofNat 64 3352 :=
    v.selected.stack.trans (chatCaller_sp_eq v.entry)
  rw [sp, show top - BitVec.ofNat 64 3352 + 24 = top - BitVec.ofNat 64 3328 by bv_omega,
    show top - BitVec.ofNat 64 3352 - 8 = top - BitVec.ofNat 64 3360 by bv_omega]
  exact ⟨geo.window.readAt (k := 3328) (by decide) (by decide),
    geo.window.writeAt (k := 3360) (by decide) (by decide)⟩

end ProvableZdr.Llama2c.Parts.Forward
