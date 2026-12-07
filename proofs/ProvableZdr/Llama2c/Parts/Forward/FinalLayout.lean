import ProvableZdr.Llama2c.Parts.Forward.FinalLayout.Classifier
import ProvableZdr.Llama2c.ChatLoop.PositionStep
import ProvableZdr.Llama2c.Parts.Forward

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Parts.Forward Compute.Forward

/-- Final RMS normalization, classifier and writes. -/
theorem finalLayout {l : Launch} (v : PositionVisit l)
    (geo : v.geometryAt v.store)
    (owned : RunBuffersOwned v.entry v.store v.heap) :
    let a := v.activation
    ∀ r m, Run.Shape a.call a.pos 32 r m a.writable → v.geometryAt m → Run.FinalInput a.call r m a.arrays a.writable := by
  intro a r m shape layout
  have g := FinalLayout.geom v layout
  have model := FinalLayout.callModel v
  have residual : word r 14 = FinalLayout.statePtr v .x := by
    apply shape.regs.residual.trans
    apply (shape.memory.fields 136 64 ⟨by decide,by decide⟩).symm.trans
    change memLoad m (Entry.model a.call + 136) 64 = _
    rw [model]; exact g.load_x
  have nn : ∀ f, FinalLayout.statePtr v f ≠ 0 := fun f => (owned f).1
  exact FinalLayout.finalInput g nn shape (FinalLayout.callSp v) model residual (FinalLayout.covered v layout nn)

end ProvableZdr.Llama2c.Parts.Forward
