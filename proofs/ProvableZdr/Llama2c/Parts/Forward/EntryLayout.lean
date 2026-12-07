import ProvableZdr.Llama2c.Parts.Forward.EntryCopy.Entry

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Parts.Forward Compute.Forward

/-- Bound the ChatLoop.position and establish controls and entry disjointness. -/
theorem entryLayout {l : Launch} (v : PositionVisit l)
    (geo : v.geometryAt v.store) :
    let a := v.activation
    a.pos < 512 ∧ Rope.Powf.DefaultControl a.call.args ∧
      Projection.Outside (Entry.sp a.call, 368) (Entry.copyWrites a.call) ∧
      Projection.Outside (Entry.model a.call, 264) (Entry.writes a.call a.pos) := by
  have pos : v.activation.pos = v.pos := v.selected.position
  have controls : savedControls v.activation.call.args = savedControls (chatCaller v.entry).args :=
    ForwardSite.controls.trans v.selected.controls
  exact ⟨pos ▸ v.limit, (congrArg Prod.snd controls).trans v.cut.extra.control,
    (EntryCopy.entryCopyLayout v geo).2⟩

end ProvableZdr.Llama2c.Parts.Forward
