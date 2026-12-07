import ProvableZdr.Llama2c.ChatLoop.ComputeGeometry
import ProvableZdr.Llama2c.Parts.Forward

namespace ProvableZdr.Llama2c.Parts.Forward.FinalLayout
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.Calls
open Compute Compute.Forward
open Compute.Forward.Projection (Outside)

set_option maxRecDepth 24000

open Llama2c.ChatLoop
open Llama2c.ChatLoop.HqFault
open Spec
open Parts.Forward (PositionVisit)
variable {l : Launch} (v : PositionVisit l)
noncomputable abbrev top := mainBase v.entry + 968
noncomputable abbrev statePtr (f : ProvableZdr.Llama2c.RunState.Field) :=
  memLoad v.store ((mainBase v.entry + 80 + 136) + BitVec.ofNat 64 f.offset) 64
noncomputable abbrev weightPtr (a : ProvableZdr.Llama2c.MapWeights.Allocation) :=
  let off := match a with
    | .embedding => 8
    | .descriptor f => ProvableZdr.Llama2c.MapWeights.member f
  memLoad v.store ((mainBase v.entry + 80 + 32) + BitVec.ofNat 64 off) 64

theorem geom {m} (g : v.geometryAt m) :
    ChatZoneGeom m (top v) v.buffers.file (weightPtr v) (statePtr v) := by
  rcases g with ⟨a,b,c,d,e,f,g,h,i,j,k,n,o,p,q,r,s,t,u,x,y,z,A,B,C⟩
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,n,o,p,q,r,s,t,u,x,y,z,A,B,C⟩

theorem callSp : Entry.sp v.activation.call = ChatZoneGeom.sp (top v) :=
  ChatZoneGeom.sp_eq_entrySp v.selected.stack

theorem callModel : Entry.model v.activation.call = ChatZoneGeom.tr (top v) := by
  rw [ChatZoneGeom.tr_eq_mainBase]
  change memLoad v.store (word v.regs 4 + 24) 64 = _
  rw [v.selected.stack]
  exact v.memory.transformer.trans (chatTrObj_of_cut v.cut)

end ProvableZdr.Llama2c.Parts.Forward.FinalLayout
