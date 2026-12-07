import ProvableZdr.Llama2c.Compute.Forward.SavedWord
import ProvableZdr.Llama2c.Compute.Forward.Projection.Hidden
import ProvableZdr.Llama2c.Compute.Forward.Projection.Preserve
import ProvableZdr.Llama2c.Compute.Forward.Projection.CallerStack

namespace ProvableZdr.Llama2c.Compute.Forward.Projection.Hidden
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

/-- The up projection's operands expressed before the gate projection runs. -/
def upMatrix (v : Regs) (m : KernelData) (layer : Nat) (file q scale : BitVec 64) : Matrix :=
  ⟨.up,layer,file,q,scale,word v 15,
    memLoad m (Site.gate.base v m+112) 64 + Site.gate.offset v m,
    memLoad m (Site.gate.base v m+168) 64,word v 4⟩

def gateWrites (v : Regs) (g : Matrix) := Site.gate.spills v ++ g.writes

structure PairSpace (v : Regs) (m : KernelData) (layer : Nat) (file q scale : BitVec 64) : Prop where
  gateSetup : Setup .gate v m
  transform : Readable m (Site.gate.base v m) 176
  gate : MemoryPre Img.image.code Img.place_matmul m (Site.gate.matrix v m layer file q scale)
  up : MemoryPre Img.image.code Img.place_matmul m (upMatrix v m layer file q scale)
  gateInput : Outside ((Site.gate.matrix v m layer file q scale).inputDesc,16) (Site.gate.spills v)
  gateWeights : Outside ((Site.gate.matrix v m layer file q scale).weightDesc,16) (Site.gate.spills v)
  gateGroup : Outside (Matmul.groupSize Img.place_matmul,4) (Site.gate.spills v)
  transformerApart : Outside (Site.gate.base v m,176) (gateWrites v (Site.gate.matrix v m layer file q scale))
  upInput : Outside ((upMatrix v m layer file q scale).inputDesc,16) (gateWrites v (Site.gate.matrix v m layer file q scale))
  upWeights : Outside ((upMatrix v m layer file q scale).weightDesc,16) (gateWrites v (Site.gate.matrix v m layer file q scale))
  upGroup : Outside (Matmul.groupSize Img.place_matmul,4) (gateWrites v (Site.gate.matrix v m layer file q scale))
  stackApart : NumDisjoint (word v 4,276) ((Site.gate.matrix v m layer file q scale).out,44032)

structure HiddenVectors (v w : Regs) (g u : Matrix) (delta : BitVec 64) : Prop where
  sp : word w 4 = word v 4
  size : word w 3 = 11008
  first : word w 5 = g.out
  second : word w 15 = u.out
  width : word w 12 = word v 12
  offset : word w 13 = delta
  x : word w 14 = word v 14
  controls : savedControls w = savedControls v

private theorem spillDimension {v m} (h : Setup .gate v m) (map : AllInjective m) :
    memLoad (Site.gate.caller v m) (word v 4+272) 32 = 11008 := by
  have h1 := toNat_add_ofNat h.stack.1 (by decide : 112 < 276)
  have h2 := toNat_add_ofNat h.stack.1 (by decide : 272 < 276)
  change (word v 4+112).toNat = (word v 4).toNat+112 at h1
  change (word v 4+272).toNat = (word v 4).toNat+272 at h2
  have rd : Readable m (word v 4+272) 4 := (⟨by decide,by decide⟩ : Fits 272 4 276).read h.stack
  have wr := h.spill rfl
  apply Eq.trans _ h.hidden
  apply memLoad_memStore_apart_kernel m (word v 15) rd.1
  apply map.apart rd.1 wr.1
  right
  change (word v 4+112).toNat+8 ≤ (word v 4+272).toNat
  omega

/-- Execute both matmuls consecutively. All mapping, descriptor and separation
    premises refer to the memory at block 131. The up call recovers its actual
    input descriptor from the word that the gate call spilled at RSP+112. -/
theorem pairWithSpill {v m layer file q scale} (p : PairSpace v m layer file q scale) (mx : MxcsrMasked v) :
    ∃ w n, StepsLe Img.image 180685440 (atBlock 131 (b131 Img.place_forward) v m)
        (atBlock 133 (b133 Img.place_forward) w n) ∧
      HiddenVectors v w (Site.gate.matrix v m layer file q scale) (upMatrix v m layer file q scale) (Site.gate.offset v m) ∧
      KeptBytes m n (gateWrites v (Site.gate.matrix v m layer file q scale) ++ (upMatrix v m layer file q scale).writes) ∧
      SavedWord n (word v 4+112) (word v 15) (upMatrix v m layer file q scale).writes := by
  let g := Site.gate.matrix v m layer file q scale
  let u := upMatrix v m layer file q scale
  have spill : KeptBytes m (Site.gate.caller v m) (Site.gate.spills v) := KeptBytes.store ..
  have gate := p.gate.after spill p.gateInput p.gateWeights p.gateGroup
  obtain ⟨a,k,first,sp,gl,frame,callFrame⟩ := run .gate p.gateSetup gate mx
  have base : word a 3 = Site.gate.base v m := gl.bx
  have delta : word a 13 = Site.gate.offset v m := gl.offset
  have stack := p.gateSetup.stack
  have stack1 := spill.readable stack
  have ptr : memLoad k (word a 4+112) 64 = word v 15 := by
    rw [sp]
    refine (gate.callerLoad callFrame stack1 (off := 112) (bits := 64) ⟨by decide,by decide⟩ p.stackApart).trans ?_
    exact memLoad_memStore_kernel Img.image.code m (word v 4+112) (by decide) (by decide) (word v 15) (p.gateSetup.spill rfl)
  have dim : memLoad k (word a 4+272) 32 = 11008 := by
    rw [sp]
    exact (gate.callerLoad callFrame stack1 (off := 272) (bits := 32) ⟨by decide,by decide⟩ p.stackApart).trans
      (spillDimension p.gateSetup p.gate.injective)
  have field (off : Nat) (fits : off+8≤176) :
      memLoad k (word a 3+BitVec.ofNat 64 off) 64 = memLoad m (Site.gate.base v m+BitVec.ofNat 64 off) 64 := by
    rw [base]
    exact p.transformerApart.field frame p.gate.injective p.transform ⟨by decide,fits⟩
  have matrix : Site.up.matrix a k layer file q scale = u := by
    have dest : memLoad k (word a 3+168) 64 = memLoad m (Site.gate.base v m+168) 64 := field 168 (by decide)
    have desc : memLoad k (word a 3+112) 64 = memLoad m (Site.gate.base v m+112) 64 := field 112 (by decide)
    change Matrix.mk .up layer file q scale (memLoad k (word a 4+112) 64)
      (memLoad k (word a 3+112) 64+word a 13) (memLoad k (word a 3+168) 64) (word a 4) = _
    rw [ptr,desc,dest,delta,sp]
    rfl
  have setup : Setup .up a k := by
    refine ⟨sp.symm ▸ frame.readable stack,dim,(congrArg (BitVec.setWidth 32) gl.width).trans p.gateSetup.model,?_,?_,by intro h; cases h⟩
    · change Readable k (word a 3+168) 8
      rw [base]; exact frame.readable ((⟨by decide,by decide⟩ : Fits 168 8 176).read p.transform)
    · change Readable k (word a 3+112) 8
      rw [base]; exact frame.readable ((⟨by decide,by decide⟩ : Fits 112 8 176).read p.transform)
  have ready := p.up.after frame p.upInput p.upWeights p.upGroup
  have next : MemoryPre Img.image.code Img.place_matmul k (Site.up.matrix a k layer file q scale) := by rw [matrix]; exact ready
  obtain ⟨w,n,second,sp2,ul,_,writes⟩ := run .up setup next (MxcsrMasked.of_saved gl.controls mx)
  rw [matrix] at ul writes
  refine ⟨w,n,(first.trans second).mono (by decide),?_,frame.trans writes,⟨k,p.gate.injective.of_space frame.space,frame.readable ((⟨by decide,by decide⟩ : Fits 112 8 276).read stack),sp ▸ ptr,writes⟩⟩
  exact ⟨sp2.trans sp,ul.bx,ul.bp.trans gl.bp,ul.r15,ul.width.trans gl.width,ul.offset.trans delta,
    ul.x.trans gl.x,ul.controls.trans gl.controls⟩

theorem pair {v m layer file q scale} (p : PairSpace v m layer file q scale) (mx : MxcsrMasked v) :
    ∃ w n, StepsLe Img.image 180685440 (atBlock 131 (b131 Img.place_forward) v m)
        (atBlock 133 (b133 Img.place_forward) w n) ∧
      HiddenVectors v w (Site.gate.matrix v m layer file q scale) (upMatrix v m layer file q scale) (Site.gate.offset v m) ∧
      KeptBytes m n (gateWrites v (Site.gate.matrix v m layer file q scale) ++ (upMatrix v m layer file q scale).writes) := by
  obtain ⟨w,n,step,live,frame,_⟩ := pairWithSpill p mx
  exact ⟨w,n,step,live,frame⟩

end ProvableZdr.Llama2c.Compute.Forward.Projection.Hidden
