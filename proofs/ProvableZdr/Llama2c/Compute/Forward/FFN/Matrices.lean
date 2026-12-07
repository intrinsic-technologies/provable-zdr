import ProvableZdr.Llama2c.Compute.Forward.FFN.Quantize
import ProvableZdr.Llama2c.Compute.Forward.Projection.Hidden.Pair

namespace ProvableZdr.Llama2c.Compute.Forward.FFN
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Projection
open Heads.Layer
private noncomputable abbrev img := Img.image
private abbrev gate := Hidden.Site.gate

def mat (site : Hidden.Site) (v : Regs) (m : KernelData) (layer : Nat) (file q scale : BitVec 64) : Matrix :=
  ⟨site.kind,layer,file,q,scale,memLoad m (word v 4+112) 64,
    memLoad m (Scores.model v m+site.weightField) 64+memLoad m (word v 4+208) 64,
    memLoad m (Scores.model v m+site.outputField) 64,word v 4⟩

def gateSpill (sp : BitVec 64) : List Range := [(sp+112,8)]
def gateFrame (sp : BitVec 64) (g : Matrix) := gateSpill sp ++ g.writes

structure Matrices (v : Regs) (m : KernelData) (layer : Nat) (file q scale : BitVec 64) (W : List Range) : Prop where
  count : memLoad m (word v 4+272) 32=11008
  modelSlot : Outside (word v 4+56,8) W
  offsetSlot : Outside (word v 4+208,8) W
  countSlot : Outside (word v 4+272,4) W
  model : Outside (Scores.model v m,264) W
  spillModel : Outside (Scores.model v m,264) (gateSpill (word v 4))
  forEach : ∀ site, MemoryPre img.code Img.place_matmul m (mat site v m layer file q scale)
  desc : Outside (memLoad m (word v 4+112) 64,16) W
  weights : ∀ site, Outside ((mat site v m layer file q scale).weightDesc,16) W
  group : Outside (Matmul.groupSize Img.place_matmul,4) W
  gateInput : Outside (memLoad m (word v 4+112) 64,16) (gateSpill (word v 4))
  gateWeights : Outside ((mat .gate v m layer file q scale).weightDesc,16) (gateSpill (word v 4))
  gateGroup : Outside (Matmul.groupSize Img.place_matmul,4) (gateSpill (word v 4))
  upModel : Outside (Scores.model v m,176) (gateFrame (word v 4) (mat .gate v m layer file q scale))
  upInput : Outside (memLoad m (word v 4+112) 64,16) (gateFrame (word v 4) (mat .gate v m layer file q scale))
  upWeights : Outside ((mat .up v m layer file q scale).weightDesc,16) (gateFrame (word v 4) (mat .gate v m layer file q scale))
  upGroup : Outside (Matmul.groupSize Img.place_matmul,4) (gateFrame (word v 4) (mat .gate v m layer file q scale))
  stackApart : NumDisjoint (word v 4,276) ((mat .gate v m layer file q scale).out,44032)

/-- Identify both concrete matrices and establish the linked matmul inputs
    from the model and stack before attention. The gate spills R15 before
    loading its own descriptor and destination from the transformer. -/
theorem Matrices.ready {v m a k pos layer file q scale W} (p : Matrices v m layer file q scale W)
    (r : HiddenInput v a m k pos) (f : KeptBytes m k W) (stack : Readable m (word v 4) 280)
    (model : Readable m (Scores.model v m) 264) (spill : Writable img.code m (word v 4+112) 8) :
    Hidden.PairSpace a k layer file q scale ∧
    gate.matrix a k layer file q scale=mat .gate v m layer file q scale ∧
    Hidden.upMatrix a k layer file q scale=mat .up v m layer file q scale := by
  have inj := (p.forEach .gate).injective
  have read (i len : Nat) (fit : Fits i len 280) := fit.read stack
  have base : gate.base a k=Scores.model v m := by
    change memLoad k (word a 4+56) 64=_; rw [r.sp]
    exact f.load_disj (a:=word v 4+56) (n:=64) inj (read 56 8 ⟨by decide,by decide⟩).1 p.modelSlot
  have delta : gate.offset a k=memLoad m (word v 4+208) 64 := by
    change memLoad k (word a 4+208) 64=_; rw [r.sp]
    exact f.load_disj (a:=word v 4+208) (n:=64) inj (read 208 8 ⟨by decide,by decide⟩).1 p.offsetSlot
  have frame : KeptBytes k (gate.caller a k) (gateSpill (word v 4)) := by
    rw [← r.sp]; exact KeptBytes.store ..
  have field (i : Nat) (fit : Fits i 8 264) :=
    p.model.field f inj model (bits:=64) fit
  have afterSpill (i : Nat) (fit : Fits i 8 264) :=
    (p.spillModel.field frame (inj.of_space f.space) (f.readable model) (bits:=64) fit).trans (field i fit)
  have g : gate.matrix a k layer file q scale=mat .gate v m layer file q scale := by
    change (⟨_,_,_,_,_,word a 15,memLoad (gate.caller a k) (gate.base a k+96) 64+gate.offset a k,
      memLoad (gate.caller a k) (gate.base a k+160) 64,word a 4⟩ : Matrix)=_
    rw [base,delta,r.descriptor,r.sp,show memLoad (gate.caller a k) (Scores.model v m+96) 64=_ from afterSpill 96 ⟨by decide,by decide⟩,
      show memLoad (gate.caller a k) (Scores.model v m+160) 64=_ from afterSpill 160 ⟨by decide,by decide⟩]; rfl
  have u : Hidden.upMatrix a k layer file q scale=mat .up v m layer file q scale := by
    unfold Hidden.upMatrix; rw [base,delta,r.descriptor,r.sp,
      show memLoad k (Scores.model v m+112) 64=_ from field 112 ⟨by decide,by decide⟩,
      show memLoad k (Scores.model v m+168) 64=_ from field 168 ⟨by decide,by decide⟩]; rfl
  have setup : Hidden.Setup .gate a k := by
    refine ⟨?_,?_,?_,?_,?_,fun _ => r.sp.symm ▸ f.writable spill⟩
    · rw [r.sp]; simpa using f.readable (read 0 276 ⟨by decide,by decide⟩)
    · rw [r.sp]; exact (f.load_disj (a:=word v 4+272) (n:=32) inj (read 272 4 ⟨by decide,by decide⟩).1 p.countSlot).trans p.count
    · rw [r.dim]; rfl
    · change Readable k (gate.base a k+160) 8; rw [base]; exact f.readable ((⟨by decide,by decide⟩ : Fits 160 8 264).read model)
    · change Readable k (gate.base a k+96) 8; rw [base]; exact f.readable ((⟨by decide,by decide⟩ : Fits 96 8 264).read model)
  have gs : gate.spills a=gateSpill (word v 4) := by change gateSpill (word a 4)=_; rw [r.sp]
  have gw : Hidden.gateWrites a (gate.matrix a k layer file q scale)=gateFrame (word v 4) (mat .gate v m layer file q scale) := by
    unfold Hidden.gateWrites gateFrame; rw [gs,g]
  have prem (site : Hidden.Site) := (p.forEach site).after f p.desc (p.weights site) p.group
  refine ⟨⟨setup,?_,g.symm ▸ prem .gate,u.symm ▸ prem .up,?_,?_,?_,?_,?_,?_,?_,?_⟩,g,u⟩
  · rw [base]; simpa using f.readable ((⟨by decide,by decide⟩ : Fits 0 176 264).read model)
  · rw [g,gs]; exact p.gateInput
  · rw [g,gs]; exact p.gateWeights
  · rw [gs]; exact p.gateGroup
  · rw [base,gw]; exact p.upModel
  · rw [u,gw]; exact p.upInput
  · rw [u,gw]; exact p.upWeights
  · rw [gw]; exact p.upGroup
  · rw [r.sp,g]; exact p.stackApart

end ProvableZdr.Llama2c.Compute.Forward.FFN
