import ProvableZdr.Llama2c.Compute.Forward.QKV.Rotary
import ProvableZdr.Llama2c.Compute.Forward.Cache.Preserve

namespace ProvableZdr.Llama2c.Compute.Forward.QKV
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
set_option maxRecDepth 18000
set_option maxHeartbeats 800000
open Scores (atBlock)
open Projection (Outside)
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward

/-- Register arguments used to state the cache memory layout at block 28.
    RBX supplies the head width and RBP the key vector after rotary. -/
def cacheArgs (v : Regs) (m : KernelData) : Regs :=
  (v.set 3 ⟨64,128⟩).set 5 ⟨64,memLoad m (model v m+216) 64⟩

def rotatedWrites (v : Regs) (m : KernelData) (layer : Nat) (file q scale : BitVec 64) :=
  writes v m layer file q scale ++ Rope.Rotation.exactWrites (buffers v m)

structure Input (v : Regs) (m : KernelData) (layer pos : Nat) (file q scale : BitVec 64) : Prop where
  query : QueryInput v m layer file q scale
  key : Operand .key v m layer file q scale (queryWrites v m layer file q scale)
  value : Operand .value v m layer file q scale (throughKey v m layer file q scale)
  keepPtr : Outside (word v 4+112,8) ((matrix .key v m layer file q scale).writes ++ (matrix .value v m layer file q scale).writes)
  keepOffset : Outside (word v 4+208,8) ((matrix .key v m layer file q scale).writes ++ (matrix .value v m layer file q scale).writes)
  width : memLoad m (word v 4+8) 32=128
  keepWidth : Outside (word v 4+8,4) (writes v m layer file q scale)
  rotation : RotationInput v m pos (writes v m layer file q scale)
  ctrl : Rope.Powf.DefaultControl v

structure CacheInput (v : Regs) (m : KernelData) (layer pos : Nat) (file q scale : BitVec 64) : Prop where
  buffers : Cache.Buffers (cacheArgs v m) m layer pos
  settings : Cache.Settings (cacheArgs v m) m layer pos
  selection : Cache.SelectionInput (cacheArgs v m) m layer pos
  stable : Cache.Stable (cacheArgs v m) m (rotatedWrites v m layer file q scale)
  descriptor : Outside (word v 4+112,8) (Cache.installedWrites (cacheArgs v m) m layer pos)
  offset : Outside (word v 4+208,8) (Cache.installedWrites (cacheArgs v m) m layer pos)

structure HeadInputs (v w : Regs) (m n : KernelData) (layer pos : Nat) : Prop where
  sp : word w 4=word v 4
  width : word w 3=128
  bytes : word w 9=512
  cursor : word w 14=0
  count : memLoad n (word v 4+72) 32=0
  group : memLoad n (word v 4+44) 32=32
  dim : memLoad n (word v 4+276) 32=4096
  residual : memLoad n (word v 4+264) 64=word v 14
  cacheLayer : memLoad n (word v 4+128) 64=Cache.index layer
  position : memLoad n (word w 4+76) 32=BitVec.ofNat 32 pos
  model : Scores.model w n=QKV.model v m
  desc : memLoad n (word v 4+112) 64=word v 5
  offset : memLoad n (word v 4+208) 64=delta layer
  keys : ∀ h<32, Scores.firstKey w n h+BitVec.ofNat 64 (16384*pos)=Cache.keyAt (cacheArgs v m) m layer pos+BitVec.ofNat 64 (512*h)
  values : ∀ h<32, Head.headValues w n h+BitVec.ofNat 64 (16384*pos)=Cache.valueAt (cacheArgs v m) m layer pos+BitVec.ofNat 64 (512*h)
  fields : ∀ (off bits : Nat), Fits off (bits/8) 264 →
    memLoad n (Scores.model w n+BitVec.ofNat 64 off) bits=memLoad m (QKV.model v m+BitVec.ofNat 64 off) bits
  df : w[22]=v[22]
  controls : savedControls w=savedControls v

def toHeadsWrites (v : Regs) (m : KernelData) (layer pos : Nat) (file q scale : BitVec 64) :=
  rotatedWrites v m layer file q scale ++ Cache.installedWrites (cacheArgs v m) m layer pos

/-- Both cache rows are byte-exact against the intermediate machine memory
    after rotation. Projection has already written the unrotated value vector. -/
def CacheContents (v w : Regs) (m n : KernelData) (layer pos : Nat) : Prop :=
  ∃ a k, StepsLe img (100847799+(counts 32).length+602112) (atBlock 28 (b28 π) v m) (atBlock 40 (b40 π) a k) ∧
    Rope.Rotation.Registers (buffers v m) 2048 a ∧ StepsLe img 131186 (atBlock 40 (b40 π) a k) (atBlock 46 (b46 π) w n) ∧
    (∀ i<16384, memByte n (Cache.keyAt (cacheArgs v m) m layer pos+BitVec.ofNat 64 i)=memByte k ((buffers v m).k+BitVec.ofNat 64 i)) ∧
    ∀ i<16384, memByte n (Cache.valueAt (cacheArgs v m) m layer pos+BitVec.ofNat 64 i)=memByte k (Cache.sourceV (cacheArgs v m) m+BitVec.ofNat 64 i)

/-- Execute all three QKV matrices, the 2,048 rotations and both linked cache
    copies. At head zero the score and value loops address the installed row
    at this position, and the saved residual and descriptor refer to block 28. -/
theorem install {v m layer pos file q scale} (p : Input v m layer pos file q scale)
    (c : CacheInput v m layer pos file q scale) :
    ∃ w n, StepsLe img 101581111 (atBlock 28 (b28 π) v m) (atBlock 46 (b46 π) w n) ∧
      HeadInputs v w m n layer pos ∧ CacheContents v w m n layer pos ∧ KeptBytes m n (toHeadsWrites v m layer pos file q scale) := by
  obtain ⟨a,k,rot,r,control,df,x,ptr,offset,f⟩ := rotary p.query p.key p.value p.keepPtr p.keepOffset p.width p.keepWidth p.rotation p.ctrl
  have sp0 : word (cacheArgs v m) 4=word v 4 := by simp [word,cacheArgs]
  have key0 : word (cacheArgs v m) 5=memLoad m (model v m+216) 64 := by
    unfold word cacheArgs; rw [Vector.getElem_set_self]; rfl
  have dir : (cacheArgs v m)[22]=v[22] := by simp [cacheArgs]
  have model0 : Cache.model (cacheArgs v m) m=model v m := by unfold Cache.model model; rw [sp0]
  obtain ⟨buf,s,i,addr⟩ := Cache.preserve c.buffers c.settings c.selection f c.stable (r.sp.trans sp0.symm)
    (r.key.trans key0.symm) r.head r.dim (df.trans dir.symm)
  obtain ⟨w,n,copy,inst,select,g⟩ := Cache.select buf s i
  rw [addr.frame] at g
  have sp : word a 4=word v 4 := r.sp
  have map := p.query.kernel.injective
  have fields (off bits : Nat) (fit : Fits off (bits/8) 264) :
      memLoad n (Scores.model w n+BitVec.ofNat 64 off) bits=memLoad m (model v m+BitVec.ofNat 64 off) bits := by
    apply (select.fields off bits fit).trans
    rw [addr.model,← model0]
    exact c.stable.model.field f map c.buffers.origin.model fit
  have xn : memLoad n (word v 4+264) 64=word v 14 := by rw [← sp,inst.residual,sp]; exact x
  have contents : CacheContents v w m n layer pos := by
    refine ⟨a,k,rot,r,copy,?_,?_⟩
    · intro j hj; have h := inst.key j hj; rw [addr.key,r.key] at h; exact h
    · intro j hj; have h := inst.value j hj; rw [addr.row,addr.value] at h; exact h
  exact ⟨w,n,(rot.trans copy).mono (by decide),⟨inst.sp.trans sp,inst.width,inst.bytes,inst.cursor,sp ▸ inst.count,
    sp ▸ inst.groups,sp ▸ inst.dim,xn,sp ▸ inst.layerIndex,select.position,(select.model.trans addr.model).trans model0,
    (g.load_disj (a:=word v 4+112) (n:=64) (map.of_space f.space) (p.query.stack.readAt 112 8 (by decide) (by decide)).1 c.descriptor).trans ptr,
    (g.load_disj (a:=word v 4+208) (n:=64) (map.of_space f.space) (p.query.stack.readAt 208 8 (by decide) (by decide)).1 c.offset).trans offset,
    fun h hi => (select.keys h hi).trans (congrArg (·+BitVec.ofNat 64 (512*h)) addr.key),
    fun h hi => (select.values h hi).trans (congrArg (·+BitVec.ofNat 64 (512*h)) addr.row),
    fields,inst.df.trans df,inst.controls.trans control⟩,contents,f.trans g⟩

end ProvableZdr.Llama2c.Compute.Forward.QKV
