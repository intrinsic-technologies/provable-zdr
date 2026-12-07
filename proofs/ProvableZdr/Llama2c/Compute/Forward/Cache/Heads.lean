import ProvableZdr.Llama2c.Compute.Forward.Cache.Pair
import ProvableZdr.Llama2c.Musl.Fmt.Region

namespace ProvableZdr.Llama2c.Compute.Forward.Cache
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward
set_option maxRecDepth 20000

def headWrites (sp : BitVec 64) : List Range := [(sp+72,4),(sp+44,4),(sp+276,4),(sp+264,8)]
def headMem (m : KernelData) (sp x : BitVec 64) :=
  memStore (memStore (memStore (memStore m (sp+72) (0 : BitVec 32)) (sp+44) (32 : BitVec 32))
    (sp+276) (4096 : BitVec 32)) (sp+264) x

structure HeadStart (v w : Regs) (m n : KernelData) : Prop where
  sp : word w 4=word v 4
  width : word w 3=128
  headBytes : word w 9=512
  index : word w 14=0
  count : memLoad n (word v 4+72) 32=0
  groups : memLoad n (word v 4+44) 32=32
  dim : memLoad n (word v 4+276) 32=4096
  x : memLoad n (word v 4+264) 64=word v 14
  df : w[22]=v[22]
  controls : savedControls w=savedControls v

/-- Leave the cache copies and initialize head zero. The stored width and
    residual pointer at RSP+276 and RSP+264 are recovered after all 32 heads. -/
theorem heads {v m} (stack : Musl.Fmt.Region m (word v 4) 280) (model : Readable m (word v 15+12) 4)
    (heads : memLoad m (word v 15+12) 32=32) (width : memLoad m (word v 4+8) 32=128)
    (bytes : memLoad m (word v 4+240) 64=512) (dim : word v 12=4096) :
    ∃ w, StepsLe img 18 (atBlock 44 (b44 π) v m) (atBlock 46 (b46 π) w (headMem m (word v 4) (word v 14))) ∧
      HeadStart v w m (headMem m (word v 4) (word v 14)) ∧
      KeptBytes m (headMem m (word v 4) (word v 14)) (headWrites (word v 4)) := by
  let sp := word v 4
  let k := memStore m (sp+72) (0 : BitVec 32)
  let n := memStore k (sp+44) (32 : BitVec 32)
  let t := memStore n (sp+276) (4096 : BitVec 32)
  let z := memStore t (sp+264) (word v 14)
  have sk : Musl.Fmt.Region k sp 280 := stack.store ..
  have sn : Musl.Fmt.Region n sp 280 := sk.store ..
  have st : Musl.Fmt.Region t sp 280 := sn.store ..
  have r8 := stack.readAt 8 4 (by decide) (by decide)
  have w72 := stack.writeAt 72 4 (by decide) (by decide)
  have r56 := sk.readAt 56 8 (by decide) (by decide)
  have w44 := sk.writeAt 44 4 (by decide) (by decide)
  change Readable m (sp+8) 4 at r8
  change Writable img.code m (sp+72) 4 at w72
  change Readable k (sp+56) 8 at r56
  change Writable img.code k (sp+44) 4 at w44
  have positive : (let f:=testFlags ((32 : BitVec 32) &&& 32); f.ZF.getD false || (f.SF.getD false != f.OF.getD false))=false := by decide
  have first : ∃ a, (atBlock 44 (b44 π) v m).blockStep img=.next (atBlock 45 (b45 π) a n) ∧
      word a 9=128 ∧ a[8].get 64=0 ∧ a[4]=v[4] ∧ a[12]=v[12] ∧ a[14]=v[14] ∧ a[22]=v[22] ∧ savedControls a=savedControls v := by
    simp only [sp,k,word] at r8 w72 r56 w44 model width heads
    unfold atBlock; rw [Thread.blockStep_enter lookup,b44_eval]
    simp only [r8,w72,r56,w44,model,width,heads,positive,↓reduceIte,Bool.false_eq_true,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,init,a9,a8,asp,a12,a14,adf,ac⟩ := first
  have w276 := sn.writeAt 276 4 (by decide) (by decide)
  have r240 := st.readAt 240 8 (by decide) (by decide)
  have keep240 : memLoad t (sp+240) 64=512 := (sn.load_store_apart 240 276 (r:=64) (4096 : BitVec 32)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((sk.load_store_apart 240 44 (r:=64) (32 : BitVec 32)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((stack.load_store_apart 240 72 (r:=64) (0 : BitVec 32)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans bytes))
  have w264 := st.writeAt 264 8 (by decide) (by decide)
  change Writable img.code n (sp+276) 4 at w276
  change Readable t (sp+240) 8 at r240
  change Writable img.code t (sp+264) 8 at w264
  have wd : (word v 12).setWidth 32=4096 := by rw [dim]; rfl
  have second : ∃ w, (atBlock 45 (b45 π) a n).blockStep img=.next (atBlock 46 (b46 π) w z) ∧
      word w 4=sp ∧ word w 3=128 ∧ word w 9=512 ∧ word w 14=0 ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
    simp only [sp,t,word] at w276 w264 r240 keep240 a9 wd
    unfold atBlock; rw [Thread.blockStep_enter lookup,b45_eval]
    simp only [asp,a12,a14,wd,w276,w264,r240,keep240,a9,a8,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨rfl,rfl,rfl,rfl,adf,ac⟩
  obtain ⟨w,setup,ws,w3,w9,w14,wdf,wc⟩ := second
  have keep {k' : KernelData} {a b : Nat} (s : Musl.Fmt.Region k' sp 280) {w r : Nat} (val : BitVec w)
      (ra : a+r/8≤280) (wb : b+w/8≤280) (rp : 0<r/8) (wp : 0<w/8) (apart : a+r/8≤b ∨ b+w/8≤a) :=
    s.load_store_apart a b (r:=r) val ra wb rp wp apart
  have self {k' : KernelData} (s : Musl.Fmt.Region k' sp 280) (i : Nat) {w : Nat} (val : BitVec w)
      (mod : HMod.hMod w 8=0) (le : w≤128) (fit : i+w/8≤280) (pos : 0<w/8) := s.load_store_self i mod le fit pos val
  have c : memLoad z (sp+72) 32=0 := by
    apply Eq.trans (keep (a:=72) (b:=264) st (word v 14) (by decide) (by decide) (by decide) (by decide) (by decide))
    apply Eq.trans (keep (a:=72) (b:=276) sn (4096 : BitVec 32) (by decide) (by decide) (by decide) (by decide) (by decide))
    apply Eq.trans (keep (a:=72) (b:=44) sk (32 : BitVec 32) (by decide) (by decide) (by decide) (by decide) (by decide))
    exact self stack 72 (0 : BitVec 32) (by decide) (by decide) (by decide) (by decide)
  have groups : memLoad z (sp+44) 32=32 := by
    apply Eq.trans (keep (a:=44) (b:=264) st (word v 14) (by decide) (by decide) (by decide) (by decide) (by decide))
    apply Eq.trans (keep (a:=44) (b:=276) sn (4096 : BitVec 32) (by decide) (by decide) (by decide) (by decide) (by decide))
    exact self sk 44 (32 : BitVec 32) (by decide) (by decide) (by decide) (by decide)
  have d : memLoad z (sp+276) 32=4096 := (keep (a:=276) (b:=264) st (word v 14) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (self sn 276 (4096 : BitVec 32) (by decide) (by decide) (by decide) (by decide))
  have one := StepsLe.blockAt lookup init (by decide : max 1 (counts 44).length≤10)
  have two := StepsLe.blockAt lookup setup (by decide : max 1 (counts 45).length≤8)
  exact ⟨w,one.trans two,⟨ws,w3,w9,w14,c,groups,d,self st 264 (word v 14) (by decide) (by decide) (by decide) (by decide),wdf,wc⟩,
    (((KeptBytes.store ..).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)⟩

end ProvableZdr.Llama2c.Compute.Forward.Cache
