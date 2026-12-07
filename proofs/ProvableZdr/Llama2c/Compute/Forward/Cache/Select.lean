import ProvableZdr.Llama2c.Compute.Forward.Cache.Run
import ProvableZdr.Llama2c.Compute.Forward.Head.Entry

namespace ProvableZdr.Llama2c.Compute.Forward.Cache
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxHeartbeats 800000
private noncomputable abbrev π := Img.place_forward

def installedWrites (v : Regs) (m : KernelData) (layer pos : Nat) :=
  beforeHeads v m layer pos ++ headWrites (word v 4)

structure SelectionInput (v : Regs) (m : KernelData) (layer pos : Nat) : Prop where
  position : memLoad m (word v 4+76) 32=BitVec.ofNat 32 pos
  keepPosition : Projection.Outside (word v 4+76,4) (installedWrites v m layer pos)
  keepModel : Projection.Outside (word v 4+56,8) (installedWrites v m layer pos)
  keepFields : Projection.Outside (Cache.model v m,264) (installedWrites v m layer pos)

structure Selected (v w : Regs) (m n : KernelData) (layer pos : Nat) : Prop where
  position : memLoad n (word w 4+76) 32=BitVec.ofNat 32 pos
  model : Scores.model w n=Cache.model v m
  fields : ∀ (i bits : Nat), Fits i (bits/8) 264 →
    memLoad n (Scores.model w n+BitVec.ofNat 64 i) bits=memLoad m (Cache.model v m+BitVec.ofNat 64 i) bits
  keys : ∀ h<32, Scores.firstKey w n h+BitVec.ofNat 64 (16384*pos)=keyAt v m layer pos+BitVec.ofNat 64 (512*h)
  values : ∀ h<32, Head.headValues w n h+BitVec.ofNat 64 (16384*pos)=valueAt v m layer pos+BitVec.ofNat 64 (512*h)

/-- Each head's last key and value address selects its 512-byte slice in
    the two just-installed rows. Both position representations refer to the
    same token, and the transformer and its cache pointers survive both copies. -/
theorem select {v m layer pos} (p : Buffers v m layer pos) (s : Settings v m layer pos) (i : SelectionInput v m layer pos) :
    ∃ w n, StepsLe Img.image 131186 (atBlock 40 (b40 π) v m) (atBlock 46 (b46 π) w n) ∧
      Installed v w m n layer pos ∧ Selected v w m n layer pos ∧ KeptBytes m n (installedWrites v m layer pos) := by
  obtain ⟨w,n,go,r,f⟩ := run p s
  have position : memLoad n (word w 4+76) 32=BitVec.ofNat 32 pos := by
    rw [r.sp]; exact (f.load_disj (a:=word v 4+76) (n:=32) p.origin.injective (p.stack.readAt 76 4 (by decide) (by decide)).1 i.keepPosition).trans i.position
  have model : Scores.model w n=Cache.model v m := by
    unfold Scores.model; rw [r.sp]
    exact f.load_disj (a:=word v 4+56) (n:=64) p.origin.injective (p.stack.readAt 56 8 (by decide) (by decide)).1 i.keepModel
  have fields (off bits : Nat) (fit : Fits off (bits/8) 264) :
      memLoad n (Scores.model w n+BitVec.ofNat 64 off) bits=memLoad m (Cache.model v m+BitVec.ofNat 64 off) bits := by
    rw [model]; exact i.keepFields.field f p.origin.injective p.origin.model fit
  have offsets (h : Nat) : (Scores.rowIndex w n h <<< 2)+BitVec.ofNat 64 (16384*pos)=byteIndex layer pos+BitVec.ofNat 64 (512*h) := by
    unfold Scores.rowIndex; rw [r.sp,r.layerIndex,BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 2=BitVec.ofNat 64 4 by rfl]
    unfold index byteIndex; rw [← BitVec.ofNat_add,← BitVec.ofNat_mul,← BitVec.ofNat_add,← BitVec.ofNat_add]; congr 1; omega
  have swap (a b c : BitVec 64) : a+(b+c)=(b+a)+c := by rw [← BitVec.add_assoc,BitVec.add_comm a b]
  refine ⟨w,n,go,r,⟨position,model,fields,?_,?_⟩,f⟩
  · intro h _; unfold Scores.firstKey keyAt
    rw [show memLoad n (Scores.model w n+248) 64=_ from fields 248 64 ⟨by decide,by decide⟩,
      BitVec.add_assoc,offsets]; exact swap ..
  · intro h _; unfold Head.headValues valueAt
    rw [show memLoad n (Scores.model w n+256) 64=_ from fields 256 64 ⟨by decide,by decide⟩,
      BitVec.add_assoc,offsets,BitVec.add_assoc]; rfl

end ProvableZdr.Llama2c.Compute.Forward.Cache
