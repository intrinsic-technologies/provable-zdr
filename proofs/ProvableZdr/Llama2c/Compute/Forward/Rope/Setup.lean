import ProvableZdr.Llama2c.Compute.Forward.Rope.Position

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Setup
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Prelude.Execution.CallingConvention (mxcsrControlBits)
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def slot (sp : BitVec 64) (offset : Nat) := sp + BitVec.ofNat 64 offset
def footprint (sp : BitVec 64) : List Range := [(sp,72)]
noncomputable def oneAddress (π : Placement) := π.pc code 258+8+(π.rel32 code 7).signExtend 64

theorem oneLinked : oneAddress Img.place_forward = 0x4137a0 ∧ elfBytes.readLE 0x137a0 4 = 0x3f800000 := by
  constructor <;> decide +kernel

structure Stack (cm : CodeMap) (m : KernelData) (sp : BitVec 64) : Prop where
  read : Readable m sp 80
  write : Writable cm m sp 72
  injective : AllInjective m

private theorem addr {cm m sp} (h : Stack cm m sp) {d : Nat} (hd : d < 80) :
    (slot sp d).toNat = sp.toNat+d := toNat_add_ofNat h.read.1 hd

private theorem writable {cm m sp n} (h : Stack cm m sp) (frame : KeptBytes m n (footprint sp))
    (d k : Nat) (endSlot : d+k ≤ 72) : Writable cm n (slot sp d) k := by
  apply frame.writable
  apply h.write.sub <;> rw [addr h (by omega)] <;> omega

private theorem store {cm m sp n} (h : Stack cm m sp) (frame : KeptBytes m n (footprint sp))
    (d : Nat) {w : Nat} (x : BitVec w) (bound : d+w/8 ≤ 72) :
    KeptBytes m (memStore n (slot sp d) x) (footprint sp) := by
  apply frame.extend (KeptBytes.store ..) (List.mem_singleton_self _)
  · rw [addr h (by omega)]; omega
  · rw [addr h (by omega)]; omega
  · exact h.write.1

private theorem freshPos {cm m sp n} (h : Stack cm m sp) (fr : KeptBytes m n (footprint sp)) :
    memLoad n (slot sp 76) 32 = memLoad m (slot sp 76) 32 := by
  apply fr.load_disj h.injective
  · rw [addr h (by decide)]; have := h.read.1; omega
  · intro w hw
    rcases List.mem_singleton.mp hw with rfl
    refine ⟨h.write.1,Or.inr ?_⟩
    change sp.toNat + 72 ≤ (slot sp 76).toNat
    rw [addr h (by decide)]; omega

private theorem otherSlot {cm m sp n} (st : Stack cm m sp) (fr : KeptBytes m n (footprint sp))
    (bits r d : Nat) (x : BitVec 32) (rb : r+bits/8 ≤ 72) (db : d+4 ≤ 72) (apart : r+bits/8 ≤ d ∨ d+4 ≤ r) :
    memLoad (memStore n (slot sp d) x) (slot sp r) bits = memLoad n (slot sp r) bits := by
  have readable : Readable n (slot sp r) (bits/8) := by
    apply fr.readable
    apply st.read.sub <;> rw [addr st (by omega)] <;> omega
  apply memLoad_memStore_apart_kernel n x readable.1
  apply (st.injective.of_space fr.space).apart readable.1 (writable st fr d 4 db).1
  unfold NumDisjoint
  dsimp only
  rw [addr st (by omega),addr st (by omega)]
  omega

def stores (sp : BitVec 64) : List Range := [(sp+64,8),(sp+32,4),(sp+8,4),(sp+24,4)]

/-- Block 32 converts the integer position from the frame, stores its exact binary32
representation at RSP+24, and enters the first of the 2,048 rotation pairs. -/
theorem beginPairsExact {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
    (m : KernelData) (v : Regs) (st : Stack img.code m (word v 4)) {p : Nat} (bound : p < 512)
    (position : memLoad m (slot (word v 4) 76) 32 = BitVec.ofNat 32 p)
    (head : (word v 9).setWidth 32 = 128) (ctrl : mxcsrControlBits (Value.get 32 v[39]) = mxcsrControlBits 0x1f80)
    (one : Readable m (oneAddress π) 4) (loadOne : memLoad m (oneAddress π) 32 = 0x3f800000) :
    ∃ w n, StepsLe img (counts 32).length (block 32 (b32 π) v m) (block 33 (b33 π) w n) ∧
      word w 4 = word v 4 ∧ word w 13 = 0 ∧ word w 3 = 128 ∧ word w 15 = word v 4+296 ∧
      savedControls w = savedControls v ∧ memLoad n (slot (word v 4) 8) 32 = 0x43000000 ∧
      memLoad n (slot (word v 4) 32) 32 = 0x3f800000 ∧ memLoad n (slot (word v 4) 24) 32 = positionBits p ∧
      KeptBytes m n (footprint (word v 4)) ∧ word w 14 = word v 3 ∧ word w 5 = word v 5 ∧ word w 12 = word v 12 ∧
      memLoad n (slot (word v 4) 64) 64 = word v 14 ∧ KeptBytes m n (stores (word v 4)) := by
  let sp := word v 4
  let n1 := memStore m (Value.get 64 v[4]+64) (word v 14)
  let n2 := memStore n1 (Value.get 64 v[4]+32) (0x3f800000 : BitVec 32)
  let n3 := memStore n2 (Value.get 64 v[4]+8) (0x43000000 : BitVec 32)
  have f0 := KeptBytes.refl m (footprint sp)
  have f1 : KeptBytes m n1 (footprint sp) := store st f0 64 _ (by decide)
  have f2 : KeptBytes m n2 (footprint sp) := store st f1 32 _ (by decide)
  have f3 : KeptBytes m n3 (footprint sp) := store st f2 8 _ (by decide)
  have w64 := writable st f0 64 8 (by decide)
  have w32 := writable st f1 32 4 (by decide)
  have w8 := writable st f2 8 4 (by decide)
  have w24 := writable st f3 24 4 (by decide)
  have r76 : Readable n3 (slot sp 76) 4 := by
    apply f3.readable
    apply st.read.sub <;> rw [addr st (by decide)] <;> omega
  have pos := (freshPos st f3).trans position
  have ix : (Value.get 64 v[9]).setWidth 32 = 128 := head
  let flags := cvtsi2sFlags 32 32 (Value.get 32 v[39]) 0 (128 : BitVec 32)
  have hhead : movsStoreSpec 32 (cvtsi2sSpec 32 32 (Value.get 32 v[39]) 0 128) = 0x43000000 :=
    (positionAt (p := 128) ctrl (by decide)).trans (by decide +kernel)
  have hpos := positionAt (mx := mxOr (Value.get 32 v[39]) flags) ((mxcsrControlBits_mxOr ..).trans ctrl) bound
  let n4 := memStore n3 (Value.get 64 v[4]+24) (positionBits p)
  have frame : KeptBytes m n4 (footprint sp) := store st f3 24 _ (by decide)
  obtain ⟨w,step,ptrs⟩ : ∃ w, (block 32 (b32 π) v m).blockStep img = .next (block 33 (b33 π) w n4) ∧
      word w 4 = sp ∧ word w 13 = 0 ∧ word w 3 = 128 ∧ word w 15 = sp+296 ∧ savedControls w = savedControls v ∧ word w 14 = word v 3 ∧ word w 5 = word v 5 ∧ word w 12 = word v 12 := by
    unfold block
    rw [Thread.blockStep_enter lookup,b32_eval]
    dsimp only
    unfold oneAddress at one loadOne
    have mask := maskedControl ctrl
    simp only [one,loadOne,ix,hhead,show movsStoreSpec 32 (movsLoadSpec 32 (0x3f800000 : BitVec 32)) = (0x3f800000 : BitVec 32) from by decide +kernel]
    change Writable img.code m (Value.get 64 v[4]+64) 8 at w64
    change Writable img.code n1 (Value.get 64 v[4]+32) 4 at w32
    change Writable img.code n2 (Value.get 64 v[4]+8) 4 at w8
    change Readable n3 (Value.get 64 v[4]+76) 4 at r76
    change memLoad n3 (Value.get 64 v[4]+76) 32 = _ at pos
    change Writable img.code n3 (Value.get 64 v[4]+24) 4 at w24
    dsimp only [n1,n2,n3,sp,word,slot] at w32 w8 r76 pos w24
    dsimp only [flags] at hpos
    simp only [w64,mask,w32,w8,r76,pos,w24,hpos,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?move,?_⟩
    case move => rfl
    refine ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl⟩
    exact savedControls_mxOr2 rfl rfl
  obtain ⟨spOut,ixOut,hdOut,cosOut,cOut,qOut,kOut,dimOut⟩ := ptrs
  refine ⟨w,n4,StepsLe.blockAt lookup step (by decide : max 1 (counts 32).length ≤ (counts 32).length),spOut,ixOut,hdOut,cosOut,cOut,?_,?_,?_,frame,qOut,kOut,dimOut,?_,
    (((KeptBytes.store ..).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)⟩
  · have original : memLoad n3 (slot sp 8) 32 = 0x43000000 :=
      memLoad_memStore_kernel img.code n2 _ (by decide) (by decide) _ w8
    exact (otherSlot st f3 32 8 24 (positionBits p) (by decide) (by decide) (by decide)).trans original
  · have original : memLoad n2 (slot sp 32) 32 = 0x3f800000 :=
      memLoad_memStore_kernel img.code n1 _ (by decide) (by decide) _ w32
    exact (otherSlot st f3 32 32 24 (positionBits p) (by decide) (by decide) (by decide)).trans
      ((otherSlot st f2 32 32 8 0x43000000 (by decide) (by decide) (by decide)).trans original)
  · exact memLoad_memStore_kernel img.code n3 _ (by decide) (by decide) _ w24
  have original : memLoad n1 (slot sp 64) 64 = word v 14 :=
    memLoad_memStore_kernel img.code m _ (by decide) (by decide) _ w64
  exact (otherSlot st f3 64 64 24 (positionBits p) (by decide) (by decide) (by decide)).trans
    ((otherSlot st f2 64 64 8 0x43000000 (by decide) (by decide) (by decide)).trans
    ((otherSlot st f1 64 64 32 0x3f800000 (by decide) (by decide) (by decide)).trans original))

theorem beginPairsKept {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
    (m : KernelData) (v : Regs) (st : Stack img.code m (word v 4)) {p : Nat} (bound : p < 512)
    (position : memLoad m (slot (word v 4) 76) 32 = BitVec.ofNat 32 p)
    (head : (word v 9).setWidth 32 = 128) (ctrl : mxcsrControlBits (Value.get 32 v[39]) = mxcsrControlBits 0x1f80)
    (one : Readable m (oneAddress π) 4) (loadOne : memLoad m (oneAddress π) 32 = 0x3f800000) :
    ∃ w n, StepsLe img (counts 32).length (block 32 (b32 π) v m) (block 33 (b33 π) w n) ∧
      word w 4 = word v 4 ∧ word w 13 = 0 ∧ word w 3 = 128 ∧ word w 15 = word v 4+296 ∧
      savedControls w = savedControls v ∧ memLoad n (slot (word v 4) 8) 32 = 0x43000000 ∧
      memLoad n (slot (word v 4) 32) 32 = 0x3f800000 ∧ memLoad n (slot (word v 4) 24) 32 = positionBits p ∧
      KeptBytes m n (footprint (word v 4)) ∧ word w 14 = word v 3 ∧ word w 5 = word v 5 ∧ word w 12 = word v 12 ∧
      memLoad n (slot (word v 4) 64) 64 = word v 14 := by
  obtain ⟨w,n,go,sp,idx,hd,cos,ctrl,head,one,pos,fr,q,k,dim,x,_⟩ := beginPairsExact lookup m v st bound position head ctrl one loadOne
  exact ⟨w,n,go,sp,idx,hd,cos,ctrl,head,one,pos,fr,q,k,dim,x⟩

theorem beginPairs {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
    (m : KernelData) (v : Regs) (st : Stack img.code m (word v 4)) {p : Nat} (bound : p < 512)
    (position : memLoad m (slot (word v 4) 76) 32 = BitVec.ofNat 32 p)
    (head : (word v 9).setWidth 32 = 128) (ctrl : mxcsrControlBits (Value.get 32 v[39]) = mxcsrControlBits 0x1f80)
    (one : Readable m (oneAddress π) 4) (loadOne : memLoad m (oneAddress π) 32 = 0x3f800000) :
    ∃ w n, StepsLe img (counts 32).length (block 32 (b32 π) v m) (block 33 (b33 π) w n) ∧
      word w 4 = word v 4 ∧ word w 13 = 0 ∧ word w 3 = 128 ∧ word w 15 = word v 4+296 ∧
      savedControls w = savedControls v ∧ memLoad n (slot (word v 4) 8) 32 = 0x43000000 ∧
      memLoad n (slot (word v 4) 32) 32 = 0x3f800000 ∧ memLoad n (slot (word v 4) 24) 32 = positionBits p ∧
      KeptBytes m n (footprint (word v 4)) := by
  obtain ⟨w,n,step,rsp,idx,bx,cos,ctrl,head,one,pos,fr,_⟩ :=
    beginPairsKept lookup m v st bound position head ctrl one loadOne
  exact ⟨w,n,step,rsp,idx,bx,cos,ctrl,head,one,pos,fr⟩

end ProvableZdr.Llama2c.Compute.Forward.Rope.Setup
