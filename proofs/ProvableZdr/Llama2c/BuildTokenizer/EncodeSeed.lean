import ProvableZdr.Llama2c.BuildTokenizer.EncodeIndex
import ProvableZdr.Llama2c.BuildTokenizer.EncodeSearch
import ProvableZdr.Llama2c.Img.Evals104
import ProvableZdr.Llama2c.Img.Evals105

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Calls.Tokenizer Img.Fn.encode

def seedStore (v : Regs) (m : KernelData) (slot : BitVec 64) (count id : BitVec 32) :=
  memStore (memStore m (word v 14) count) slot id

structure SeedRoom (v : Regs) (m : KernelData) (slot : BitVec 64) : Prop where
  count : Writable Img.image.code m (word v 14) 4
  token : Writable Img.image.code m slot 4
  text : Readable m (word v 3) 1
  bracket : memLoad m (word v 3) 8=91
  textCount : Apart m (word v 3) 1 (word v 14) 4
  textToken : Apart m (word v 3) 1 slot 4

private theorem firstByte {v m slot} (r : SeedRoom v m slot) (n id : BitVec 32) :
    memLoad (seedStore v m slot n id) (word v 3) 8=91 := by
  have frame := (KeptBytes.store m (word v 14) n).trans (KeptBytes.store _ slot id)
  refine (frame.load (n:=8) r.text.1 ?_).trans r.bracket
  intro w hw
  rcases List.mem_cons.mp hw with rfl|last
  · exact r.textCount
  · exact List.mem_singleton.mp last ▸ r.textToken

/-- The BOS writes leave the initial opening bracket available for the dummy-prefix test. -/
theorem seedBos (v : Regs) (m : KernelData) (s : Frames) (r : SeedRoom v m (word v 5)) :
    ∃ w, (block 22 b22 v m s).blockStep Img.image=.next (block 23 b23 w (seedStore v m (word v 5) 1 1) s) ∧
      RegistersKeptBut [19] v w := by
  have h := firstByte r 1 1
  unfold seedStore word at h
  obtain ⟨cw,tw,read,_,_,_⟩ := r
  unfold word at cw tw read
  rw [Thread.blockStep_enter encodeFn,b22_eval]
  simp only [cw,writable_memStore_iff,tw,readable_memStore_iff,read,h,↓reduceIte,cmpSpec_ZF,
    BitVec.reduceBEq,Bool.false_eq_true,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
  exact ⟨_,rfl,by program_kept_but⟩

/-- The actual dummy-prefix lookup always reaches the load from offset eight.
    The register sent to the append block names a frozen piece consisting of a space. -/
theorem readDummy (v : Regs) (m : KernelData) (s : Frames) (found : Lookup m (word v 0) [32]) :
    ∃ w i, StepsLe Img.image 3 (block 24 b24 v m s) (block 26 b26 w m s) ∧
      i<32000 ∧ [32]=piece i ∧ (word w 1).setWidth 32=BitVec.ofNat 32 i ∧ RegistersKeptBut [1,19] v w := by
  obtain ⟨nz,rd,i,hi,space,id⟩ := dummyHit found
  have ne : (Value.get 64 v[0]==0)=false := beq_eq_false_iff_ne.mpr nz
  have first : ∃ x, (block 24 b24 v m s).blockStep Img.image=.next (block 25 b25 x m s) ∧
      word x 0=word v 0 ∧ RegistersKeptBut [19] v x := by
    rw [Thread.blockStep_enter encodeFn,b24_eval]
    simp only [BitVec.and_self,Refine.testFlags_ZF,ne,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
    exact ⟨_,rfl,rfl,by program_kept_but⟩
  obtain ⟨x,step,ax,held⟩ := first
  have load : Readable m (Value.get 64 x[0]+8) 4 := by change Readable m (word x 0+8) 4; rw [ax]; exact rd
  have last : ∃ w, (block 25 b25 x m s).blockStep Img.image=.next (block 26 b26 w m s) ∧
      (word w 1).setWidth 32=BitVec.ofNat 32 i ∧ RegistersKeptBut [1] x w := by
    rw [Thread.blockStep_enter encodeFn,b25_eval]
    simp only [load,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
    refine ⟨_,rfl,?_,by program_kept_but⟩
    change ((memLoad m (word x 0+8) 32).setWidth 64).setWidth 32=_
    rw [ax,id]; simp
  obtain ⟨w,back,cell,kept⟩ := last
  exact ⟨w,i,(StepsLe.blockAt (F:=ir Img.place_encode) encodeFn step (by decide : max 1 (counts 24).length≤2)).trans
    (StepsLe.blockAt (F:=ir Img.place_encode) encodeFn back (by decide : max 1 (counts 25).length≤1)),hi,space,cell,
    fun j hj => (kept j (by intro h; apply hj; simp_all)).trans (held j (by intro h; apply hj; simp_all))⟩

theorem seedDummy (v : Regs) (m : KernelData) (s : Frames) (r : SeedRoom v m (word v 5+4)) (i : Nat)
    (one : memLoad m (word v 14) 32=1) (rd : Readable m (word v 14) 4) (id : (word v 1).setWidth 32=BitVec.ofNat 32 i) :
    ∃ w, (block 26 b26 v m s).blockStep Img.image=.next (block 33 b33 w (seedStore v m (word v 5+4) 2 (BitVec.ofNat 32 i)) s) ∧
      word w 0=91 ∧ RegistersKeptBut [0,2,19] v w := by
  have h := firstByte r 2 (BitVec.ofNat 32 i)
  unfold seedStore word at h
  obtain ⟨cw,tw,read,_,_,_⟩ := r
  unfold word at cw tw read rd one id
  have scaled : (1#64 <<< (2 : Nat)) = 4#64 := by decide
  rw [Thread.blockStep_enter encodeFn,b26_eval]
  simp only [rd,one,BitVec.reduceSignExtend,scaled,BitVec.reduceAdd,BitVec.reduceSetWidth,cw,
    writable_memStore_iff,id,readable_memStore_iff,read,↓reduceIte]
  change Writable Img.image.code m (Value.get 64 v[5]+4#64) 4 at tw
  change memLoad (memStore (memStore m (Value.get 64 v[14]) 2#32) (Value.get 64 v[5]+4#64) (BitVec.ofNat 32 i)) (Value.get 64 v[3]) 8=91#8 at h
  rw [ite_eq_left tw]
  simp only [h,BitVec.and_self,Refine.testFlags_ZF,BitVec.reduceBEq,Bool.not_false,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
  refine ⟨?_,?path,?ax,?held⟩
  case path => rfl
  case ax => rfl
  case held => program_kept_but

end ProvableZdr.Llama2c.BuildTokenizer.Encode
