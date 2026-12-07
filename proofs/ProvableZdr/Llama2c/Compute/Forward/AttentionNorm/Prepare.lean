import ProvableZdr.Llama2c.Compute.Forward.StackSlots
import ProvableZdr.Llama2c.Compute.Forward.AttentionNorm.Normalize
import ProvableZdr.Llama2c.Img.Evals54

namespace ProvableZdr.Llama2c.Compute.Forward.AttentionNorm
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open RMSNorm.Root (π lookup)
set_option maxRecDepth 18000
set_option maxHeartbeats 900000

def packed (pos : Nat) : BitVec 64 := ((BitVec.ofNat 32 (pos+1) >>> 2).setWidth 64) <<< 4

theorem packed_eq {pos : Nat} (release : pos<512) : packed pos=BitVec.ofNat 64 (16*((pos+1)/4)) := by
  have all : ∀ i : Fin 512, packed i.val=BitVec.ofNat 64 (16*((i.val+1)/4)) := by decide +kernel
  exact all ⟨pos,release⟩

def prepSlots (v : Regs) (pos : Nat) : List Slot :=
  [⟨16,64,word v 5⟩,⟨144,64,word v 13+1⟩,⟨200,64,word v 10⟩,
   ⟨184,64,word v 8⟩,⟨256,64,word v 13⟩,⟨160,64,packed pos⟩,
   ⟨192,32,(word v 9).setWidth 32⟩,⟨196,32,scalar v⟩]

structure Prepared (v w : Regs) : Prop where
  sp : word w 4=word v 4
  out : word w 3=word v 3
  dim : word w 12=4096
  headWidth : word w 9=((word v 11).setWidth 32).setWidth 64
  pos : word w 13=word v 13
  x : word w 14=word v 14
  r15 : word w 15=word v 15
  df : w[22]=v[22]
  controls : savedControls w=savedControls v

/-- Block 26 saves the eight live layer fields and reloads the release width
    and position count. All stores use the offsets in the compiled frame. -/
theorem prepare {v m pos} (stack : Musl.Fmt.Region m (word v 4) 264) (dim : memLoad m (word v 4+92) 32=4096)
    (count : memLoad m (word v 4+88) 32=BitVec.ofNat 32 (pos+1)) :
    ∃ w, StepsLe Img.image 14 (atBlock 26 (b26 π) v m)
        (atBlock 27 (b27 π) w (Slot.record (word v 4) m (prepSlots v pos))) ∧ Prepared v w ∧
      KeptBytes m (Slot.record (word v 4) m (prepSlots v pos)) ((prepSlots v pos).map (Slot.range (word v 4))) := by
  let sp := word v 4
  let first := memStore m (sp+16) (word v 5)
  let second := memStore first (sp+144) (word v 13+1)
  have size : memLoad first (sp+92) 32=4096 := (stack.load_store_apart 92 16 (r:=32) (word v 5)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans dim
  have len : memLoad second (sp+88) 32=BitVec.ofNat 32 (pos+1) := by
    apply Eq.trans ((stack.store (sp+16) (word v 5)).load_store_apart 88 144 (r:=32) (word v 13+1)
      (by decide) (by decide) (by decide) (by decide) (by decide))
    exact (stack.load_store_apart 88 16 (r:=32) (word v 5) (by decide) (by decide) (by decide) (by decide) (by decide)).trans count
  have rd92 : Readable m (sp+92) 4 := stack.readAt 92 4 (by decide) (by decide)
  have rd88 : Readable m (sp+88) 4 := stack.readAt 88 4 (by decide) (by decide)
  have write (i len : Nat) (fit : Fits i len 264) := fit.write stack.write
  have s16 : Writable Img.code m (sp+16) 8 := write 16 8 ⟨by decide,by decide⟩
  have s144 : Writable Img.code m (sp+144) 8 := write 144 8 ⟨by decide,by decide⟩
  have s200 : Writable Img.code m (sp+200) 8 := write 200 8 ⟨by decide,by decide⟩
  have s184 : Writable Img.code m (sp+184) 8 := write 184 8 ⟨by decide,by decide⟩
  have s256 : Writable Img.code m (sp+256) 8 := write 256 8 ⟨by decide,by decide⟩
  have s160 : Writable Img.code m (sp+160) 8 := write 160 8 ⟨by decide,by decide⟩
  have s192 : Writable Img.code m (sp+192) 4 := write 192 4 ⟨by decide,by decide⟩
  have s196 : Writable Img.code m (sp+196) 4 := write 196 4 ⟨by decide,by decide⟩
  have run : ∃ w, (atBlock 26 (b26 π) v m).blockStep Img.image=.next
      (atBlock 27 (b27 π) w (Slot.record sp m (prepSlots v pos))) ∧ Prepared v w := by
    simp only [first,second,sp,word] at size len rd92 rd88 s16 s144 s200 s184 s256 s160 s192 s196
    unfold atBlock; rw [Thread.blockStep_enter lookup,b26_eval]
    simp only [writable_memStore_iff,readable_memStore_iff,show Img.image.code=Img.code by rfl,s16,s144,s200,s184,s256,s160,s192,s196,
      rd92,rd88,size,len,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    simp only [Slot.record,prepSlots,List.foldl_cons,List.foldl_nil,Slot.save,packed,sp,word,scalar,movsStoreSpec]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,go,ready⟩ := run
  exact ⟨w,StepsLe.blockAt lookup go (by decide),ready,Slot.frame ..⟩

end ProvableZdr.Llama2c.Compute.Forward.AttentionNorm
