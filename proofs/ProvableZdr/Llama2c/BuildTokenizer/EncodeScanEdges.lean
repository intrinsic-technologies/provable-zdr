import ProvableZdr.Llama2c.BuildTokenizer.EncodeCompact
import ProvableZdr.Llama2c.Img.Evals101
import ProvableZdr.Llama2c.Img.Evals103

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.encode

theorem countWide {n : Nat} (cap : n≤1152) : (BitVec.ofNat 32 n).setWidth 64=BitVec.ofNat 64 n :=
  BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)

theorem countPrev (n : Nat) : BitVec.ofNat 64 (n+1)-1=BitVec.ofNat 64 n := by rw [BitVec.ofNat_add]; bv_omega

/-- The initial signed test is taken from the actual array count. BOS and
    the dummy prefix ensure that there is a first pair. -/
theorem enterScan {m v n} (s : Frames) (rd : Readable m (word v 14) 4)
    (val : memLoad m (word v 14) 32=BitVec.ofNat 32 n) (min : 2≤n) (cap : n≤1152) :
    ∃ w, StepsLe Img.image 4 (block 5 b5 v m s) (block 7 b7 w m s) ∧
      word w 2=BitVec.ofNat 64 n ∧ RegistersKeptBut [2,19,20,21] v w := by
  have test := greater32 cap (by decide : 1≤1152)
  simp only [show 1<n by omega,decide_true,Bool.not_eq_true'] at test
  change ((cmpSpec (BitVec.ofNat 32 n) 1).ZF || ((cmpSpec (BitVec.ofNat 32 n) 1).SF != (cmpSpec (BitVec.ofNat 32 n) 1).OF))=false at test
  have first : ∃ x, (block 5 b5 v m s).blockStep Img.image=.next (block 6 b6 x m s) ∧
      word x 2=BitVec.ofNat 64 n ∧ RegistersKeptBut [2,19,20,21] v x := by
    unfold word at rd val
    rw [Thread.blockStep_enter encodeFn,b5_eval]
    simp only [rd,val,test,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
    exact ⟨_,rfl,countWide cap,by program_kept_but⟩
  obtain ⟨x,step,dx,held⟩ := first
  have nop : ∃ w, (block 6 b6 x m s).blockStep Img.image=.next (block 7 b7 w m s) ∧ RegistersKeptBut [] x w := by
    rw [Thread.blockStep_enter encodeFn,b6_eval,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
    exact ⟨_,rfl,by program_kept_but⟩
  obtain ⟨w,back,last⟩ := nop
  exact ⟨w,(StepsLe.blockAt (F:=ir Img.place_encode) encodeFn step (by decide : max 1 (counts 5).length≤3)).trans
    (StepsLe.blockAt (F:=ir Img.place_encode) encodeFn back (by decide : max 1 (counts 6).length≤1)),(congrArg (Value.get 64) (last.get 2 (by decide) (by decide))).trans dx,
    fun i hi => (last i (by simp)).trans (held i hi)⟩

def initialScore (m : KernelData) : BitVec 32 := movsStoreSpec 32 (movsLoadSpec 32 (memLoad m 0x41374c 32))

def startScores (m : KernelData) (sp : BitVec 64) := memStore (memStore m (sp+4) (0xffffffff#32)) (sp+8) (initialScore m)

/-- Reset winner ID, score and position before scanning pair zero. -/
theorem resetScan (v : Regs) (m : KernelData) (s : Frames) (rom : Readable m 0x41374c 4)
    (id : Writable Img.image.code m (word v 4+4) 4) (score : Writable Img.image.code m (word v 4+8) 4) :
    ∃ w, (block 7 b7 v m s).blockStep Img.image=.next (block 8 b8 w (startScores m (word v 4)) s) ∧
      word w 15=0 ∧ (word w 3).setWidth 32=0xffffffff ∧ RegistersKeptBut [3,15,25] v w ∧
      KeptBytes m (startScores m (word v 4)) [(word v 4+4,4),(word v 4+8,4)] := by
  have addr : Img.place_encode.pc code 30+8+(Img.place_encode.rel32 code 1).signExtend 64=0x41374c := by decide +kernel
  unfold word at id score
  rw [Thread.blockStep_enter encodeFn,b7_eval]
  simp only [addr,rom,id,writable_memStore_iff,score,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
  exact ⟨_,rfl,rfl,rfl,by program_kept_but,(KeptBytes.store _ _ _).trans (KeptBytes.store _ _ _)⟩

/-- The scan takes another pair precisely when the next index is below
    count minus one. Otherwise it reaches the saved-winner test. -/
theorem advanceScan {v m i n} (s : Frames) (rd : Readable m (word v 14) 4)
    (val : memLoad m (word v 14) 32=BitVec.ofNat 32 (n+1)) (ix : word v 15=BitVec.ofNat 64 i)
    (inside : i<n) (cap : n+1≤1152) :
    ∃ w, (block 13 b13 v m s).blockStep Img.image=.next
        (if i+1<n then block 8 b8 w m s else block 14 b14 w m s) ∧
      word w 15=BitVec.ofNat 64 (i+1) ∧ RegistersKeptBut [0,2,15,19,20,21] v w := by
  have next : Value.get 64 v[15]+1=BitVec.ofNat 64 (i+1) := by
    change word v 15+BitVec.ofNat 64 1=_; rw [ix,BitVec.ofNat_add]
  unfold word at rd val
  rw [Thread.blockStep_enter encodeFn,b13_eval]
  simp only [rd,val,↓reduceIte,countWide cap,countPrev,next,BitVec.setWidth_ofNat_of_le (by decide : 32≤64),
    greater32 (by omega : n≤1152) (by omega : i+1≤1152)]
  by_cases loop : i+1<n <;> simp only [loop,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func encodeFn] <;> exact ⟨_,rfl,rfl,by program_kept_but⟩

/-- The caller passes EOS=0. Block 19 tests the original saved argument,
    then proceeds directly to the scratch free epilogue. -/
theorem noEos {v m} (s : Frames) (rd : Readable m (word v 4+12) 1) (eos : memLoad m (word v 4+12) 8=0) :
    ∃ w, (block 19 b19 v m s).blockStep Img.image=.next (block 21 b21 w m s) ∧ RegistersKeptBut [19] v w := by
  unfold word at rd eos
  rw [Thread.blockStep_enter encodeFn,b19_eval]
  simp only [rd,eos,↓reduceIte,cmpSpec_ZF,BitVec.reduceBEq,Thread.transfer_jump_local,Thread.enter_of_func encodeFn]
  exact ⟨_,rfl,by program_kept_but⟩

end ProvableZdr.Llama2c.BuildTokenizer.Encode
