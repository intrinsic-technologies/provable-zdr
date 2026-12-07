import ProvableZdr.Llama2c.Compute.Forward.Softmax.Bounds

namespace ProvableZdr.Llama2c.Compute.Forward.Softmax.Division
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Maximum (Live)
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

private def testOne (p : Nat) :=
  (cmpSpec (BitVec.ofNat 32 p) ((BitVec.ofNat 64 (aligned p)).setWidth 32)).ZF

private theorem oneTest {p} (bound : p<512) : testOne p = decide (remainder p=1) := by
  have h : ∀ i : Fin 512, testOne i.val = decide (remainder i.val=1) := by decide +kernel
  exact h ⟨p,bound⟩

private theorem difference {p} (bound : p<512) :
    (BitVec.ofNat 32 (p+1)-(BitVec.ofNat 64 (aligned p)).setWidth 32).setWidth 64 = BitVec.ofNat 64 (remainder p) := by
  have h : ∀ i : Fin 512, (BitVec.ofNat 32 (i.val+1)-(BitVec.ofNat 64 (aligned i.val)).setWidth 32).setWidth 64 =
      BitVec.ofNat 64 (remainder i.val) := by decide +kernel
  exact h ⟨p,bound⟩

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

theorem selectTail {v : Regs} {m buf pos} (p : Input img.code π m (word v 4) buf pos)
    (cursor : word v 0 = BitVec.ofNat 64 (aligned pos)) :
    ∃ w, StepsLe img 20 (atBlock 74 (b74 π) v m)
      (if remainder pos=1 then atBlock 77 (b77 π) w m else atBlock 75 (b75 π) w m) ∧
      word w 0 = word v 0 ∧ word w 1 = BitVec.ofNat 64 (remainder pos) ∧ word w 2 = word v 2 ∧ Live v w := by
  have a : Readable m (word v 4+88) 4 := (⟨by decide,by decide⟩ : Fits 88 4 168).read p.stack
  have b : Readable m (word v 4+76) 4 := (⟨by decide,by decide⟩ : Fits 76 4 168).read p.stack
  have count := p.count
  have posVal := p.position
  have flag := oneTest p.bound
  dsimp only [testOne] at flag
  have move : ∃ w, (atBlock 74 (b74 π) v m).blockStep img = .next
      (if remainder pos=1 then atBlock 77 (b77 π) w m else atBlock 75 (b75 π) w m) ∧
      word w 0 = word v 0 ∧ word w 1 = BitVec.ofNat 64 (remainder pos) ∧ word w 2 = word v 2 ∧ Live v w := by
    simp only [word] at a b count posVal cursor
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b74_eval]
    simp only [a,b,count,posVal,cursor,flag,↓reduceIte]
    by_cases one : remainder pos=1 <;> simp only [one,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,
      Thread.transfer_jump_local,Thread.enter_of_func lookup]
    all_goals
      refine ⟨?_,?go,?_,?_,?_,?_⟩
      case go => rfl
      · rfl
      · first | exact difference p.bound | exact (difference p.bound).trans (congrArg (BitVec.ofNat 64) one)
      · rfl
      · exact ⟨by scalar_keep_regs v,rfl⟩
  obtain ⟨w,go,rest⟩ := move
  exact ⟨w,StepsLe.blockAt lookup go (by decide : max 1 (counts 74).length ≤ 20),rest⟩

omit lookup in
private theorem shiftIndex (i : BitVec 64) : i <<< 2 = i*4 := by bv_normalize

omit lookup in
private theorem byteIndex (i : Nat) : (BitVec.ofNat 64 i) <<< 2 = BitVec.ofNat 64 (4*i) := by
  rw [shiftIndex,Nat.mul_comm,BitVec.ofNat_mul]; rfl

theorem pair {v : Regs} {m buf pos} (p : Input img.code π m (word v 4) buf pos) (mx : MxcsrMasked v)
    (cursor : word v 0 = BitVec.ofNat 64 (aligned pos)) (count : word v 1 = BitVec.ofNat 64 (remainder pos))
    (left : 2≤remainder pos) :
    ∃ w n, StepsLe img 40 (atBlock 75 (b75 π) v m)
      (if remainder pos=2 then atBlock 78 (b78 π) w n else atBlock 76 (b76 π) w n) ∧
      word w 1 = word v 1 ∧ word w 2 = word v 2 ∧ Live v w ∧
      KeptBytes m n [(buf+BitVec.ofNat 64 (4*aligned pos),8)] := by
  have fit : Fits (4*aligned pos) 8 (4*(pos+1)) := ⟨by decide,by unfold aligned remainder at *; omega⟩
  have addr : memLoad m (word v 4+96) 64 + ((word v 0+memLoad m (word v 4+104) 64) <<< 2) =
      buf+BitVec.ofNat 64 (4*aligned pos) := by
    rw [cursor,← p.head,← byteIndex,shiftIndex,shiftIndex,shiftIndex,BitVec.add_mul,BitVec.add_comm _ (memLoad .. * 4),BitVec.add_assoc]
  have small : remainder pos<4 := Nat.mod_lt _ (by decide)
  have flag : (testFlags ((word v 1).setWidth 8 &&& 1)).ZF.getD false = decide (remainder pos=2) := by
    rw [count]
    rcases (show remainder pos=2 ∨ remainder pos=3 by omega) with h|h <;> rw [h] <;> decide
  have a : Readable m (word v 4+96) 8 := (⟨by decide,by decide⟩ : Fits 96 8 168).read p.stack
  have b : Readable m (word v 4+104) 8 := (⟨by decide,by decide⟩ : Fits 104 8 168).read p.stack
  have coeff := p.coeff
  have rd := fit.read p.scores
  have wr := fit.write p.write
  have move : ∃ w n, (atBlock 75 (b75 π) v m).blockStep img = .next
      (if remainder pos=2 then atBlock 78 (b78 π) w n else atBlock 76 (b76 π) w n) ∧
      word w 1 = word v 1 ∧ word w 2 = word v 2 ∧ Live v w ∧ KeptBytes m n [(buf+BitVec.ofNat 64 (4*aligned pos),8)] := by
    change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
    simp only [word] at a b addr flag
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b75_eval]
    extract_lets
    simp only [a,b,addr,rd,wr,mx,coeff,flag,↓reduceIte]
    by_cases even : remainder pos=2 <;> simp only [even,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,
      Thread.transfer_jump_local,Thread.enter_of_func lookup]
    all_goals
      refine ⟨?_,?_,?go,?_,?_,?_,?_⟩
      case go => rfl
      · rfl
      · rfl
      · exact ⟨by scalar_keep_regs v,rfl⟩
      · rw [← addr]; exact KeptBytes.store ..
  obtain ⟨w,n,go,rest⟩ := move
  exact ⟨w,n,StepsLe.blockAt lookup go (by decide : max 1 (counts 75).length ≤ 40),rest⟩

theorem advancePair {v : Regs} {m pos} (bound : pos<512) (left : remainder pos=3)
    (cursor : word v 2 = BitVec.ofNat 64 (aligned pos)) (count : word v 1 = BitVec.ofNat 64 3) :
    ∃ w, StepsLe img 8 (atBlock 76 (b76 π) v m) (atBlock 77 (b77 π) w m) ∧
      word w 2 = BitVec.ofNat 64 pos ∧ Live v w := by
  have index : ∀ i : Fin 512, remainder i.val=3 →
      (((BitVec.ofNat 64 (aligned i.val)).setWidth 32)+2).setWidth 64 = BitVec.ofNat 64 i.val := by decide +kernel
  have move : ∃ w, (atBlock 76 (b76 π) v m).blockStep img = .next (atBlock 77 (b77 π) w m) ∧
      word w 2 = BitVec.ofNat 64 pos ∧ Live v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b76_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_,?_⟩
    case go => rfl
    · change (((word v 2).setWidth 32)+((word v 1).setWidth 32 &&& 4294967294)).setWidth 64 = _
      rw [cursor,count]; exact index ⟨pos,bound⟩ left
    · exact ⟨by scalar_keep_regs v,rfl⟩
  obtain ⟨w,go,rest⟩ := move
  exact ⟨w,StepsLe.blockAt lookup go (by decide : max 1 (counts 76).length ≤ 8),rest⟩

theorem scalar {v : Regs} {m buf pos} (p : Input img.code π m (word v 4) buf pos) (mx : MxcsrMasked v)
    (cursor : word v 2 = BitVec.ofNat 64 pos) :
    ∃ w n, StepsLe img 20 (atBlock 77 (b77 π) v m) (atBlock 78 (b78 π) w n) ∧
      Live v w ∧ KeptBytes m n [(buf+BitVec.ofNat 64 (4*pos),4)] := by
  have indices : ∀ i : Fin 512, ((BitVec.ofNat 64 i.val).setWidth 32).signExtend 64 = BitVec.ofNat 64 i.val := by decide +kernel
  have addr : memLoad m (word v 4+64) 64 + (((word v 2).setWidth 32).signExtend 64 <<< 2) = buf+BitVec.ofNat 64 (4*pos) := by
    rw [p.base,cursor,indices ⟨pos,p.bound⟩,byteIndex]
  have fit : Fits (4*pos) 4 (4*(pos+1)) := ⟨by decide,by omega⟩
  have slot : Readable m (word v 4+64) 8 := (⟨by decide,by decide⟩ : Fits 64 8 168).read p.stack
  have rd := fit.read p.scores
  have wr := fit.write p.write
  have move : ∃ w n, (atBlock 77 (b77 π) v m).blockStep img = .next (atBlock 78 (b78 π) w n) ∧
      Live v w ∧ KeptBytes m n [(buf+BitVec.ofNat 64 (4*pos),4)] := by
    change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
    simp only [word] at slot addr
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b77_eval]
    extract_lets
    simp only [slot,addr,rd,wr,mx,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?_,?go,?_,?_⟩
    case go => rfl
    · exact ⟨by scalar_keep_regs v,rfl⟩
    · rw [← addr]; exact KeptBytes.store ..
  obtain ⟨w,n,go,rest⟩ := move
  exact ⟨w,n,StepsLe.blockAt lookup go (by decide : max 1 (counts 77).length ≤ 20),rest⟩

end ProvableZdr.Llama2c.Compute.Forward.Softmax.Division
