import ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Fill.Loop
import ProvableZdr.Llama2c.Img.Evals349

namespace ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Fill
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img
open Musl.Stdio.FileClear (block lookup)
set_option maxRecDepth 16000
set_option maxHeartbeats 900000

private abbrev misaligned (c : Call) := !(testFlags ((dst c).setWidth 32 &&& 15)).ZF.getD false
private def skip (c : Call) := ((0-(dst c).setWidth 32) &&& 15).toNat

private theorem skipSmall (c : Call) : skip c≤15 := by
  unfold skip; rw [BitVec.toNat_and]; exact Nat.and_le_right

private theorem skipped (c : Call) : (((0-(dst c).setWidth 32) &&& 15).setWidth 64)=BitVec.ofNat 64 (skip c) := by
  apply BitVec.eq_of_toNat_eq; simp [skip,BitVec.toNat_setWidth]

/-- The first ten instructions write the last eight bytes before choosing
    the aligned or unaligned prefix for the REP loop. -/
theorem initial {c} (e : Entry c) :
    ∃ w, StepsLe image 10 (block 0 Fn.memset.b0 c.args c.mem)
      (if misaligned c then block 13 Fn.memset.b13 w (store c c.mem 504)
       else block 10 Fn.memset.b10 w (store c c.mem 504)) ∧ Saved c w ∧ word w 7=dst c ∧ word w 1=512 := by
  have n : Value.get 64 c.args[2]=512 := e.count
  have byte : (Value.get 64 c.args[6]).setWidth 8=0 := by rw [show Value.get 64 c.args[6]=0 from e.zero]; rfl
  have first : ∃ v, (block 0 Fn.memset.b0 c.args c.mem).blockStep image=.next (block 9 Fn.memset.b9 v c.mem) ∧
      word v 7=dst c ∧ word v 2=512 ∧ word v 0=0 ∧ word v 4=c.rsp ∧ v[22]=c.args[22] ∧ CalleeSavedKept c.args v := by
    rw [Thread.blockStep_enter lookup,Fn.memset.b0_eval,n,byte]
    change ∃ w, Thread.transfer image _ _ _ (.jump _)=_ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.memset.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,rfl,e.count,rfl,rfl,rfl,CalleeSavedKept.refl _⟩
  obtain ⟨v,start,ptr,size,zero,sp,df,saved⟩ := first
  have atEnd : dst c+512-8=addr c 504 := by unfold addr; bv_omega
  have wr := (⟨by decide,by decide⟩ : Fits 504 8 512).write e.writable
  have second : ∃ w, (block 9 Fn.memset.b9 v c.mem).blockStep image=.next
      (if misaligned c then block 13 Fn.memset.b13 w (store c c.mem 504) else block 10 Fn.memset.b10 w (store c c.mem 504)) ∧
      Saved c w ∧ word w 7=dst c ∧ word w 1=512 := by
    rw [Thread.blockStep_enter lookup,Fn.memset.b9_eval]
    dsimp only; unfold word at ptr size zero
    rw [ptr,size,zero,atEnd,image_code,ite_eq_left wr]
    cases test : misaligned c <;>
      simp only [misaligned] at test <;>
      simp only [test,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,
        Fn.memset.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some] <;>
      exact ⟨_,rfl,⟨zero,rfl,sp,df,saved⟩,ptr,rfl⟩
  obtain ⟨w,next,regs,hp,left⟩ := second
  exact ⟨w,(StepsLe.blockAt lookup start (n:=5) (by decide)).trans (StepsLe.blockAt lookup next (n:=5) (by decide)),regs,hp,left⟩

theorem align {c v} (e : Entry c) (h : Saved c v) (ptr : word v 7=dst c) (left : word v 1=512) :
    ∃ w, StepsLe image 8 (block 13 Fn.memset.b13 v (store c c.mem 504))
      (block 10 Fn.memset.b10 w (store c (store c (store c c.mem 504) 0) 8)) ∧
      Saved c w ∧ word w 7=addr c (skip c) ∧ word w 1=BitVec.ofNat 64 (512-skip c) := by
  have cov := tail e
  have wr : Writable code (store c c.mem 504) (dst c) 8 := by
    simpa using cov.frame.writable ((⟨by decide,by decide⟩ : Fits 0 8 512).write e.writable)
  have wr8 : Writable code (store c (store c c.mem 504) 0) (dst c+8) 8 :=
    (extend e cov (by decide)).frame.writable ((⟨by decide,by decide⟩ : Fits 8 8 512).write e.writable)
  have size : (512 : BitVec 64)-BitVec.ofNat 64 (skip c)=BitVec.ofNat 64 (512-skip c) :=
    BitVec.ofNat_sub_ofNat_of_le 512 (skip c) (by have := skipSmall c; omega) (by have := skipSmall c; omega)
  have s : ∃ w, (block 13 Fn.memset.b13 v (store c c.mem 504)).blockStep image=.next
      (block 10 Fn.memset.b10 w (store c (store c (store c c.mem 504) 0) 8)) ∧
      Saved c w ∧ word w 7=addr c (skip c) ∧ word w 1=BitVec.ofNat 64 (512-skip c) := by
    have z := h.zero; unfold word at ptr left z
    rw [Thread.blockStep_enter lookup,Fn.memset.b13_eval]
    dsimp only; rw [ptr,z,left,image_code,ite_eq_left wr]
    simp only [store,addr,writable_memStore_iff] at wr8
    simp only [writable_memStore_iff]
    rw [ite_eq_left wr8,skipped,size]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.memset.ir,Table.reduceGet?,Option.map_some,
      Thread.Outcome.ofOption_some]
    have start : store c (store c c.mem 504) 0=memStore (store c c.mem 504) (dst c) (0 : BitVec 64) := by simp [store,addr]
    rw [start]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    refine ⟨⟨h.zero,h.base,h.sp,h.df,h.abi⟩,?_,?_⟩
    · change dst c+BitVec.ofNat 64 (skip c)=addr c (skip c)
      rfl
    · change BitVec.ofNat 64 (512-skip c)=BitVec.ofNat 64 (512-skip c)
      rfl
  obtain ⟨w,go,keep⟩ := s
  exact ⟨w,StepsLe.blockAt lookup go (by decide),keep⟩

theorem startRep {c off v m} (small : off≤15) (h : Saved c v) (ptr : word v 7=addr c off)
    (left : word v 1=BitVec.ofNat 64 (512-off)) :
    ∃ w, StepsLe image 1 (block 10 Fn.memset.b10 v m) (repeatAt w m) ∧ Live c w off ((512-off)/8) := by
  have words : BitVec.ofNat 64 (512-off) >>> 3=BitVec.ofNat 64 ((512-off)/8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]; omega
  have s : ∃ w, (block 10 Fn.memset.b10 v m).blockStep image=.next (repeatAt w m) ∧ Live c w off ((512-off)/8) := by
    rw [Thread.blockStep_enter lookup,Fn.memset.b10_eval]
    unfold word at left; rw [left,words]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.memset.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨⟨h.zero,h.base,h.sp,h.df,h.abi⟩,ptr,rfl⟩⟩
  obtain ⟨w,go,regs⟩ := s
  exact ⟨w,StepsLe.blockAt lookup go (by decide),regs⟩

/-- The original pointer and length at block 11, after all leading and
    trailing writes required by the actual branch. -/
theorem enter {c} (e : Entry c) :
    ∃ w m off, StepsLe image 19 (block 0 Fn.memset.b0 c.args c.mem) (repeatAt w m) ∧
      Live c w off ((512-off)/8) ∧ Coverage c m off ∧ off≤15 := by
  obtain ⟨v,path,regs,ptr,left⟩ := initial e
  cases branch : misaligned c with
  | false =>
    rw [branch] at path
    obtain ⟨w,rep,live⟩ := startRep (off:=0) (m:=store c c.mem 504) (by decide) regs (by simpa [addr] using ptr) left
    exact ⟨w,_,0,(path.trans rep).mono (by decide),live,tail e,by decide⟩
  | true =>
    rw [branch] at path
    obtain ⟨a,prep,saved,p,n⟩ := align e regs ptr left
    obtain ⟨w,rep,live⟩ := startRep (m:=store c (store c (store c c.mem 504) 0) 8) (skipSmall c) saved p n
    exact ⟨w,_,skip c,(path.trans prep).trans rep,live,unalignedPrefix e (by have := skipSmall c; omega),skipSmall c⟩

end ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Fill
