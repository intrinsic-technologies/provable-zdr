import ProvableZdr.Llama2c.Compute.Forward.Softmax.ExpCall

namespace ProvableZdr.Llama2c.Compute.Forward.Softmax.Exp
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 18000
set_option maxHeartbeats 900000

def scoreAt (base : BitVec 64) (i : Nat) := base+BitVec.ofNat 64 (4*i)
private theorem nextScore (base : BitVec 64) (i : Nat) : scoreAt base i+4 = scoreAt base (i+1) := by
  simp [scoreAt,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

structure Cursor (v w : Regs) (i : Nat) : Prop where
  cursor : word w 3 = scoreAt (word v 3) i
  sp : word w 4 = word v 4
  bp : word w 5 = word v 5
  r12 : word w 12 = word v 12
  stop : word w 13 = word v 13
  r14 : word w 14 = word v 14
  r15 : word w 15 = word v 15
  controls : savedControls w = savedControls v

private theorem Cursor.advance {v a b w i} (p : Cursor v a i) (sp : word b 4 = word a 4)
    (r : Advanced a b) (k : Keep b w) : Cursor v w (i+1) := by
  obtain ⟨bx,stack,bp,r12,r13,r14,r15,ctrl⟩ := k
  refine ⟨?_,(congrArg (Value.get 64) stack).trans (sp.trans p.sp),(congrArg (Value.get 64) bp).trans (r.bp.trans p.bp),
    (congrArg (Value.get 64) r12).trans (r.r12.trans p.r12),(congrArg (Value.get 64) r13).trans (r.stop.trans p.stop),
    (congrArg (Value.get 64) r14).trans (r.r14.trans p.r14),(congrArg (Value.get 64) r15).trans (r.r15.trans p.r15),
    ctrl.trans (r.controls.trans p.controls)⟩
  have out : word w 3 = word b 3 := congrArg (Value.get 64) bx
  rw [out,r.cursor,p.cursor,nextScore]

def writes (v : Regs) (n : Nat) := stackWrites (word v 4) ++ [(word v 3,4*n)]

variable {img : Image KernelData} {π πe : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

/-- Execute one linked expf for each of the pos+1 scores, write its result
    back to that score, and accumulate the denominator before block 70. -/
theorem exponentials (look : Musl.Libm.Expf.Lookups img πe) {v m pos} (limit : pos<512)
    (stop : word v 13 = scoreAt (word v 3) (pos+1)) (mx : MxcsrMasked v)
    (s : Space img.code π πe m (word v 4))
    (values : Readable m (word v 3) (4*(pos+1))) (out : Writable img.code m (word v 3) (4*(pos+1))) :
    ∃ w n, StepsLe img (72*(pos+1)) (atBlock 68 (b68 π) v m) (atBlock 70 (b70 π) w n) ∧
      Cursor v w (pos+1) ∧ KeptBytes m n (writes v (pos+1)) := by
  have loop (rem i : Nat) (positive : 0<rem) (total : i+rem=pos+1) (a : Regs) (k : KernelData)
      (regs : Cursor v a i) (frame : KeptBytes m k (writes v (pos+1))) :
      ∃ w n, StepsLe img (72*rem) (atBlock 68 (b68 π) a k) (atBlock 70 (b70 π) w n) ∧
        Cursor v w (pos+1) ∧ KeptBytes m n (writes v (pos+1)) := by
    induction rem generalizing i a k with
    | zero => omega
    | succ r ih =>
      have fit : Fits (4*i) 4 (4*(pos+1)) := ⟨by decide,by omega⟩
      obtain ⟨b,n,invoke,sp,adv,stack⟩ := call lookup look (regs.sp.symm ▸ s.kept frame)
        (regs.cursor.symm ▸ frame.readable (fit.read values)) (MxcsrMasked.of_saved regs.controls mx)
      rw [regs.sp] at stack
      have current := frame.absorb stack (by
        intro w hw
        simp only [stackWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨_,by simp [writes,stackWrites],Nat.le_refl _,Nat.le_refl _,s.save.1⟩
        · exact ⟨_,by simp [writes,stackWrites],Nat.le_refl _,Nat.le_refl _,s.push.1⟩
        · exact ⟨_,by simp [writes,stackWrites],Nat.le_refl _,Nat.le_refl _,s.scratch.1⟩)
      have dst : word b 3-4 = scoreAt (word v 3) i := by rw [adv.cursor,BitVec.add_sub_cancel,regs.cursor]
      obtain ⟨c,last,step,live,store⟩ := expAccumulate lookup b (MxcsrMasked.of_saved (adv.controls.trans regs.controls) mx)
        (by rw [sp,regs.sp]; exact current.readable s.reload) (by rw [dst]; exact current.writable (fit.write out))
      rw [dst] at store
      have addr : (scoreAt (word v 3) i).toNat = (word v 3).toNat+4*i := toNat_add_ofNat out.1 (by omega)
      have nextFrame := current.extend store (show (word v 3,4*(pos+1)) ∈ writes v (pos+1) by simp [writes])
        (by rw [addr]; omega) (by rw [addr]; omega) out.1
      have cs := regs.advance sp adv live
      have bx : word b 3 = scoreAt (word v 3) (i+1) := by rw [adv.cursor,regs.cursor,nextScore]
      have end_ := adv.stop.trans (regs.stop.trans stop)
      change StepsLe img 17 _ (if (!(cmpSpec (word b 13) (word b 3)).ZF) = true then _ else _) at step
      rw [cmpSpec_ZF,end_,bx] at step
      cases r with
      | zero =>
        have endIx : i+1=pos+1 := by omega
        rw [endIx] at step cs
        simp only [beq_self_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte] at step
        exact ⟨c,last,(invoke.trans step).mono (by decide),cs,nextFrame⟩
      | succ r =>
        have ne : scoreAt (word v 3) (pos+1) ≠ scoreAt (word v 3) (i+1) := by
          intro same
          have offs := BitVec.add_right_inj (word v 3) |>.mp same
          have h := congrArg BitVec.toNat offs
          simp only [BitVec.toNat_ofNat] at h
          omega
        have different : (scoreAt (word v 3) (pos+1) == scoreAt (word v 3) (i+1)) = false := beq_eq_false_iff_ne.mpr ne
        simp only [different,Bool.not_false,↓reduceIte] at step
        obtain ⟨w,finalMem,rest,post⟩ := ih (i+1) (by omega) (by omega) c last cs nextFrame
        exact ⟨w,finalMem,((invoke.trans step).trans rest).mono (by omega),post⟩
  exact loop (pos+1) 0 (by omega) (Nat.zero_add _) v m ⟨by simp [scoreAt],rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (KeptBytes.refl ..)

end ProvableZdr.Llama2c.Compute.Forward.Softmax.Exp
