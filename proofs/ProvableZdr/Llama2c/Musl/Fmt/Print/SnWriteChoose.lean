import ProvableZdr.Llama2c.Musl.Fmt.Print.SnWriteEntry

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

open Stdio
attribute [local irreducible] X86Proofs.memLoad

private theorem fitsFlags (x y : BitVec 64) (fit : x.toNat≤y.toNat) :
    ((cmpSpec x y).CF || (cmpSpec x y).ZF)=true := by
  rw [cmpSpec_ZF,Refine.cmpSpec_CF]
  rcases Nat.lt_or_eq_of_le fit with lt|eq
  · simp [lt]
  · simp [BitVec.eq_of_toNat_eq eq]

/-- The advertised capacity covers the pending span. CMOVA retains the
full pending length, and the zero-length case skips the first memcpy. -/
theorem snChoosePending {c S cookie m v f pending remaining dst}
    (r : SnRegisters c S cookie v) (file : FileAccess m f) (fp : word v 7=f)
    (slot : Region m cookie 16) (len : field m f 40 64-word v 6=pending)
    (limit : memLoad m (cookie+8#64) 64=remaining) (cursor : memLoad m cookie 64=dst)
    (fit : pending.toNat≤remaining.toNat) (s : List (Frame KernelData)) :
    ∃ w, (snAt 1 Fn.sn_write.b1 v m s).blockStep image=.next
        (if pending=0 then snAt 2 Fn.sn_write.b2 w m s else snAt 4 Fn.sn_write.b4 w m s) ∧
      SnRegisters c S cookie w ∧ word w 3=pending ∧ word w 7=dst ∧ word w 6=word v 6 ∧ word w 0=remaining := by
  have rd : Readable m (f+40#64) 8 := file.readAt 40 8 (by decide) (by decide)
  have room : Readable m (cookie+8#64) 8 := slot.readAt 8 8 (by decide) (by decide)
  have dest : Readable m cookie 8 := slot.rd0L rfl (by decide)
  have reg := r.cookie
  unfold word at fp reg len
  change memLoad m (f+40#64) 64-v[6].get 64=pending at len
  rw [Thread.blockStep_enter lookupSnWrite,Fn.sn_write.b1_eval]
  try dsimp only
  rw [fp,reg]
  erw [ite_eq_left rd,ite_eq_left room,ite_eq_left dest,limit,cursor,len]
  simp only [fitsFlags _ _ fit,Bool.not_true,Bool.false_eq_true,↓reduceIte,BitVec.and_self,Refine.testFlags_ZF]
  by_cases z : pending=0
  all_goals
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne,z,↓reduceIte,ne_eq,not_true_eq_false,not_false_eq_true,Thread.transfer_jump_local,
      Thread.enter_of_func lookupSnWrite,Fn.sn_write.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨?_,?edge,?fields⟩
    case edge => rfl
    case fields => exact ⟨⟨r.sp,r.file,r.cookie,r.fresh,r.count,r.high,r.ctrl,r.df⟩,rfl,rfl,rfl,rfl⟩

/-- The fresh span fits in the remaining cookie capacity after the pending
copy. CMOVBE chooses the incoming count. A zero count goes straight to
the terminating NUL. -/
theorem snChooseFresh {c S cookie m v remaining}
    (r : SnRegisters c S cookie v) (space : word v 0=remaining)
    (fit : (word c.args 2).toNat≤remaining.toNat) (s : List (Frame KernelData)) :
    ∃ w, (snAt 2 Fn.sn_write.b2 v m s).blockStep image=.next
      (if word c.args 2=0 then snAt 3 Fn.sn_write.b3 w m s else snAt 6 Fn.sn_write.b6 w m s) ∧
      SnRegisters c S cookie w ∧ word w 3=word c.args 2 ∧ word w 0=word c.args 2 ∧ word w 7=word v 7 := by
  have count := r.count
  unfold word at space count fit ⊢
  rw [Thread.blockStep_enter lookupSnWrite,Fn.sn_write.b2_eval]
  try dsimp only
  rw [space,count]
  simp only [fitsFlags _ _ fit,↓reduceIte,BitVec.and_self,Refine.testFlags_ZF]
  by_cases z : c.args[2].get 64=0
  all_goals
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne,z,↓reduceIte,ne_eq,not_true_eq_false,not_false_eq_true,Thread.transfer_jump_local,
      Thread.enter_of_func lookupSnWrite,Fn.sn_write.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨?_,?edge,?fields⟩
    case edge => rfl
    case fields => exact ⟨⟨r.sp,r.file,r.cookie,r.fresh,r.count,r.high,r.ctrl,r.df⟩,rfl,rfl,rfl⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
