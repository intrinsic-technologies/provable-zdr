import ProvableZdr.Llama2c.Musl.Fn.QsortGates

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

def Header.sizeSlot (t : Header) (i : Nat) := t.sp+64+BitVec.ofNat 64 (8*i)
def Sizes (t : Header) (m : KernelData) : Prop := ∀ i ≤ 21,
  Readable m (t.sizeSlot i) 8 ∧ memLoad m (t.sizeSlot i) 64=BitVec.ofNat 64 (16*size i)

private theorem minusRank {v : Regs} {r : Nat} (positive : 0<r) (small : r ≤ 21)
    (reg : (word v 10).setWidth 32=BitVec.ofNat 32 r) :
    ((word v 10 + 0xffffffffffffffff).setWidth 32)=BitVec.ofNat 32 (r-1) := by
  rw [BitVec.setWidth_add _ _ (by decide : 32 ≤ 64),reg]
  have eq : r=(r-1)+1 := by omega
  conv => lhs; rw [eq,BitVec.ofNat_add]
  bv_omega

private theorem indexExtend (n : Nat) (small : n ≤ 21) : (BitVec.ofNat 32 n).signExtend 64=BitVec.ofNat 64 n := by
  have val : (BitVec.ofNat 32 n).toNat=n := Nat.mod_eq_of_lt (by omega)
  have msb := BitVec.msb_eq_false_iff_two_mul_lt.mpr (show 2*(BitVec.ofNat 32 n).toNat<2^32 by rw [val]; omega)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false msb,BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) (by omega)]

theorem choose {t u mask earlier} (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (live : Live t u mask v) (sh : Shape u earlier mask) (separate : HMod.hMod mask 4≠3)
    (remaining : u.endIdx<32000) (sizes : Sizes t m) :
    ∃ w, (block 11 Fn.__qsort_r.b11 v m s).blockStep image = .next
      (if size (u.rank-1)<32000-u.endIdx then block 4 Fn.__qsort_r.b4 w m s else block 12 Fn.__qsort_r.b12 w m s) ∧
      Live t u mask w ∧ (word w 12).setWidth 32=BitVec.ofNat 32 (u.rank-1) ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  have pos := (gapWhenSeparate sh separate).1
  have small := sh.forest.bits.1
  have idx := minusRank (Nat.pos_of_ne_zero pos) small live.rank
  have sx := indexExtend (u.rank-1) (by omega)
  obtain ⟨rd,value⟩ := sizes (u.rank-1) (by omega)
  rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b11_eval]
  have idx' : (v[10].get 64-1).setWidth 32=BitVec.ofNat 32 (u.rank-1) := by
    change (word v 10-1).setWidth 32=_
    rw [show word v 10-1=word v 10+0xffffffffffffffff by bv_omega]; exact idx
  have addr : v[4].get 64+(BitVec.ofNat 64 (u.rank-1) <<< 3)+64=t.sizeSlot (u.rank-1) := by
    change word v 4+_+64=t.sp+64+BitVec.ofNat 64 (8*(u.rank-1))
    rw [live.sp,BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_mul,BitVec.mul_comm (BitVec.ofNat 64 (u.rank-1))]
    bv_omega
  have upto : u.root+(32000-u.endIdx)=31999 := by have := size_pos u.rank; unfold Tree.root Tree.endIdx at *; omega
  have diff : v[5].get 64-v[7].get 64=BitVec.ofNat 64 (16*(32000-u.endIdx)) := by
    change word v 5-word v 7=_
    rw [live.high,live.head,←upto,cell,cell,Nat.mul_add,BitVec.ofNat_add]; bv_omega
  have szBound := monoSize (u.rank-1) u.rank (by omega)
  have valueN : (BitVec.ofNat 64 (16*size (u.rank-1))).toNat=16*size (u.rank-1) :=
    Nat.mod_eq_of_lt (by unfold Tree.endIdx at remaining; omega)
  have distN : (BitVec.ofNat 64 (16*(32000-u.endIdx))).toNat=16*(32000-u.endIdx) := Nat.mod_eq_of_lt (by omega)
  simp only [idx',sx,addr,rd,↓reduceIte,value,diff,Refine.cmpSpec_CF,valueN,distN,decide_eq_true_eq]
  have iff_ : 16*size (u.rank-1)<16*(32000-u.endIdx) ↔ size (u.rank-1)<32000-u.endIdx := by omega
  obtain ⟨sp,hd,top,lo,high,rank,width,lp⟩ := live
  by_cases less : size (u.rank-1)<32000-u.endIdx
  all_goals
    simp only [iff_,less,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__qsort_r.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨_,rfl,⟨sp,hd,top,lo,high,rank,width,lp⟩,?_,rfl,rfl⟩
    change (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (u.rank-1))))=_
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]

end ProvableZdr.Llama2c.Qsort
