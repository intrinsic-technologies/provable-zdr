import ProvableZdr.Llama2c.Musl.Fn.QsortExtractGate
import ProvableZdr.Llama2c.Img.Evals482

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

def leftMask (mask : Nat) := 2*(mask-1)+1

theorem splitWords {u earlier mask} (sh : Shape u earlier mask) :
    let p := BitVec.ofNat 64 mask
    shrdResult 62 p 0=0 ∧ ((p <<< (2:Nat) >>> (1:Nat)) ^^^ 3)=BitVec.ofNat 64 (leftMask mask) := by
  have fit := maskFits sh
  have odd := Nat.mod_two_eq_one_iff_testBit_zero.mpr sh.forest.bits.2.1
  have val : (BitVec.ofNat 64 mask).toNat=mask := Nat.mod_eq_of_lt (by omega)
  have flip : (2*mask ^^^ 3)=leftMask mask := by
    have q := @Nat.xor_div_two_pow (2*mask) 3 2
    have r := @Nat.xor_mod_two_pow (2*mask) 3 2
    change (2*mask ^^^ 3)/4=(2*mask)/4 ^^^ 0 at q
    change (2*mask ^^^ 3)%4=(2*mask)%4 ^^^ 3 at r
    rw [Nat.xor_zero] at q
    rw [show (2*mask)%4=2 by omega] at r
    change (2*mask ^^^ 3)%4=1 at r
    unfold leftMask; omega
  constructor
  · have clear := (insertWords sh (by decide : 0<2) (by decide)).1
    change (BitVec.ofNat 64 mask >>> (62:Nat) ||| (0 : BitVec 64) <<< (2:Nat))=0
    rw [show (BitVec.ofNat 64 mask >>> (62:Nat))=0 from clear]; decide
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_xor,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,val,Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    change ((mask*4)%2^64/2 ^^^ 3)=(leftMask mask)%2^64
    rw [Nat.mod_eq_of_lt (by omega : mask*4<2^64),Nat.mod_eq_of_lt (by unfold leftMask; omega : leftMask mask<2^64),
      show mask*4/2=2*mask by omega,flip]

structure SplitRegs (t : Header) (right : Tree) (mask : Nat) (v : Regs) : Prop where
  low : word v 3=BitVec.ofNat 64 mask
  high : word v 13=0
  rightRank : (word v 5).setWidth 32=BitVec.ofNat 32 right.rank
  rightHead : word v 12=cell t.base right.root
  width : word v 14=16
  lp : word v 15=t.sp+64

theorem SplitRegs.kept {t u mask v w} (r : SplitRegs t u mask v) (saved : CalleeSavedKept v w) :
    SplitRegs t u mask w := by
  obtain ⟨b,p,x,h,width,lp,_⟩ := saved
  exact ⟨b.trans r.low,h.trans r.high,p ▸ r.rightRank,x.trans r.rightHead,width.trans r.width,lp.trans r.lp⟩

/-- The split dispatch uses the right child rank as a signed index into the
size table, and saves its root in R12 across the call on the left child. -/
theorem splitRegisters {t u earlier mask v m} (s : List (Frame KernelData)) (reg : Extract t u mask v)
    (sh : Shape u earlier mask) (branch : 2≤u.rank) :
    ∃ w, (block 23 Fn.__qsort_r.b23 v m s).blockStep image=.next (block 24 Fn.__qsort_r.b24 w m s) ∧
      SplitRegs t u.right (leftMask mask) w ∧ word w 4=t.sp ∧ word w 7=cell t.base u.root ∧ word w 6=16 ∧
      word w 2=BitVec.ofNat 64 u.right.rank ∧ (word w 9).setWidth 32=BitVec.ofNat 32 u.left.rank ∧
      w[22]=v[22] ∧ savedControls w=savedControls v := by
  have low : v[3].get 64=BitVec.ofNat 64 mask := reg.low
  have high : v[13].get 64=0 := reg.high
  have small := sh.forest.bits.1
  have sub (k : Nat) (ok : k≤u.rank) :
      (v[10].get 64-BitVec.ofNat 64 k).setWidth 32=BitVec.ofNat 32 (u.rank-k) := by
    change (word v 10-BitVec.ofNat 64 k).setWidth 32=_
    rw [Refine.setWidth_sub _ _ (by decide : 32≤64),reg.rank,BitVec.setWidth_ofNat_of_le (by decide : 32≤64)]
    exact BitVec.ofNat_sub_ofNat_of_le u.rank k (by omega) ok
  have one : (v[10].get 64-1).setWidth 32=BitVec.ofNat 32 u.left.rank := sub 1 (by omega)
  have two : (v[10].get 64-2).setWidth 32=BitVec.ofNat 32 u.right.rank := sub 2 branch
  have fit : u.right.rank≤21 := by change u.rank-2≤21; omega
  have value : (BitVec.ofNat 32 u.right.rank).toNat=u.right.rank := Nat.mod_eq_of_lt (by omega)
  have msb := BitVec.msb_eq_false_iff_two_mul_lt.mpr (show 2*(BitVec.ofNat 32 u.right.rank).toNat<2^32 by rw [value]; omega)
  have sx := BitVec.signExtend_eq_setWidth_of_msb_false (v:=64) msb
  have hd : v[7].get 64-v[14].get 64=cell t.base u.right.root := by
    change word v 7-word v 14=_; rw [reg.head,reg.width]
    exact (show cell t.base u.root-16=cell t.base u.root+(-16) by bv_omega).trans (u.addresses branch t.base).1
  obtain ⟨clear,maskEq⟩ := splitWords sh
  rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b23_eval]
  simp only [low,high,clear,maskEq,one,two,sx,hd,Thread.transfer_jump_local,Thread.enter_of_func lookup,
    Fn.__qsort_r.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  have down (k : Nat) : ((BitVec.ofNat 32 k).setWidth 64).setWidth 32=BitVec.ofNat 32 k := by
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32≤64),BitVec.setWidth_eq]
  refine ⟨_,rfl,⟨?_,rfl,down _,rfl,reg.width,reg.lp⟩,reg.sp,reg.head,reg.width,?_,down _,rfl,rfl⟩
  · exact BitVec.or_zero
  · exact BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32≤64) (by omega : u.right.rank<2^32)

end ProvableZdr.Llama2c.Qsort
