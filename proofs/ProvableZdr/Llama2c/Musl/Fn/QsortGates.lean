import ProvableZdr.Llama2c.Musl.Fn.QsortBuild
import ProvableZdr.Llama2c.Img.Evals478
import ProvableZdr.Llama2c.Img.Evals479
import ProvableZdr.Llama2c.Img.Evals485

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

set_option maxRecDepth 8192 in
theorem lookup : image.func "__qsort_r"=some (Fn.__qsort_r.ir place___qsort_r) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__qsort_r.fn,place___qsort_r⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__qsort_r")) rfl

noncomputable abbrev block (i : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData)) : Thread KernelData := ⟨"__qsort_r",i,0,⟨v,body place___qsort_r,m⟩,s⟩

structure Header where
  base : BitVec 64
  sp : BitVec 64

/-- Registers live at the outer build header. RBX:R13 is the two-word forest
mask (low word first). R10D is its base rank and R15 points to the scaled sizes. -/
structure Live (t : Header) (u : Tree) (mask : Nat) (v : Regs) : Prop where
  sp : word v 4=t.sp
  head : word v 7=cell t.base u.root
  high : word v 5=cell t.base 31999
  lowMask : word v 3=BitVec.ofNat 64 mask
  highMask : word v 13=0
  rank : (word v 10).setWidth 32=BitVec.ofNat 32 u.rank
  width : word v 14=16
  lp : word v 15=t.sp+64

local macro "end_guard" hyp:ident : tactic => `(tactic|
  (simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__qsort_r.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
   obtain ⟨sp,hd,top,low,high,rank,width,lp⟩ := $hyp
   exact ⟨_,rfl,⟨sp,hd,top,low,high,rank,width,lp⟩,rfl,rfl⟩))

theorem headTest {t u mask} (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (h : Live t u mask v)
    (array : t.base.toNat+512000 ≤ Memory.userLimit) (bound : u.endIdx ≤ 32000) :
    ∃ w, (block 9 Fn.__qsort_r.b9 v m s).blockStep image = .next
      (if u.endIdx<32000 then block 10 Fn.__qsort_r.b10 w m s else block 19 Fn.__qsort_r.b19 w m s) ∧
      Live t u mask w ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  have ru := u.root_inside
  have p : (word v 7).toNat=t.base.toNat+16*u.root := h.head ▸ toNat_add_ofNat array (by omega : 16*u.root<512000)
  have q : (word v 5).toNat=t.base.toNat+16*31999 := h.high ▸ toNat_add_ofNat array (by decide : 16*31999<512000)
  have iff_ : (word v 7).toNat<(word v 5).toNat ↔ u.endIdx<32000 := by unfold Tree.root at p ru; omega
  rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b9_eval]
  unfold word at iff_
  simp only [Refine.cmpSpec_CF,iff_]
  by_cases more : u.endIdx<32000 <;> simp only [more,decide_true,decide_false,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,↓reduceIte] <;> end_guard h

private theorem low2 (x : BitVec 64) : (((~~~x).setWidth 32 &&& 3)=0) ↔ x &&& 3=3 := by
  simp only [←BitVec.toNat_inj,BitVec.toNat_and,BitVec.toNat_setWidth,BitVec.toNat_not]
  have mask (n : Nat) : n &&& 3=n % 4 := Nat.and_two_pow_sub_one_eq_mod n 2
  change ((2^64-1-x.toNat) % 2^32 &&& 3)=0 ↔ x.toNat &&& 3=3
  rw [mask,mask]; have := x.isLt; omega
private theorem mask2 {mask : Nat} (bound : mask<2^22) :
    BitVec.ofNat 64 mask &&& 3=3 ↔ mask % 4=3 := by
  rw [←BitVec.toNat_inj,BitVec.toNat_and]
  change mask % 2^64 &&& (2^2-1)=3 ↔ _
  rw [Nat.mod_eq_of_lt (by omega),Nat.and_two_pow_sub_one_eq_mod]

theorem pairTest {t u mask earlier} (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (h : Live t u mask v)
    (sh : Shape u earlier mask) :
    ∃ w, (block 10 Fn.__qsort_r.b10 v m s).blockStep image = .next
      (if mask % 4=3 then block 16 Fn.__qsort_r.b16 w m s else block 11 Fn.__qsort_r.b11 w m s) ∧
      Live t u mask w ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  have rel : ((~~~(v[3].get 64)).setWidth 32 &&& 3=0) ↔ mask % 4=3 := by
    rw [low2]; change word v 3 &&& 3=3 ↔ _; rw [h.lowMask]; exact mask2 (maskFits sh)
  rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b10_eval]
  simp only [andFlags,Option.getD_some,beq_iff_eq,rel]
  by_cases pair : mask % 4=3 <;> simp only [pair,↓reduceIte] <;> end_guard h

end ProvableZdr.Llama2c.Qsort
