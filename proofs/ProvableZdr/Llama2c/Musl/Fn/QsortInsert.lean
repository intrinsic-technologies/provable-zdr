import ProvableZdr.Llama2c.Musl.Fn.QsortResume

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

local macro "local_jump" : tactic => `(tactic|
  simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__qsort_r.ir,
    Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some])

local macro "same_live" h:ident : tactic => `(tactic|
  (obtain ⟨sp,hd,top,low,high,rank,width,lp⟩ := $h
   exact ⟨_,rfl,⟨sp,hd,top,low,high,rank,width,lp⟩,rfl,rfl,rfl⟩))

theorem rankTest {t u mask v m} (s : List (Frame KernelData)) (live : Live t u mask v) (small : u.rank ≤ 21) :
    ∃ w, (block 14 Fn.__qsort_r.b14 v m s).blockStep image = .next
       (if u.rank=1 then block 15 Fn.__qsort_r.b15 w m s else block 6 Fn.__qsort_r.b6 w m s) ∧
      Live t u mask w ∧ word w 12=word v 12 ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  have rank : (v[10].get 64).setWidth 32=BitVec.ofNat 32 u.rank := live.rank
  have eq : BitVec.ofNat 32 u.rank=1 ↔ u.rank=1 := by
    rw [←BitVec.toNat_inj]
    change HMod.hMod u.rank (2^32)=1 ↔ _
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b14_eval,cmpSpec_ZF]
  simp only [rank,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,eq]
  by_cases one : u.rank=1 <;> simp only [one,not_true_eq_false,not_false_eq_true,↓reduceIte] <;> local_jump <;> same_live live

private theorem countOfNat (k : Nat) (hi : k<64) :
    shiftCount 64 ((BitVec.ofNat 32 k).setWidth 8)=k := by
  rw [BitVec.setWidth_ofNat_of_le (by decide : 8 ≤ 32)]
  change HMod.hMod (HMod.hMod k (2^8)) 64=k
  rw [Nat.mod_eq_of_lt (by omega : k<2^8),Nat.mod_eq_of_lt hi]

/-- The release shift counts are all below 64. The alternative high-word-only
block is unreachable on the singleton insertion path. -/
theorem shiftTest {t u mask v m} (s : List (Frame KernelData)) (live : Live t u mask v) {k}
    (count : (word v 12).setWidth 32=BitVec.ofNat 32 k) (small : k≤21) :
    ∃ w, (block 6 Fn.__qsort_r.b6 v m s).blockStep image = .next (block 7 Fn.__qsort_r.b7 w m s) ∧
      Live t u mask w ∧ word w 12=word v 12 ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  have val : (BitVec.ofNat 32 k).toNat=k := Nat.mod_eq_of_lt (by omega)
  have lt : (BitVec.ofNat 32 k).toInt < (63 : BitVec 32).toInt := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [val]; omega),val]
    change (k:Int)<63; omega
  unfold word at count
  rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b6_eval]
  simp only [count,Refine.cmpSpec_lt,lt,decide_true,Bool.or_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  local_jump; same_live live

/-- Given an old rank above one, construct the rank-one singleton using musl's
two variable machine shifts, then advance the head to the next cell. -/
theorem shiftInsert {t u earlier mask v m} (s : List (Frame KernelData)) (live : Live t u mask v)
    (sh : Shape u earlier mask) (sep : HMod.hMod mask 4≠3) (big : 1<u.rank)
    (index : (word v 12).setWidth 32=BitVec.ofNat 32 (u.rank-1)) :
    let q := newLeaf u
    let newMask := 2^(u.rank-q.rank)*mask+1
    ∃ w, StepsLe image 14 (block 7 Fn.__qsort_r.b7 v m s) (block 9 Fn.__qsort_r.b9 w m s) ∧
      Live t q newMask w ∧ Shape q (u::earlier) newMask ∧ q.endIdx=u.endIdx+1 ∧
      w[22]=v[22] ∧ savedControls w=savedControls v := by
  let q := newLeaf u
  let k := u.rank-1
  have small : k≤21 := by have := sh.forest.bits.1; dsimp [k]; omega
  have pos : 0<k := by dsimp [k]; omega
  have rank : q.rank=1 := by simp [q,newLeaf,show u.rank≠1 by omega]
  have num : (v[12].get 64).setWidth 32=BitVec.ofNat 32 k := index
  have low : v[3].get 64=BitVec.ofNat 64 mask := live.lowMask
  have high : v[13].get 64=0 := live.highMask
  have complement : 64-BitVec.ofNat 32 k = BitVec.ofNat 32 (64-k) :=
    BitVec.ofNat_sub_ofNat_of_le 64 k (by omega) (by omega)
  obtain ⟨upper,lower⟩ := insertWords sh pos small
  have g := countOfNat k (by omega)
  have c := countOfNat (64-k) (by omega)
  obtain ⟨shape,end_⟩ := appendLeaf sh sep
  have first : ∃ x, (block 7 Fn.__qsort_r.b7 v m s).blockStep image = .next (block 8 Fn.__qsort_r.b8 x m s) ∧
      BuildRegs t (2^k*mask+1) x ∧ word x 7=cell t.base u.root ∧ (word x 10).setWidth 32=1 ∧
      x[22]=v[22] ∧ savedControls x=savedControls v := by
    rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b7_eval]
    have zero (a : Nat) : (0 : BitVec 64) <<< a = 0 := BitVec.zero_shiftLeft a
    simp only [num,low,high,complement,g,c,zero,upper,lower]
    local_jump
    exact ⟨_,rfl,⟨live.sp,live.high,rfl,rfl,live.width,live.lp⟩,live.head,rfl,rfl,rfl⟩
  obtain ⟨x,jump,regs,head,one,df,ctrl⟩ := first
  obtain ⟨w,step,hw,dw,cw⟩ := advanceHead (q:=q) s regs (head ▸ nextHead t.base end_)
    (one.trans (by rw [rank]; rfl))
  refine ⟨w,(StepsLe.blockAt lookup jump (by decide : max 1 (Fn.__qsort_r.counts 7).length ≤ 13)).trans
      (StepsLe.blockAt lookup step (by decide : max 1 (Fn.__qsort_r.counts 8).length ≤ 1)),
    ?_,shape,end_,dw.trans df,cw.trans ctrl⟩
  change Live t q (2^(u.rank-q.rank)*mask+1) w
  rw [rank]; exact hw

/-- With rank one, the optimized path inserts a rank-zero singleton and
goes straight to the next paired sift, or to final trinkle at the last record. -/
theorem insertZero {t u earlier mask v m} (s : List (Frame KernelData)) (live : Live t u mask v)
    (sh : Shape u earlier mask) (sep : HMod.hMod mask 4≠3) (one : u.rank=1) (room : u.endIdx<32000)
    (array : t.base.toNat+512000 ≤ Memory.userLimit) :
    let q := newLeaf u
    ∃ w, (block 15 Fn.__qsort_r.b15 v m s).blockStep image = .next
      (if q.endIdx<32000 then block 16 Fn.__qsort_r.b16 w m s else block 19 Fn.__qsort_r.b19 w m s) ∧
      Live t q (2*mask+1) w ∧ Shape q (u::earlier) (2*mask+1) ∧ q.endIdx=u.endIdx+1 ∧
      HMod.hMod (2*mask+1) 4=3 ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  let q := newLeaf u
  have qRank : q.rank=0 := by simp [q,newLeaf,one]
  obtain ⟨shape,end_⟩ := appendLeaf sh sep
  change Shape q (u::earlier) (2^(u.rank-q.rank)*mask+1) at shape
  rw [qRank,one,Nat.sub_zero,Nat.pow_one] at shape
  have pair := (adjacentBit shape).mpr ⟨u,earlier,rfl,by omega⟩
  have head : v[7].get 64+v[14].get 64=cell t.base q.root := by
    change word v 7+word v 14=_
    rw [live.head,live.width]; exact nextHead _ end_
  have high : v[5].get 64=cell t.base 31999 := live.high
  have low : v[3].get 64=BitVec.ofNat 64 mask := live.lowMask
  have upper : v[13].get 64=0 := live.highMask
  have carry : shldResult 1 (0 : BitVec 64) (BitVec.ofNat 64 mask)=0 := by
    have shr := (insertWords sh (by decide : 0<1) (by decide)).1
    change ((0 : BitVec 64) <<< (1 : Nat)) ||| (BitVec.ofNat 64 mask >>> (64-1))=0
    rw [shr]; decide
  have doubled : BitVec.ofNat 64 mask+BitVec.ofNat 64 mask+1=BitVec.ofNat 64 (2*mask+1) := by
    rw [Nat.two_mul,BitVec.ofNat_add,BitVec.ofNat_add]; rfl
  have qr := q.root_inside
  have qe : q.endIdx=u.endIdx+1 := end_
  have hd : (cell t.base q.root).toNat=t.base.toNat+16*q.root :=
    toNat_add_ofNat array (by omega : 16*q.root<512000)
  have top : (cell t.base 31999).toNat=t.base.toNat+16*31999 :=
    toNat_add_ofNat array (by decide : 16*31999<512000)
  have iff_ : (cell t.base q.root).toNat<(cell t.base 31999).toNat ↔ q.endIdx<32000 := by
    have root : q.root=q.endIdx-1 := rfl
    omega
  change ∃ w, (block 15 Fn.__qsort_r.b15 v m s).blockStep image = .next (if q.endIdx<32000 then block 16 Fn.__qsort_r.b16 w m s else block 19 Fn.__qsort_r.b19 w m s) ∧ Live t q (2*mask+1) w ∧ _
  rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b15_eval]
  simp only [head,high,low,upper,carry,doubled,Refine.cmpSpec_CF,iff_]
  by_cases inside : q.endIdx<32000
  all_goals
    simp only [inside,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte]
    local_jump
    refine ⟨_,rfl,?_,shape,end_,pair,rfl,rfl⟩
    exact ⟨live.sp,rfl,live.high,rfl,rfl,by rw [qRank]; rfl,live.width,live.lp⟩

end ProvableZdr.Llama2c.Qsort
