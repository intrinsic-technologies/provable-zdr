import ProvableZdr.Llama2c.Musl.Fn.QsortBuildLoop
import ProvableZdr.Llama2c.Img.Evals486

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

/-- The extraction loop reuses RBP to save the right child rank. RDI, R10,
the two mask words, the width, the size table and RSP remain live. -/
structure Extract (t : Header) (u : Tree) (mask : Nat) (v : Regs) : Prop where
  sp : word v 4=t.sp
  head : word v 7=cell t.base u.root
  rank : (word v 10).setWidth 32=BitVec.ofNat 32 u.rank
  low : word v 3=BitVec.ofNat 64 mask
  high : word v 13=0
  width : word v 14=16
  lp : word v 15=t.sp+64

theorem Live.extract {t u mask v} (h : Live t u mask v) : Extract t u mask v :=
  ⟨h.sp,h.head,h.rank,h.lowMask,h.highMask,h.width,h.lp⟩

noncomputable def extractSite (u : Tree) (earlier : List Tree) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :=
  if u.rank≤1 then
    if earlier=[] then block 34 Fn.__qsort_r.b34 v m s else block 29 Fn.__qsort_r.b29 v m s
  else block 23 Fn.__qsort_r.b23 v m s

local macro "local_jump" : tactic => `(tactic|
  simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__qsort_r.ir,
    Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some])
local macro "kept" h:ident : tactic => `(tactic|
  (obtain ⟨sp,head,rank,lo,hi,width,lp⟩ := $h
   exact ⟨_,rfl,⟨sp,head,rank,lo,hi,width,lp⟩,rfl,rfl⟩))

theorem rank32 {r : Nat} (small : r≤21) :
    (BitVec.ofNat 32 r=1 ↔ r=1) ∧ (BitVec.ofNat 32 r).toInt=(r:Int) := by
  have v : (BitVec.ofNat 32 r).toNat=r := Nat.mod_eq_of_lt (by omega)
  exact ⟨by rw [←BitVec.toNat_inj,v]; rfl,by rw [BitVec.toInt_eq_toNat_of_lt (by rw [v]; omega),v]⟩

theorem extractRank {t u mask v m} (s : List (Frame KernelData)) (reg : Extract t u mask v) (small : u.rank≤21) :
    ∃ w, (block 22 Fn.__qsort_r.b22 v m s).blockStep image = .next (if u.rank≤1 then
      block 29 Fn.__qsort_r.b29 w m s else block 23 Fn.__qsort_r.b23 w m s) ∧
      Extract t u mask w ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  have r : (v[10].get 64).setWidth 32=BitVec.ofNat 32 u.rank := reg.rank
  obtain ⟨eq,integer⟩ := rank32 small
  rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b22_eval,cmpSpec_ZF,Refine.cmpSpec_lt]
  have one : (1 : BitVec 32).toInt=1 := rfl
  by_cases leaf : u.rank≤1
  · have yes : ((BitVec.ofNat 32 u.rank == 1) || decide ((u.rank:Int)<1)) = true := by
      obtain zr|one : u.rank=0 ∨ u.rank=1 := by omega
      · rw [zr]; decide
      · rw [one]; decide
    simp only [r,integer,one,yes,leaf,↓reduceIte]; local_jump; kept reg
  · have no : (BitVec.ofNat 32 u.rank == 1)=false := beq_eq_false_iff_ne.mpr (fun h => leaf (Nat.le_of_eq (eq.mp h)))
    have lt : ¬ (u.rank:Int)<1 := by omega
    simp only [r,integer,one,no,lt,decide_false,Bool.false_or,Bool.false_eq_true,leaf,↓reduceIte]; local_jump; kept reg

theorem extractOne {t u mask v m} (s : List (Frame KernelData)) (reg : Extract t u mask v) (small : u.rank≤21) :
    ∃ w, (block 37 Fn.__qsort_r.b37 v m s).blockStep image = .next (if u.rank=1 then
      block 38 Fn.__qsort_r.b38 w m s else block 22 Fn.__qsort_r.b22 w m s) ∧
      Extract t u mask w ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  have r : (v[10].get 64).setWidth 32=BitVec.ofNat 32 u.rank := reg.rank
  rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b37_eval,cmpSpec_ZF]
  simp only [r,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,(rank32 small).1]
  by_cases one : u.rank=1 <;> simp only [one,not_true_eq_false,not_false_eq_true,↓reduceIte] <;> local_jump <;> kept reg

theorem extractMask {t u mask v m earlier} (s : List (Frame KernelData)) (reg : Extract t u mask v)
    (sh : Shape u earlier mask) :
    ∃ w, (block 38 Fn.__qsort_r.b38 v m s).blockStep image = .next (if earlier=[] then
      block 39 Fn.__qsort_r.b39 w m s else block 29 Fn.__qsort_r.b29 w m s) ∧
      Extract t u mask w ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  have low : v[3].get 64=BitVec.ofNat 64 mask := reg.low
  have single : BitVec.ofNat 64 mask=1 ↔ earlier=[] := by
    cases sh.forest with
    | one => simp
    | cons prev _ lt => simp only [List.cons_ne_nil,iff_false]; exact (uncons_bits prev lt).1
  rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b38_eval,cmpSpec_ZF]
  simp only [low,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,single]
  by_cases stop : earlier=[] <;> simp only [stop,not_true_eq_false,not_false_eq_true,↓reduceIte] <;> local_jump <;> kept reg

theorem extractStop {t u mask v m} (s : List (Frame KernelData)) (reg : Extract t u mask v) :
    ∃ w, StepsLe image 3 (block 39 Fn.__qsort_r.b39 v m s) (block 34 Fn.__qsort_r.b34 w m s) ∧
      Extract t u mask w ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  have zero : v[13].get 64=0 := reg.high
  have first : ∃ x, (block 39 Fn.__qsort_r.b39 v m s).blockStep image=.next (block 40 Fn.__qsort_r.b40 x m s) ∧
      Extract t u mask x ∧ x[22]=v[22] ∧ savedControls x=savedControls v := by
    rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b39_eval]
    simp only [zero,BitVec.and_self,Refine.testFlags_ZF,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    local_jump; kept reg
  obtain ⟨x,jump,hx,dx,cx⟩ := first
  have last : ∃ w, (block 40 Fn.__qsort_r.b40 x m s).blockStep image=.next (block 34 Fn.__qsort_r.b34 w m s) ∧
      Extract t u mask w ∧ w[22]=x[22] ∧ savedControls w=savedControls x := by
    rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b40_eval]; local_jump; kept hx
  obtain ⟨w,step,hw,dw,cw⟩ := last
  exact ⟨w,(StepsLe.blockAt lookup jump (by decide : max 1 (Fn.__qsort_r.counts 39).length≤2)).trans
    (StepsLe.blockAt lookup step (by decide : max 1 (Fn.__qsort_r.counts 40).length≤1)),hw,dw.trans dx,cw.trans cx⟩

end ProvableZdr.Llama2c.Qsort
