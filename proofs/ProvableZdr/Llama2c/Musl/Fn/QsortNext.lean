import ProvableZdr.Llama2c.Musl.Fn.QsortInsert
import ProvableZdr.Llama2c.Musl.Fn.QsortState

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

/-- The actual call reached after testing the end, the pair bit, and (for
separate trees) the remaining array length. -/
noncomputable def buildSite (u : Tree) (mask : Nat) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :=
  if u.endIdx<32000 then
    if HMod.hMod mask 4=3 then siftSite true v m s
    else if size (u.rank-1)<32000-u.endIdx then siftSite false v m s
    else block 12 Fn.__qsort_r.b12 v m s
  else block 19 Fn.__qsort_r.b19 v m s

def BuildIndex (u : Tree) (mask : Nat) (v : Regs) : Prop :=
  u.endIdx<32000 → HMod.hMod mask 4≠3 → (word v 12).setWidth 32=BitVec.ofNat 32 (u.rank-1)

theorem prepare {t u earlier mask v m} (s : List (Frame KernelData))
    (live : Live t u mask v) (sh : Shape u earlier mask)
    (array : t.base.toNat+512000 ≤ Memory.userLimit) (bound : u.endIdx ≤ 32000) (sizes : Sizes t m) :
    ∃ w, StepsLe image 12 (block 9 Fn.__qsort_r.b9 v m s) (buildSite u mask w m s) ∧
      Live t u mask w ∧ BuildIndex u mask w ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  obtain ⟨x,head,lx,dx,cx⟩ := headTest v m s live array bound
  by_cases room : u.endIdx<32000
  · rw [ite_eq_left room] at head
    have first := StepsLe.blockAt lookup head (by decide : max 1 (Fn.__qsort_r.counts 9).length ≤ 2)
    obtain ⟨y,test,ly,dy,cy⟩ := pairTest x m s lx sh
    by_cases pair : HMod.hMod mask 4=3
    · rw [ite_eq_left pair] at test
      have second := StepsLe.blockAt lookup test (by decide : max 1 (Fn.__qsort_r.counts 10).length ≤ 4)
      simp only [buildSite,room,pair,↓reduceIte]
      exact ⟨y,(first.trans second).mono (by decide),ly,fun _ sep => False.elim (sep pair),dy.trans dx,cy.trans cx⟩
    · rw [ite_eq_right pair] at test
      have second := StepsLe.blockAt lookup test (by decide : max 1 (Fn.__qsort_r.counts 10).length ≤ 4)
      obtain ⟨z,choice,lz,idx,dz,cz⟩ := choose y m s ly sh pair room sizes
      simp only [buildSite,room,pair,↓reduceIte]
      by_cases enough : size (u.rank-1)<32000-u.endIdx
      all_goals
        simp only [enough,↓reduceIte] at choice ⊢
        have third := StepsLe.blockAt lookup choice (by decide : max 1 (Fn.__qsort_r.counts 11).length ≤ 6)
        exact ⟨z,(first.trans second).trans third,lz,fun _ _ => idx,dz.trans (dy.trans dx),cz.trans (cy.trans cx)⟩
  · rw [ite_eq_right room] at head
    have first := StepsLe.blockAt lookup head (by decide : max 1 (Fn.__qsort_r.counts 9).length ≤ 12)
    simp only [buildSite,room,↓reduceIte]
    exact ⟨x,first,lx,fun h _ => False.elim (room h),dx,cx⟩

/-- Return from the common singleton insertion point to the next call, including
the optimized rank-one path that skips the normal header tests. -/
theorem appendNext {t u earlier mask v m} (s : List (Frame KernelData)) (live : Live t u mask v)
    (sh : Shape u earlier mask) (sep : HMod.hMod mask 4≠3) (room : u.endIdx<32000)
    (idx : (word v 12).setWidth 32=BitVec.ofNat 32 (u.rank-1))
    (array : t.base.toNat+512000 ≤ Memory.userLimit) (sizes : Sizes t m) :
    let q := newLeaf u
    let mask' := 2^(u.rank-q.rank)*mask+1
    ∃ w, StepsLe image 32 (block 14 Fn.__qsort_r.b14 v m s) (buildSite q mask' w m s) ∧
      Live t q mask' w ∧ Shape q (u::earlier) mask' ∧ BuildIndex q mask' w ∧
      q.endIdx=u.endIdx+1 ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  let q := newLeaf u
  obtain ⟨x,test,lx,ix,dx,cx⟩ := rankTest s live sh.forest.bits.1
  by_cases one : u.rank=1
  · rw [ite_eq_left one] at test
    have first := StepsLe.blockAt lookup test (by decide : max 1 (Fn.__qsort_r.counts 14).length ≤ 2)
    obtain ⟨y,jump,ly,shape,end_,pair,dy,cy⟩ := insertZero s lx sh sep one room array
    have eq : 2^(u.rank-q.rank)*mask+1=2*mask+1 := by simp [q,newLeaf,one]
    change ∃ w, StepsLe image 32 _ (buildSite q (2^(u.rank-q.rank)*mask+1) w m s) ∧ _
    rw [eq]
    by_cases more : q.endIdx<32000
    all_goals
      change (block 15 Fn.__qsort_r.b15 x m s).blockStep image = .next (if q.endIdx<32000 then _ else _) at jump
      simp only [more,↓reduceIte] at jump
      simp only [buildSite,more,pair,↓reduceIte]
      have last := StepsLe.blockAt lookup jump (by decide : max 1 (Fn.__qsort_r.counts 15).length ≤ 6)
      refine ⟨y,(first.trans last).mono (by decide),ly,shape,?_,end_,dy.trans dx,cy.trans cx⟩
      intro _ separate; exact False.elim (separate pair)
  · rw [ite_eq_right one] at test
    have first := StepsLe.blockAt lookup test (by decide : max 1 (Fn.__qsort_r.counts 14).length ≤ 2)
    have ir : (word x 12).setWidth 32=BitVec.ofNat 32 (u.rank-1) := ix ▸ idx
    have small := sh.forest.bits.1
    obtain ⟨y,count,ly,iy,dy,cy⟩ := shiftTest s lx ir (by omega)
    have second := StepsLe.blockAt lookup count (by decide : max 1 (Fn.__qsort_r.counts 6).length ≤ 2)
    have nz := (gapWhenSeparate sh sep).1
    obtain ⟨z,shift,lz,shape,end_,dz,cz⟩ := shiftInsert s ly sh sep (by omega) (iy ▸ ir)
    obtain ⟨w,ready,lw,index,dw,cw⟩ := prepare s lz shape array (by omega) sizes
    exact ⟨w,(((first.trans second).trans shift).trans ready).mono (by decide),lw,shape,index,end_,
      dw.trans (dz.trans (dy.trans dx)),cw.trans (cz.trans (cy.trans cx))⟩

end ProvableZdr.Llama2c.Qsort
