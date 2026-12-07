import ProvableZdr.Llama2c.Musl.Fn.QsortTrustedRight

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

local macro "local_jump" : tactic => `(tactic|
  simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__qsort_r.ir,
    Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some])

private theorem restoreRight {t u mask v m} (s : List (Frame KernelData)) (reg : SplitRegs t u mask v)
    (sp : word v 4=t.sp) (one : Bool) (rank : one=true → u.rank=1) :
    ∃ w, (block (if one then 28 else 21) (if one then Fn.__qsort_r.b28 else Fn.__qsort_r.b21) v m s).blockStep image=
      .next (if one then block 29 Fn.__qsort_r.b29 w m s else block 22 Fn.__qsort_r.b22 w m s) ∧
      Extract t u mask w ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  cases one
  · simp only [Bool.false_eq_true,↓reduceIte]; rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b21_eval]; local_jump
    refine ⟨_,rfl,⟨sp,reg.rightHead,?_,reg.low,reg.high,reg.width,reg.lp⟩,rfl,rfl⟩
    change ((BitVec.setWidth 64 ((word v 5).setWidth 32)).setWidth 32)=_
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32≤64),BitVec.setWidth_eq,reg.rightRank]
  · simp only [↓reduceIte]; rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b28_eval]; local_jump
    refine ⟨_,rfl,⟨sp,reg.rightHead,?_,reg.low,reg.high,reg.width,reg.lp⟩,rfl,rfl⟩
    rw [rank rfl]; rfl

theorem splitResume {c u prev earlier mask v m} (s : List (Frame KernelData)) (reg : SplitRegs (header c) u mask v)
    (sh : Shape u (prev::earlier) mask) (sp : word v 4=stackAt c 1368) :
    ∃ w, StepsLe image 7 (block 27 Fn.__qsort_r.b27 v m s) (extractSite u (prev::earlier) w m s) ∧
      Extract (header c) u mask w ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  have rsp : v[4].get 64+32=(header c).sp := by
    change word v 4+32=_; rw [sp]; change c.rsp-2288+1368+32=c.rsp-888; bv_omega
  have rank : (v[5].get 64).setWidth 32=BitVec.ofNat 32 u.rank := reg.rightRank
  have first : ∃ x, (block 27 Fn.__qsort_r.b27 v m s).blockStep image=.next (if u.rank=1 then
      block 28 Fn.__qsort_r.b28 x m s else block 21 Fn.__qsort_r.b21 x m s) ∧
      SplitRegs (header c) u mask x ∧ word x 4=(header c).sp ∧ x[22]=v[22] ∧ savedControls x=savedControls v := by
    rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b27_eval,cmpSpec_ZF]
    simp only [rank,rsp,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,(rank32 sh.forest.bits.1).1]
    obtain ⟨lo,hi,rr,rh,width,lp⟩ := reg
    by_cases one : u.rank=1 <;> simp only [one,not_true_eq_false,not_false_eq_true,↓reduceIte] <;> local_jump <;>
      exact ⟨_,rfl,⟨lo,hi,rr,rh,width,lp⟩,rfl,rfl,rfl⟩
  obtain ⟨x,branch,lx,sx,dx,cx⟩ := first
  by_cases one : u.rank=1
  · rw [ite_eq_left one] at branch
    obtain ⟨y,go,ly,dy,cy⟩ := restoreRight s lx sx true (fun _ => one)
    have g := StepsLe.blockAt lookup branch (by decide : max 1 (Fn.__qsort_r.counts 27).length≤3)
    have h := StepsLe.blockAt lookup go (by decide : max 1 (Fn.__qsort_r.counts 28).length≤2)
    simp only [extractSite,Nat.le_of_eq one,List.cons_ne_nil,↓reduceIte]
    exact ⟨y,(g.trans h).mono (by decide),ly,dy.trans dx,cy.trans cx⟩
  · rw [ite_eq_right one] at branch
    obtain ⟨y,go,ly,dy,cy⟩ := restoreRight s lx sx false (fun h => Bool.noConfusion h)
    have g := StepsLe.blockAt lookup branch (by decide : max 1 (Fn.__qsort_r.counts 27).length≤3)
    have h := StepsLe.blockAt lookup go (by decide : max 1 (Fn.__qsort_r.counts 21).length≤2)
    obtain ⟨w,test,lw,dw,cw⟩ := extractRank s ly sh.forest.bits.1
    by_cases leaf : u.rank≤1
    all_goals
      simp only [extractSite,leaf,List.cons_ne_nil,↓reduceIte] at test ⊢
      have k := StepsLe.blockAt lookup test (by decide : max 1 (Fn.__qsort_r.counts 22).length≤2)
      exact ⟨w,(g.trans h).trans k,lw,dw.trans (dy.trans dx),cw.trans (cy.trans cx)⟩

/-- Remove an internal root. The caller repairs both children in order,
through the two linked trinkles and their checked continuations. -/
theorem splitStep {c keys L src m u earlier mask v} (s : List (Frame KernelData)) (stk : Stack c)
    (st : ArrayState c keys L m src) (bound : u.endIdx≤32000) (sh : Shape u earlier mask)
    (reg : Extract (header c) u mask v) (branch : 2≤u.rank) (df : v[22].get 1=0) (ord : ExtractOrder (keys ∘ src) u earlier) :
    let mask' := 2*leftMask mask+1
    ∃ w out f, StepsLe image (106918+1848*L) (block 23 Fn.__qsort_r.b23 v m s)
      (extractSite u.right (u.left::earlier) w out s) ∧ u.right.endIdx+1=u.endIdx ∧
      Shape u.right (u.left::earlier) mask' ∧ ArrayState c keys L out f ∧
      Extract (header c) u.right mask' w ∧ w[22]=v[22] ∧ savedControls w=savedControls v ∧
      ExtractOrder (keys ∘ f) u.right (u.left::earlier) := by
  obtain ⟨x,mid,g,left,lm,lx,sp,dx,cx,lorder⟩ := trustedLeft s stk st bound sh reg branch df
  obtain ⟨_,shape⟩ := split sh branch
  have end_ : u.right.endIdx+1=u.endIdx := by
    have eq := (u.partition branch).2.2.1; have pos := u.root_inside; unfold Tree.root at *; omega
  obtain ⟨y,out,f,right,rm,ly,sy,dy,cy,rorder⟩ := trustedRight s stk lm (by omega) shape lx sp (dx ▸ df)
  obtain ⟨w,back,lw,dw,cw⟩ := splitResume s ly shape sy
  exact ⟨w,out,f,((left.trans right).trans back).mono (by omega),end_,shape,rm,lw,
    dw.trans (dy.trans dx),cw.trans (cy.trans cx),splitOrder sh branch ord lorder rorder⟩

end ProvableZdr.Llama2c.Qsort
