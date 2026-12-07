import ProvableZdr.Llama2c.Musl.Fn.QsortExtract

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

theorem extractPrepare {t u earlier mask v m} (s : List (Frame KernelData)) (reg : Extract t u mask v)
    (sh : Shape u earlier mask) :
    ∃ w, StepsLe image 7 (block 37 Fn.__qsort_r.b37 v m s) (extractSite u earlier w m s) ∧
      Extract t u mask w ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  obtain ⟨x,g,lx,dx,cx⟩ := extractOne s reg sh.forest.bits.1
  by_cases one : u.rank=1
  · rw [ite_eq_left one] at g
    have first := StepsLe.blockAt lookup g (by decide : max 1 (Fn.__qsort_r.counts 37).length≤2)
    have leaf := Nat.le_of_eq one
    obtain ⟨y,h,ly,dy,cy⟩ := extractMask s lx sh
    by_cases empty : earlier=[]
    · rw [ite_eq_left empty] at h
      have second := StepsLe.blockAt lookup h (by decide : max 1 (Fn.__qsort_r.counts 38).length≤2)
      obtain ⟨w,stop,lw,dw,cw⟩ := extractStop s ly
      simp only [extractSite,leaf,empty,↓reduceIte]
      exact ⟨w,(first.trans second).trans stop,lw,dw.trans (dy.trans dx),cw.trans (cy.trans cx)⟩
    · rw [ite_eq_right empty] at h
      have second := StepsLe.blockAt lookup h (by decide : max 1 (Fn.__qsort_r.counts 38).length≤2)
      simp only [extractSite,leaf,empty,↓reduceIte]
      exact ⟨y,(first.trans second).mono (by decide),ly,dy.trans dx,cy.trans cx⟩
  · rw [ite_eq_right one] at g
    have first := StepsLe.blockAt lookup g (by decide : max 1 (Fn.__qsort_r.counts 37).length≤2)
    obtain ⟨y,h,ly,dy,cy⟩ := extractRank s lx sh.forest.bits.1
    by_cases leaf : u.rank≤1
    · have empty : earlier≠[] := by intro eq; subst earlier; exact one (terminal sh leaf).2.1
      rw [ite_eq_left leaf] at h
      have second := StepsLe.blockAt lookup h (by decide : max 1 (Fn.__qsort_r.counts 22).length≤2)
      simp only [extractSite,leaf,empty,↓reduceIte]
      exact ⟨y,(first.trans second).mono (by decide),ly,dy.trans dx,cy.trans cx⟩
    · rw [ite_eq_right leaf] at h
      have second := StepsLe.blockAt lookup h (by decide : max 1 (Fn.__qsort_r.counts 22).length≤2)
      simp only [extractSite,leaf,↓reduceIte]
      exact ⟨y,(first.trans second).mono (by decide),ly,dy.trans dx,cy.trans cx⟩

end ProvableZdr.Llama2c.Qsort
