import ProvableZdr.Llama2c.Musl.Fn.QsortNext
import ProvableZdr.Llama2c.Musl.Fn.QsortPrior

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

/-- One entire sift iteration from its selected CALL to the next selected
CALL. The new forest covers exactly one more entry record. -/
theorem buildSift {c keys L m src u earlier mask v} (pair : Bool) (s : List (Frame KernelData))
    (stk : Stack c) (st : ArrayState c keys L m src) (sh : Shape u earlier mask)
    (room : u.endIdx<32000) (live : Live (header c) u mask v) (df : v[22].get 1=0)
    (paired : pair=true ↔ HMod.hMod mask 4=3) (index : BuildIndex u mask v) :
    ∃ q rest mask' w out last p z,
      StepsLe image (26430+462*L) (siftSite pair v m s) (buildSite q mask' w out s) ∧
      q.endIdx=u.endIdx+1 ∧ Shape q rest mask' ∧
      ArrayState c keys L out (src ∘ sourceIndex p) ∧ Live (header c) q mask' w ∧
      BuildIndex q mask' w ∧ Path u last p ∧
      Sift.Descent (siftChild (header c) u (keys ∘ src) z (siftMem (header c) u m pair)).table u last ∧
      w[22]=v[22] ∧ savedControls w=savedControls v ∧
      (BuildOrder (keys ∘ src) u earlier → (pair=false → ¬Stable u) → BuildOrder (keys ∘ (src ∘ sourceIndex p)) q rest) := by
  obtain ⟨x,last,p,out,z,call_,state,tree,walk,regs,spills,r12,dx,cx⟩ :=
    siftState pair s stk st sh (Nat.le_of_lt room) live df
  cases pair with
  | true =>
    have adj := paired.mp rfl
    obtain ⟨prev,rest,_,prior,shape,left,right,end_,merged_,ly,dy,cy⟩ := reloadPair s regs spills sh adj room
    obtain ⟨w,next,lw,idx,dw,cw⟩ := prepare s ly shape state.vocab.read.1 (by omega) state.locals.sizes
    refine ⟨_,rest,_,w,out,last,p,z,((call_.trans merged_).trans next).mono (by omega),
      end_,shape,state,lw,idx,tree,walk,dw.trans (dy.trans dx),cw.trans (cy.trans cx),?_⟩
    intro pre _
    have heap := (siftHeap tree walk pre.children).1
    subst earlier; exact buildJoined sh tree pre heap left right
  | false =>
    have sep : HMod.hMod mask 4≠3 := fun h => Bool.noConfusion (paired.mpr h)
    obtain ⟨y,reload,ly,iy,dy,cy⟩ := reloadSingle s regs spills
    have nextIndex : (word y 12).setWidth 32 = BitVec.ofNat 32 (u.rank-1) := by rw [iy,r12]; exact index room sep
    have resumed := StepsLe.blockAt lookup reload (by decide : max 1 (Fn.__qsort_r.counts 5).length ≤ 3)
    obtain ⟨w,next,lw,shape,idx,end_,dw,cw⟩ :=
      appendNext s ly sh sep room nextIndex state.vocab.read.1 state.locals.sizes
    refine ⟨_,_,_,w,out,last,p,z,((call_.trans resumed).trans next).mono (by omega),
      end_,shape,state,lw,idx,tree,walk,dw.trans (dy.trans dx),cw.trans (cy.trans cx),?_⟩
    intro pre early
    exact buildLeaf sh tree pre (siftHeap tree walk pre.children).1 (early rfl)

end ProvableZdr.Llama2c.Qsort
