import ProvableZdr.Llama2c.Musl.Fn.QsortBuildSift
import ProvableZdr.Llama2c.Musl.Fn.QsortRepairResume

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

def buildCost (L : Nat) := 53471+924*L

theorem repairCost (L : Nat) : repairBound L=53434+924*L := by
  unfold repairBound Trinkle.tailBound Cycle.bound Memcpy.bound
  omega

theorem buildAdvance {c keys L src m u earlier mask v} (s : List (Frame KernelData)) (stk : Stack c)
    (st : ArrayState c keys L m src) (room : u.endIdx<32000) (sh : Shape u earlier mask)
    (live : Live (header c) u mask v) (index : BuildIndex u mask v) (df : v[22].get 1=0) (pre : BuildOrder (keys ∘ src) u earlier) :
    ∃ q rest mask' w out src', StepsLe image (buildCost L) (buildSite u mask v m s) (buildSite q mask' w out s) ∧
      q.endIdx=u.endIdx+1 ∧ Shape q rest mask' ∧ ArrayState c keys L out src' ∧ Live (header c) q mask' w ∧
      BuildIndex q mask' w ∧ w[22]=v[22] ∧ savedControls w=savedControls v ∧ BuildOrder (keys ∘ src') q rest := by
  by_cases pair : HMod.hMod mask 4=3
  · obtain ⟨q,rest,mask',w,out,last,p,z,steps,end_,shape,state,lw,ix,_,_,dir,ctrl,order⟩ :=
      buildSift true s stk st sh room live df (by simp [pair]) index
    simp only [buildSite,room,pair,↓reduceIte] at steps ⊢
    exact ⟨q,rest,mask',w,out,_,steps.mono (by unfold buildCost; omega),end_,shape,state,lw,ix,dir,ctrl,order pre (by simp)⟩
  · by_cases enough : size (u.rank-1)<32000-u.endIdx
    · obtain ⟨q,rest,mask',w,out,last,p,z,steps,end_,shape,state,lw,ix,_,_,dir,ctrl,order⟩ :=
        buildSift false s stk st sh room live df (by simp [pair]) index
      simp only [buildSite,room,pair,enough,↓reduceIte] at steps ⊢
      exact ⟨q,rest,mask',w,out,_,steps.mono (by unfold buildCost; omega),end_,shape,state,lw,ix,dir,ctrl,order pre (fun _ stable => Nat.not_lt_of_ge stable enough)⟩
    · obtain ⟨x,out,p,q,call_,state,lx,ix,dx,cx,repair⟩ := buildRepair false s stk st (Nat.le_of_lt room) sh live df
      have i : (word x 12).setWidth 32=BitVec.ofNat 32 (u.rank-1) := ix ▸ index room pair
      obtain ⟨w,next,lw,shape,idx,end_,dw,cw⟩ := appendNext s lx sh pair room i state.vocab.read.1 state.locals.sizes
      have step := call_.trans next
      simp only [buildSite,room,pair,enough,↓reduceIte]
      exact ⟨_,_,_,w,out,_,step.mono (by rw [repairCost]; unfold buildCost; omega),
        end_,shape,state,lw,idx,dw.trans dx,cw.trans cx,
        newLeafChildren _ _,(repair.ordered sh.forest pre.children (by simp)
          (pre.prior.ordered (stableEarlier sh (.inr ⟨pair,by unfold Stable; omega⟩)))).prior⟩

/-- Every build iteration strictly increases the covered prefix. After the
last trinkle the disassembly enters the extraction guard at block 37. -/
theorem buildLoop {c keys L src m u earlier mask v} (s : List (Frame KernelData)) (stk : Stack c)
    (st : ArrayState c keys L m src) (bound : u.endIdx≤32000) (sh : Shape u earlier mask)
    (live : Live (header c) u mask v) (index : BuildIndex u mask v) (df : v[22].get 1=0) (pre : BuildOrder (keys ∘ src) u earlier) :
    ∃ q rest mask' w out src',
      StepsLe image ((32000-u.endIdx)*buildCost L+(repairBound L+5)) (buildSite u mask v m s)
        (block 37 Fn.__qsort_r.b37 w out s) ∧
      q.endIdx=32000 ∧ Shape q rest mask' ∧ ArrayState c keys L out src' ∧
      Live (header c) q mask' w ∧ w[22]=v[22] ∧ savedControls w=savedControls v ∧ RootOrder (keys ∘ src') (q::rest) := by
  by_cases room : u.endIdx<32000
  · obtain ⟨q,rest,mask',x,mid,f,step,end_,shape,state,lx,ix,dx,cx,changed⟩ :=
      buildAdvance s stk st room sh live index df pre
    obtain ⟨r,older,newMask,w,out,g,tail,full,finalShape,finalState,lw,dw,cw,order⟩ :=
      buildLoop s stk state (by omega) shape lx ix (dx ▸ df) changed
    have pred : 32000-u.endIdx=(32000-q.endIdx)+1 := by omega
    refine ⟨r,older,newMask,w,out,g,(step.trans tail).mono ?_,full,finalShape,finalState,lw,dw.trans dx,cw.trans cx,order⟩
    rw [pred,Nat.add_mul,Nat.one_mul]; omega
  · obtain ⟨w,out,p,q,last,state,lw,_,dir,ctrl,repair⟩ := buildRepair true s stk st bound sh live df
    simp only [buildSite,room,↓reduceIte]
    exact ⟨u,earlier,mask,w,out,_,last.mono (by omega),by omega,sh,state,lw,dir,ctrl,
      repair.ordered sh.forest pre.children (by simp) (pre.prior.ordered (stableEarlier sh (.inl (by omega))))⟩
termination_by 32000-u.endIdx

/-- Release entry to the start of extraction, including all 31,999 additions,
all build calls and the final untrusted trinkle. -/
theorem toExtraction (c : Call) (stk : Stack c) (a : Args c) {keys L}
    (vocab : Vocab c c.mem keys L) (df : c.args[22].get 1=0) :
    ∃ start u earlier mask w out src,
      Thread.enterFn image "__qsort_r" c.args c.mem []=some start ∧
      StepsLe image (203+31999*buildCost L+(repairBound L+5)) start (block 37 Fn.__qsort_r.b37 w out []) ∧
      u.endIdx=32000 ∧ Shape u earlier mask ∧ ArrayState c keys L out src ∧
      Live (header c) u mask w ∧ w[22]=c.args[22] ∧ savedControls w=savedControls c.args ∧ RootOrder (keys ∘ src) (u::earlier) := by
  obtain ⟨start,x,entry,init,lx,sizes,dx,cx⟩ := enter c stk a
  have state := initialState stk vocab
  have bound : (⟨0,1⟩ : Tree).endIdx≤32000 := by decide
  obtain ⟨y,ready,ly,index,dy,cy⟩ := prepare [] lx seed state.vocab.read.1 bound sizes
  obtain ⟨u,earlier,mask,w,out,f,steps,end_,shape,final_,lw,dw,cw,order⟩ :=
    buildLoop [] stk state bound seed ly index ((dy.trans dx) ▸ df) ⟨leafChildren (by decide),.nil⟩
  refine ⟨start,u,earlier,mask,w,out,f,entry,((init.trans ready).trans steps).mono ?_,end_,shape,final_,lw,
    dw.trans (dy.trans dx),cw.trans (cy.trans cx),order⟩
  change 191+12+(31999*buildCost L+(repairBound L+5))≤_; omega

end ProvableZdr.Llama2c.Qsort
