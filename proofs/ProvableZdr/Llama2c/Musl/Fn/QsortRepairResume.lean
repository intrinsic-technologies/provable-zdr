import ProvableZdr.Llama2c.Musl.Fn.QsortRepairEffects

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

noncomputable abbrev repairNext (final_ : Bool) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :=
  block (if final_ then 37 else 14) (if final_ then Fn.__qsort_r.b37 else Fn.__qsort_r.b14) v m s

theorem reloadRepair {c u mask v x m W} (final_ : Bool) (s : List (Frame KernelData)) (stk : Stack c)
    (frame : KeptBytes c.mem m W) (spills : Spills (header c) u m) (saved : CalleeSavedKept v x)
    (sp : word x 4=stackAt c 1384) (live : Live (header c) u mask v) :
    ∃ w, (afterRepair final_ x m s).blockStep image=.next (repairNext final_ w m s) ∧
      Live (header c) u mask w ∧ word w 12=word v 12 ∧ w[22]=x[22] ∧ savedControls w=savedControls v := by
  let t := header c
  have rsp : x[4].get 64=stackAt c 1384 := sp
  have a : stackAt c 1384+8=stackAt c 1392 := by change bottom c+1384+8=bottom c+1392; bv_omega
  have b : stackAt c 1384+16=t.sp := by change c.rsp-2288+1384+16=c.rsp-888; bv_omega
  have d : stackAt c 1384+48=t.sp+32 := by change c.rsp-2288+1384+48=c.rsp-888+32; bv_omega
  have e : stackAt c 1384+60=t.sp+44 := by change c.rsp-2288+1384+60=c.rsp-888+44; bv_omega
  have read (k : Nat) (ok : k+8≤2288) := frame.readable (stk.readAt (by omega : k<2296) (by omega : k+8≤2296))
  have rankRead : Readable m (t.sp+44) 4 := spills.rankRead
  have headRead : Readable m (t.sp+32) 8 := spills.headRead
  have rank : memLoad m (t.sp+44) 32=BitVec.ofNat 32 u.rank := spills.rank
  have head : memLoad m (t.sp+32) 64=cell t.base u.root := spills.head
  obtain ⟨rbx,rbp,r12,r13,r14,r15,ctrl⟩ := saved
  cases final_ <;> simp only [afterRepair,repairResume,repairNext,Bool.false_eq_true,↓reduceIte]
  all_goals
    rw [Thread.blockStep_enter lookup]
    first | rw [Fn.__qsort_r.b13_eval] | rw [Fn.__qsort_r.b20_eval]
    simp only [rsp,a,b,d,e,read 1384 (by decide),read 1392 (by decide),rankRead,headRead,
      head,rank,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__qsort_r.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨_,rfl,⟨rfl,rfl,rbp.trans live.high,rbx.trans live.lowMask,r13.trans live.highMask,?_,
      r14.trans live.width,r15.trans live.lp⟩,r12,rfl,ctrl⟩
    change ((BitVec.ofNat 32 u.rank).setWidth 64).setWidth 32=_
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]

/-- Execute the untrusted trinkle, pop both arguments and reload the caller's
rank and head. The two rotation paths account for every byte of the output. -/
theorem buildRepair {c keys L src m u earlier mask v} (final_ : Bool) (s : List (Frame KernelData))
    (stk : Stack c) (st : ArrayState c keys L m src) (bound : u.endIdx≤32000)
    (sh : Shape u earlier mask) (live : Live (header c) u mask v) (df : v[22].get 1=0) :
    ∃ w out p q, StepsLe image (repairBound L+5) (repairSite final_ v m s) (repairNext final_ w out s) ∧
      ArrayState c keys L out ((src ∘ sourceIndex p) ∘ sourceIndex q) ∧ Live (header c) u mask w ∧
      word w 12=word v 12 ∧ w[22]=v[22] ∧ savedControls w=savedControls v ∧ RepairOrder (keys ∘ src) u earlier false p q := by
  obtain ⟨z,o,run,args,ret,dir,result⟩ := runRepair final_ s stk st bound sh live df
  have before := repairState stk st u mask final_
  obtain ⟨p,q,after,frame,ordered⟩ := repairEffectsOrdered stk before bound (by decide) (by decide) args.sp result
  have spills := childSpills stk before.vocab (AllInjective.of_space before.frame.space stk.injective)
    (repairWords stk st.frame u mask final_).2 frame
  have sp : word o.values 4=stackAt c 1384 := by
    have retSP : word o.values 4=word z 4+8 := ret.2.1
    rw [retSP,args.sp]; change bottom c+1376+8=bottom c+1384; bv_omega
  obtain ⟨w,step,lw,r12,dw,cw⟩ := reloadRepair final_ s stk after.frame spills (args.saved.trans ret.2.2) sp live
  have cost : max 1 ((Fn.__qsort_r.counts (afterRepair final_ o.values o.store s).label).length)≤5 := by
    cases final_
    · exact (by decide : max 1 (Fn.__qsort_r.counts 13).length≤5)
    · exact (by decide : max 1 (Fn.__qsort_r.counts 20).length≤5)
  exact ⟨w,o.store,p,q,run.trans (StepsLe.blockAt lookup step cost),after,lw,r12,dw.trans dir,cw,ordered⟩

end ProvableZdr.Llama2c.Qsort
