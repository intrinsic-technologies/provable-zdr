import ProvableZdr.Llama2c.Musl.Fn.QsortTrustedArgs
import ProvableZdr.Llama2c.Musl.Fn.QsortRepairEffects
import ProvableZdr.Llama2c.Musl.Fn.QsortSplit
import ProvableZdr.Llama2c.Img.Evals483
import ProvableZdr.Llama2c.Musl.Fn.QsortSuffix

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

noncomputable abbrev trustedSite (right : Bool) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :=
  block (if right then 26 else 24) (if right then Fn.__qsort_r.b26 else Fn.__qsort_r.b24) v m s

noncomputable abbrev afterTrusted (right : Bool) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :=
  block (trustedResume right) (if right then Fn.__qsort_r.b27 else Fn.__qsort_r.b25) v m s

structure TrustedRegs (c : Call) (u rightChild : Tree) (mask off : Nat) (w : Regs) : Prop where
  kept : SplitRegs (header c) rightChild mask w
  head : word w 7=cell (header c).base u.root
  width : word w 6=16
  cmp : word w 2=0x40c08c
  ctx : word w 1=0x401560
  ptr : word w 8=stackAt c 1448
  rank : (word w 9).setWidth 32=BitVec.ofNat 32 u.rank
  sp : word w 4=stackAt c off

private theorem costReturn (L : Nat) :
    24+22*(3*(7*L+31)+40)+(2+(4+(Cycle.bound (Memcpy.bound 256) 16 22+1)))+14+Trinkle.tailBound L+1=53422+924*L := by
  unfold Trinkle.tailBound Cycle.bound Memcpy.bound; omega

/-- Both trusted trinkles execute the original comparator, rotation, and
optional tail sift. The first pair of stack arguments remains in place when
the second pair is pushed. -/
theorem runTrusted {c keys L src m mid u earlier rightChild mask v w} (right : Bool) (s : List (Frame KernelData))
    (stk : Stack c) (st : ArrayState c keys L m src) (bound : u.endIdx≤32000) (sh : Shape u earlier mask)
    (args : TrustedRegs c u rightChild mask (trustedOff right) w) (df : w[22].get 1=0)
    (jump : (trustedSite right v mid s).blockStep image=.ofOption (Thread.enterFn image "trinkle" w
      (trustedMem c mask right m) (.call "__qsort_r" (trustedResume right) (some ⟨64,trustedPC right⟩)::s))) :
    ∃ x out p q, StepsLe image (53444+924*L) (trustedSite right v mid s) (afterTrusted right x out s) ∧
      ArrayState c keys L out ((src ∘ sourceIndex p) ∘ sourceIndex q) ∧ SplitRegs (header c) rightChild mask x ∧
      word x 4=stackAt c (trustedOff right+8) ∧ x[22]=w[22] ∧ savedControls x=savedControls w ∧
      RepairOrder (keys ∘ src) u earlier true p q := by
  let rc := repairChild c u earlier mask true (keys ∘ src) L w (trustedMem c mask right m)
  have state := trustedState stk st mask right
  have low : 1360≤trustedOff right := by cases right <;> decide
  have hi : trustedOff right≤1376 := by cases right <;> decide
  have ⟨pre,pc⟩ := pushedInputs stk state bound low hi args.sp (trustedWords stk st.frame mask right) sh
    args.head args.width args.cmp args.ctx args.ptr args.rank (by cases right <;> decide) df
  obtain ⟨o,⟨ret,dir,result⟩,resume⟩ := StepsLe.call (t:=trustedSite right v mid s) Trinkle.within lookup jump pre
  obtain ⟨p,q,after,_,repair⟩ := repairEffectsOrdered stk state bound low hi args.sp result
  have accept : Frame.accepts (some ⟨64,trustedPC right⟩) o.tag=true := by rw [ret.1,pc]; cases right <;> rfl
  have entry : Thread.enter image "__qsort_r" (trustedResume right) o.values o.store s =
      some (afterTrusted right o.values o.store s) := by
    cases right <;> rw [Thread.enter_of_func lookup] <;> rfl
  have cost : max 1 ((Fn.__qsort_r.counts (trustedSite right v mid s).label).length-(trustedSite right v mid s).index)≤22 := by
    cases right
    · exact (by decide : max 1 ((Fn.__qsort_r.counts 24).length-0)≤22)
    · exact (by decide : max 1 ((Fn.__qsort_r.counts 26).length-0)≤22)
  have sp : word o.values 4=stackAt c (trustedOff right+8) := by
    change word o.values 4=_; have rsp : word o.values 4=word w 4+8 := ret.2.1
    rw [rsp,args.sp]; unfold stackAt; rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl
  refine ⟨o.values,o.store,p,q,(resume _ accept entry).mono ?_,after,args.kept.kept ret.2.2,sp,dir,ret.2.2.2.2.2.2.2.2,repair⟩
  change max 1 ((Fn.__qsort_r.counts (trustedSite right v mid s).label).length-(trustedSite right v mid s).index)+
    (24+22*(3*(7*L+31)+40)+(2+(4+(Cycle.bound (Memcpy.bound 256) 16 22+1)))+14+Trinkle.tailBound L+1)≤_
  rw [costReturn]; exact Nat.le_trans (Nat.add_le_add_right cost _) (by omega)

end ProvableZdr.Llama2c.Qsort
