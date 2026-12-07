import ProvableZdr.Llama2c.Musl.Fn.QsortArguments
import ProvableZdr.Llama2c.Img.Evals481

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

noncomputable abbrev repairSite (final_ : Bool) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :=
  block (if final_ then 19 else 12) (if final_ then Fn.__qsort_r.b19 else Fn.__qsort_r.b12) v m s

structure RepairRegs (c : Call) (u : Tree) (v w : Regs) : Prop where
  head : word w 7=cell (header c).base u.root
  width : word w 6=16
  cmp : word w 2=0x40c08c
  ctx : word w 1=0x401560
  mask : word w 8=stackAt c 1448
  rank : (word w 9).setWidth 32=BitVec.ofNat 32 u.rank
  sp : word w 4=stackAt c 1376
  saved : CalleeSavedKept v w
  df : w[22]=v[22]

private theorem inputs {c m W} (stk : Stack c) (frame : KeptBytes c.mem m W) (loc : Locals c m) (mask : Nat) :
    let args := StackStore.run c (repairArgs c mask) m
    memLoad args (stackAt c 1408) 64=0x40c08c ∧
    memLoad args (stackAt c 1416) 64=0x401560 ∧
    memLoad args (stackAt c 1424) 64=stackAt c 1448 := by
  have cmp := loc.fixed.comparator.2
  have ctx := loc.fixed.context.2
  have ptr := loc.maskPtr
  rw [show (header c).sp+8=stackAt c 1408 from headerAt c 8] at cmp
  rw [show (header c).sp+16=stackAt c 1416 from headerAt c 16] at ctx
  rw [show (header c).sp+24=stackAt c 1424 from headerAt c 24,
    show (header c).sp+48=stackAt c 1448 from headerAt c 48] at ptr
  have same (o : Nat) (lo : 1408≤o) (hi : o≤1424) :=
    StackStore.load stk frame o 64 (by omega) (by omega) (repairArgs c mask) (by
      simp [repairArgs,StackStore.valid,StackStore.compatible] <;> omega)
  exact ⟨(same 1408 (by decide) (by decide)).trans cmp,(same 1416 (by decide) (by decide)).trans ctx,
    (same 1424 (by decide) (by decide)).trans ptr⟩

set_option maxRecDepth 8192 in
/-- The two untrusted trinkle sites differ only in the pushed return PC and
continuation. Execute their seven stores and check the three argument reloads. -/
theorem dispatchRepair {c m u mask v W} (final_ : Bool) (s : List (Frame KernelData))
    (stk : Stack c) (frame : KeptBytes c.mem m W) (loc : Locals c m) (live : Live (header c) u mask v) :
    ∃ w, (repairSite final_ v m s).blockStep image =
      .ofOption (Thread.enterFn image "trinkle" w (repairMem c u mask m final_)
        (.call "__qsort_r" (repairResume final_) (some ⟨64,repairPC final_⟩)::s)) ∧ RepairRegs c u v w := by
  let t := header c
  have sp : v[4].get 64=t.sp := live.sp
  have rank : (v[10].get 64).setWidth 32=BitVec.ofNat 32 u.rank := live.rank
  have hd : v[7].get 64=cell t.base u.root := live.head
  have low : v[3].get 64=BitVec.ofNat 64 mask := live.lowMask
  have high : v[13].get 64=0 := live.highMask
  have lp : v[15].get 64=t.sp+64 := live.lp
  have a : t.sp+48=stackAt c 1448 := headerAt c 48
  have b : t.sp+56=stackAt c 1456 := headerAt c 56
  have d : t.sp-8=stackAt c 1392 := by change c.rsp-888-8=c.rsp-2288+1392; bv_omega
  have e : t.sp-16=stackAt c 1384 := by change c.rsp-888-16=c.rsp-2288+1384; bv_omega
  have f : t.sp+44=stackAt c 1444 := headerAt c 44
  have g : stackAt c 1384+48=stackAt c 1432 := by change c.rsp-2288+1384+48=c.rsp-2288+1432; bv_omega
  have h : stackAt c 1384-8=stackAt c 1376 := by change c.rsp-2288+1384-8=c.rsp-2288+1376; bv_omega
  have i : t.sp+8=stackAt c 1408 := headerAt c 8
  have j : t.sp+16=stackAt c 1416 := headerAt c 16
  have k : t.sp+24=stackAt c 1424 := headerAt c 24
  have wr (o n : Nat) (ok : o+n≤2288) := frame.writable (stk.writeAt ok)
  have rd (o : Nat) (ok : o+8≤2288) := frame.readable (stk.readAt (by omega : o<2296) (by omega : o+8≤2296))
  obtain ⟨cmp,ctx,ptr⟩ := inputs stk frame loc mask
  cases final_ <;> simp only [repairSite,repairResume,repairPC,Bool.false_eq_true,↓reduceIte]
  all_goals
    rw [Thread.blockStep_enter lookup]
    first | rw [Fn.__qsort_r.b12_eval] | rw [Fn.__qsort_r.b19_eval]
    dsimp only
    simp only [sp,rank,hd,low,high,lp,a,b,g,h,d,e,f,i,j,k,image_code,readable_memStore_iff,writable_memStore_iff]
    simp only [wr 1448 8 (by decide),wr 1456 8 (by decide),wr 1392 8 (by decide),wr 1384 8 (by decide),
      rd 1424 (by decide),rd 1416 (by decide),rd 1408 (by decide),wr 1444 4 (by decide),wr 1432 8 (by decide),
      wr 1376 8 (by decide),↓reduceIte,Thread.transfer_call_fn]
    refine ⟨_,rfl,⟨live.head,live.width,cmp,ctx,ptr,?_,rfl,CalleeSavedKept.refl _,rfl⟩⟩
    change ((BitVec.ofNat 32 u.rank).setWidth 64).setWidth 32=_
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]

end ProvableZdr.Llama2c.Qsort
