import ProvableZdr.Llama2c.Musl.Fn.QsortRepairSlots
import ProvableZdr.Llama2c.Musl.Fn.QsortRepairCall

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

theorem pushedInputs {c u earlier mask trust keys L src w m off pc} (stk : Stack c)
    (st : ArrayState c keys L m src) (bound : u.endIdx≤32000) (lo : 1360≤off) (hi : off≤1376)
    (rsp : word w 4=stackAt c off) (args : Pushed c off mask trust pc m) (sh : Shape u earlier mask)
    (head : word w 7=cell (header c).base u.root) (width : word w 6=16) (cmp : word w 2=0x40c08c)
    (ctx : word w 1=0x401560) (ptr : word w 8=stackAt c 1448) (rank : (word w 9).setWidth 32=BitVec.ofNat 32 u.rank)
    (lowPC : pc.toNat<Memory.userLimit) (df : w[22].get 1=0) :
    let rc := repairChild c u earlier mask trust (keys ∘ src) L w m
    Trinkle.trinkleSpec.pre rc w m ∧ rc.ret=pc := by
  let rc := repairChild c u earlier mask trust (keys ∘ src) L w m
  obtain ⟨room,data,imm⟩ := repairData (earlier:=earlier) (mask:=mask) (trust:=trust) stk st bound lo hi rsp
  have address : rc.rsp=stackAt c off := rsp
  have pcEq : rc.ret=pc := by change memLoad m (word w 4) 64=pc; rw [rsp]; exact args.ret
  have sp : rc.rsp.toNat=(bottom c).toNat+off := by rw [address,stk.offset (by omega)]
  have bot : rc.bottom.toNat=rc.rsp.toNat-1360 := room.bottomNat
  have low : 1360≤rc.rsp.toNat := room.low
  have read (a n : Nat) (loc : off≤a) (end_ : a+n/8≤2296) (width : 0<n/8) (x : BitVec n)
      (value : memLoad m (stackAt c a) n=x) : Trinkle.Input rc (stackAt c a) n x := by
    have pos := stk.offset (by omega : a<2296)
    exact room.input (st.frame.readable (stk.readAt (by omega) end_)) value
      (Or.inr (show rc.bottom.toNat+1360≤(stackAt c a).toNat by omega))
  have plus (k : Nat) : rc.rsp+BitVec.ofNat 64 k=stackAt c (off+k) := by
    rw [address]; unfold stackAt; rw [BitVec.ofNat_add,BitVec.add_assoc]
  have maskHi : word w 8+8=stackAt c 1456 := by
    rw [ptr]; change bottom c+1448+8=bottom c+1456; bv_omega
  have inArgs : Trinkle.Args rc := by
    refine ⟨head,width,cmp,ctx,rank,sh.forest,?_,?_,?_,?_⟩
    · change Trinkle.Input rc (word w 8) 64 _
      rw [ptr]; exact read 1448 64 (by omega) (by decide) (by decide) _ args.low
    · change Trinkle.Input rc (word w 8+8) 64 _
      rw [maskHi]; exact read 1456 64 (by omega) (by decide) (by decide) _ args.high
    · rw [show rc.rsp+8=stackAt c (off+8) from plus 8]
      exact read (off+8) 32 (by omega) (by omega) (by decide) _ args.trusty
    · rw [show rc.rsp+16=stackAt c (off+16) from plus 16]
      exact read (off+16) 64 (by omega) (by omega) (by decide) _ args.sizes
  exact ⟨⟨⟨rfl,rfl⟩,inArgs,room,data,imm,pcEq ▸ lowPC,df⟩,pcEq⟩

noncomputable abbrev afterRepair (final_ : Bool) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :=
  block (repairResume final_) (if final_ then Fn.__qsort_r.b20 else Fn.__qsort_r.b13) v m s

def repairBound (L : Nat) := 24+22*(3*(7*L+31)+40)+(2+(4+(Cycle.bound (Memcpy.bound 256) 16 22+1)))+
    14+Trinkle.tailBound L+13

/-- Execute either untrusted repair through its guarded return to qsort,
including the selected direct return or both data rotations. -/
theorem runRepair {c keys L src m u earlier mask v} (final_ : Bool) (s : List (Frame KernelData))
    (stk : Stack c) (st : ArrayState c keys L m src) (bound : u.endIdx≤32000)
    (sh : Shape u earlier mask) (live : Live (header c) u mask v) (df : v[22].get 1=0) :
    let z := repairMem c u mask m final_
    ∃ (w : Regs) (o : Output Value KernelData Reg.count),
      let rc := repairChild c u earlier mask false (keys ∘ src) L w z
      StepsLe image (repairBound L) (repairSite final_ v m s) (afterRepair final_ o.values o.store s) ∧
      RepairRegs c u v w ∧ rc.Returns o ∧ o.values[22]=v[22] ∧ Trinkle.Result rc o.store := by
  let z := repairMem c u mask m final_
  obtain ⟨w,jump,args⟩ := dispatchRepair final_ s stk st.frame st.locals live
  let rc := repairChild c u earlier mask false (keys ∘ src) L w z
  have state := repairState stk st u mask final_
  have words := (repairWords stk st.frame u mask final_).1
  have ⟨pre,pc⟩ := pushedInputs stk state bound (by decide) (by decide) args.sp words sh
    args.head args.width args.cmp args.ctx args.mask args.rank (by cases final_ <;> decide) (args.df ▸ df)
  obtain ⟨o,⟨ret,dir,result⟩,resume⟩ :=
    StepsLe.call (t:=repairSite final_ v m s) Trinkle.within lookup jump pre
  have accept : Frame.accepts (some ⟨64,repairPC final_⟩) o.tag=true := by rw [ret.1,pc]; cases final_ <;> rfl
  have entered : Thread.enter image "__qsort_r" (repairResume final_) o.values o.store s =
      some (afterRepair final_ o.values o.store s) := by
    cases final_ <;> rw [Thread.enter_of_func lookup] <;> rfl
  have cost : max 1 ((Fn.__qsort_r.counts (repairSite final_ v m s).label).length-(repairSite final_ v m s).index)≤12 := by
    cases final_
    · exact (by decide : max 1 ((Fn.__qsort_r.counts 12).length-0)≤12)
    · exact (by decide : max 1 ((Fn.__qsort_r.counts 19).length-0)≤12)
  refine ⟨w,o,(resume _ accept entered).mono ?_,args,ret,dir.trans args.df,result⟩
  change max 1 ((Fn.__qsort_r.counts (repairSite final_ v m s).label).length-(repairSite final_ v m s).index) + (24+22*(3*(7*L+31)+40)+(2+(4+(Cycle.bound (Memcpy.bound 256) 16 22+1)))+14+Trinkle.tailBound L+1) ≤ _
  unfold repairBound; omega

end ProvableZdr.Llama2c.Qsort
