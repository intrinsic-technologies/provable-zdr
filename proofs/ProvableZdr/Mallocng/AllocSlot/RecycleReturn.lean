import ProvableZdr.Mallocng.AllocSlot.RecycleFrame
import ProvableZdr.Mallocng.AllocSlot.MetaCall

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective NumDisjoint Regs word StepsLe ExecWithin Call savedControls)

/-- Common recycle and return after a failed mmap or a failed recursive allocation. -/
theorem recycle_failure_return (nested : Bool) {E H m a} (c : Call) (v : Regs) (inv : HeapInv E m H) (inj : AllInjective m)
    (code : E.code=image.code) (issued : H.Issued a) (fresh : a∉H.metaAddrs++H.freeAddrs)
    (ptr : word v 5=a)
    (rd : Readable m (word v 4) 16)
    (align : (word v 4).toNat % 16=0) (spill : memLoad m (word v 4) 128=pairOf a)
    (stackRegions : ∀ r∈H.regions,NumDisjoint (word v 4,16) r.range) (stk : SlotStack c H)
    (saved : SavedWords c m) (sp : word v 4=c.rsp-88) (ret : c.Returnable) (ctl : savedControls v=savedControls c.args) :
    ∃ o, ExecWithin image 56 (if nested then blk 106 Fn.alloc_slot.b106 v m [] else blk 96 Fn.alloc_slot.b96 v m []) o ∧ c.Returns o ∧
      word o.values 0=0xffffffff ∧ o.values[22]=v[22] ∧ o.store=recycleQueue (clearUnused m a) H a ∧
      HeapInv E o.store (freeQueue H a) ∧ (freeQueue H a).allocs=H.allocs ∧
      (freeQueue H a).dataPages=H.dataPages ∧ BytesKept m o.store H.allocs := by
  let z := clearUnused m a
  let out := recycleQueue z H a
  have kept := clearUnused_kept m a
  have zinv := clearUnused_inv inv inj issued fresh
  have zi := inj.of_space kept.space
  have info := recycleQueue_inv zinv zi issued fresh
  have slot : AreaSlot H a := by obtain ⟨A,ha,k,hk,e,_⟩ := issued; exact ⟨A,ha,k,hk,e⟩
  obtain ⟨r,hr,_,win,_⟩ := inv.1.layout.slot_region slot
  have low := inv.1.layout.unused_low issued fresh
  have stored : memLoad z (word v 4) 128=pairOf a := by
    refine (kept.load_disj inj rd.1 ?_).trans spill
    intro w hw
    have inside : Within w (a,metaBytes) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl
      · exact struct_sub low (o:=32) (n:=8) (by decide)
      · exact ⟨Nat.le_refl _,by dsimp [metaBytes];omega⟩
      · exact struct_sub low (o:=16) (n:=16) (by decide)
    exact ⟨Nat.le_trans inside.2 low,NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩
      (inside.trans win) (stackRegions r hr)⟩
  obtain ⟨u,clear,head,keep⟩ := recycleClearFrom nested v [] inv inj issued fresh code ptr
  have same (i : Nat) (hi : i<Reg.count := by decide) (n0 : i≠0 := by decide) (n19 : i≠19 := by decide)
      (n23 : i≠23 := by decide) : u[i]=v[i] := keep i hi n0 n19 n23
  have spU : word u 4=word v 4 := congrArg (Value.get 64) (same 4)
  have ptrU : word u 5=a := (congrArg (Value.get 64) (same 5)).trans ptr
  have tailPath : ∃ x, StepsLe image 16
      (if H.freeHead=0 then (if nested then blk 109 Fn.alloc_slot.b109 u z [] else blk 97 Fn.alloc_slot.b97 u z []) else blk 107 Fn.alloc_slot.b107 u z [])
      (blk 108 Fn.alloc_slot.b108 x out []) ∧ word x 4=word v 4 ∧ x[22]=v[22] ∧ savedControls x=savedControls v := by
    cases e : H.frees with
    | nil =>
      have no : H.freeHead=0 := by simp [HeapState.freeHead,HeapState.freeAddrs,e]
      obtain ⟨x,run,k⟩ := emptyFreeFrom nested u [] zinv code issued fresh e ptrU (spU ▸ kept.readable rd) (spU ▸ align) (spU ▸ stored)
      rw [ite_eq_left no]
      have step : StepsLe image 16 (if nested then blk 109 Fn.alloc_slot.b109 u z [] else blk 97 Fn.alloc_slot.b97 u z [])
          (blk 108 Fn.alloc_slot.b108 x out []) := by
        cases nested <;> exact StepsLe.blockAt func_alloc_slot run (by decide)
      have eq (i : Nat) (hi : i<Reg.count := by decide) (n26 : i≠26 := by decide) (n27 : i≠27 := by decide) :
          x[i]=u[i] := k i hi (by cases nested <;> assumption)
      exact ⟨x,step,(congrArg (Value.get 64) (eq 4)).trans spU,(eq 22).trans (same 22),
        by unfold savedControls;rw [eq 53,eq 39,same 53,same 39] <;> decide⟩
    | cons f fs =>
      have h : H.freeHead=f.addr := by simp [HeapState.freeHead,HeapState.freeAddrs,e]
      have nz := inv.1.layout.meta_ne_zero (List.mem_append_right _ (freeEnds_mem e).1)
      obtain ⟨x,run,k⟩ := b107_nonempty_free u [] zinv zi code issued fresh e ptrU (head.trans h)
      rw [ite_eq_right (h ▸ nz)]
      exact ⟨x,StepsLe.blockAt func_alloc_slot run (by decide),(congrArg (Value.get 64) (k 4 (by decide) (by decide))).trans spU,
        (k 22 (by decide) (by decide)).trans (same 22),by unfold savedControls;rw [k 53,k 39,same 53,same 39] <;> decide⟩
  obtain ⟨x,tail,rsp,df,control⟩ := tailPath
  obtain ⟨y,s108,result,keep⟩ := b108_failure x out []
  have returns := slot_return c y out (recycle_saved inv.1 issued stk saved inj)
    ((congrArg (Value.get 64) (keep 4 (by decide) (by decide))).trans (rsp.trans sp)) ret
    ((show savedControls y=savedControls x by unfold savedControls; rw [keep 53,keep 39] <;> decide).trans (control.trans ctl))
  obtain ⟨o,epilogue,ret',mem,value,flag⟩ := returns
  have first : StepsLe image 16 (if nested then blk 106 Fn.alloc_slot.b106 v m [] else blk 96 Fn.alloc_slot.b96 v m [])
      (if H.freeHead=0 then (if nested then blk 109 Fn.alloc_slot.b109 u z [] else blk 97 Fn.alloc_slot.b97 u z [])
        else blk 107 Fn.alloc_slot.b107 u z []) := by
    cases nested <;> exact StepsLe.blockAt func_alloc_slot clear (by decide)
  have firstSteps := first.trans tail
  have exec := firstSteps.exec ((StepsLe.blockAt (n:=8) func_alloc_slot s108 (by decide)).exec epilogue)
  refine ⟨o,exec.mono (by decide),ret',value.trans result,flag.trans ((keep 22 (by decide) (by decide)).trans df),
    mem,mem ▸ info,?_,?_,mem ▸ recycle_users inv issued inj⟩
  all_goals rw [freeQueue_eq]; rfl

/-- On MAP_FAILED, block 66 recycles the issued meta in the existing free
ring and returns -1 in EAX. The failure has no page charge and preserves
every old allocation, the saved caller frame and DF. -/
theorem mmap_failure_return {E H m a} (c : Call) (v : Regs) (inv : HeapInv E m H) (inj : AllInjective m)
    (code : E.code=image.code) (issued : H.Issued a) (fresh : a∉H.metaAddrs++H.freeAddrs)
    (failed : word v 0=BitVec.allOnes 64) (ptr : word v 5=a)
    (lengthWord : Readable m (word v 4+16) 8) (rd : Readable m (word v 4) 16)
    (align : (word v 4).toNat % 16=0) (spill : memLoad m (word v 4) 128=pairOf a)
    (stackRegions : ∀ r∈H.regions,NumDisjoint (word v 4,16) r.range) (stk : SlotStack c H)
    (saved : SavedWords c m) (sp : word v 4=c.rsp-88) (ret : c.Returnable) (ctl : savedControls v=savedControls c.args) :
    ∃ o, ExecWithin image 64 (blk 66 Fn.alloc_slot.b66 v m []) o ∧ c.Returns o ∧
      word o.values 0=0xffffffff ∧ o.values[22]=v[22] ∧ o.store=recycleQueue (clearUnused m a) H a ∧
      HeapInv E o.store (freeQueue H a) ∧ (freeQueue H a).allocs=H.allocs ∧
      (freeQueue H a).dataPages=H.dataPages ∧ BytesKept m o.store H.allocs := by
  obtain ⟨w,step,_,_,k⟩ := b66_mmap_result v m [] lengthWord
  rw [ite_eq_left failed] at step
  have same (i : Nat) (hi : i<Reg.count := by decide) (n6 : i≠6 := by decide)
      (n10 : i≠10 := by decide) (n19 : i≠19 := by decide) : w[i]=v[i] := k i hi n6 n10 n19
  have rsp : word w 4=word v 4 := congrArg (Value.get 64) (same 4)
  have control : savedControls w=savedControls v := by unfold savedControls;rw [same 53,same 39]
  obtain ⟨o,run,r,result,df,mem,inv',allocs,pages,kept⟩ := recycle_failure_return false c w inv inj code issued fresh
    ((congrArg (Value.get 64) (same 5)).trans ptr) (rsp ▸ rd) (rsp ▸ align) (rsp ▸ spill)
    (rsp ▸ stackRegions) stk saved (rsp.trans sp) ret (control.trans ctl)
  exact ⟨o,(StepsLe.blockAt (n:=8) func_alloc_slot step (by decide)).exec run,r,result,df.trans (same 22),
    mem,inv',allocs,pages,kept⟩

end ProvableZdr.Mallocng.AllocSlot
