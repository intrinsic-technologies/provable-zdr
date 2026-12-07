import ProvableZdr.Mallocng.AllocSlot.RecursiveCallEntry

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call KeptBytes)

/-- Use an allocator contract for the strictly larger parent class at the real
recursive call, returning to block 102 with all the callee's observed replies. -/
theorem recursive_call {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {budget size : Nat} {acc : List α} {spec : CallsSpec} (callee : SatisfiesCalls image "alloc_slot" spec)
    (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (task : CallsTaskEntry m tid)
    (count : Writable image.code m (word v 4+24) 8) (cls : Writable image.code m (word v 4+16) 4)
    (push : Writable image.code m (word v 4-8) 8)
    (entry : ∀ u,RecursiveCallRegs v u → ∃ c, spec.size c≤size ∧ spec.pre c u (nestedCallMem v m) ∧
      (∀ o rs,spec.post c o rs → (⟨u,nestedCallMem v m⟩:Call).Returns o ∧
        CallsSegment L tid obs Q budget (acc++callsObserved obs rs) (blk 102 Fn.alloc_slot.b102 o.values o.store s)) ∧
      (∀ t rs,¬spec.exit c tid t rs)) :
    CallsSegment L tid obs Q (12+(1+callsBudget image "alloc_slot" spec size+1+budget)) acc (blk 101 Fn.alloc_slot.b101 v m s) := by
  obtain ⟨u,call,sp,keep⟩ := b101_call v m s count cls push
  have regs : RecursiveCallRegs v u := ⟨sp,keep⟩
  have entered : Thread.enterFn image "alloc_slot" u (nestedCallMem v m) (.call "alloc_slot" 102 (some ⟨64,(0x4073cd:BitVec 64)⟩)::s)=
      some (blk 0 Fn.alloc_slot.b0 u (nestedCallMem v m) (.call "alloc_slot" 102 (some ⟨64,(0x4073cd:BitVec 64)⟩)::s)) := by
    rw [Thread.enterFn_of_func func_alloc_slot];rfl
  obtain ⟨n,t,path,hn,step,fnEq,stk,_⟩ := steps_to_last (t:=blk 101 Fn.alloc_slot.b101 v m s) func_alloc_slot
    (by rw [call,entered];simp)
  have short : n≤12 := Nat.le_trans (Nat.le_of_lt hn) (by change max 1 (((Fn.alloc_slot.ir place_alloc_slot).counts 101).length-0)≤12;decide)
  have local101 : ExpiryLocalImage image → ExpiryLocal image.code (Fn.alloc_slot.b101 place_alloc_slot) := fun loc => loc "alloc_slot" _ 101 _ func_alloc_slot rfl
  refine (CallsInvariant.steps (b:=1+callsBudget image "alloc_slot" spec size+1+budget) local101 path ?_).mono (by omega)
  obtain ⟨store,eq⟩ := (recursiveCall_kept v m).eq
  have task' : CallsTaskEntry (nestedCallMem v m) tid := task.of_tasks (by rw [eq]) (by rw [eq])
  have ⟨c,bound,pre,resume,noExit⟩ := entry u regs
  apply SatisfiesCalls.call_cont callee (c:=c) bound pre task'.current task'.alone
    (fun hi => (stepsN_expiredKernel hi (local101 hi) path 0 {} ⟨.monotonic,0⟩ default).2.1) (by rw [step,call,fnEq,stk])
  · intro o rs post
    obtain ⟨ret,cont⟩ := resume o rs post
    have tag := ret.1
    change o.tag=some ⟨64,memLoad (nestedCallMem v m) (word u 4) 64⟩ at tag
    rw [regs.rsp,nestedCallMem,memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _
      ((push.memStore _ _).memStore _ _)] at tag
    rw [fnEq,stk]
    exact ⟨_,ret_call_next image "alloc_slot" 102 _ s o _ (Fn.alloc_slot.b102 place_alloc_slot)
      (by rw [tag];simp [Frame.accepts]) func_alloc_slot rfl,cont⟩
  · intro t rs _ wrong
    exact (noExit t rs wrong).elim

end ProvableZdr.Mallocng.AllocSlot
