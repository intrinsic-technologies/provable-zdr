import ProvableZdr.Mallocng.AllocSlot.GroupMapReply
import ProvableZdr.Mallocng.AllocSlot.MetaCall

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call KeptBytes)
open ProvableZdr.Llama2c.Musl.Mman

def mmapCallMem (v : Regs) (m : KernelData) : KernelData :=
  memStore (memStore m (word v 4+16) (word v 10)) (word v 4-8) (0x407130:BitVec 64)

structure MmapCallRegs (v u : Regs) : Prop where
  args : mmapArgs u=groupMmapArgs (word v 10)
  rsp : word u 4=word v 4-8
  kept : ∀ i (hi : i<Reg.count), i∈[3,5,12,13,14,15,22,39,53] → u[i]=v[i]

theorem b65_call_regs (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (wr : Writable image.code m (word v 4+16) 8) (push : Writable image.code m (word v 4-8) 8) :
    ∃ u,(blk 65 Fn.alloc_slot.b65 v m s).blockStep image=.ofOption
      (Thread.enterFn image "__mmap" u (mmapCallMem v m) (.call "alloc_slot" 66 (some ⟨64,0x407130⟩)::s)) ∧
      MmapCallRegs v u := by
  have pushed := push.memStore (word v 4+16) (word v 10)
  have pc : place_alloc_slot.pc Fn.alloc_slot.code 272=(0x407130:BitVec 64) := by decide +kernel
  simp only [word] at pushed wr
  rw [Thread.blockStep_enter func_alloc_slot,Fn.alloc_slot.b65_eval]
  simp only [wr,pushed,pc,↓reduceIte]
  refine ⟨_,rfl,rfl,rfl,?_⟩
  intro i hi mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>rfl

private abbrev mmapPost (P : Call → CFG.Output Value KernelData Reg.count →
    List (KernelState × Decision) → Prop) : CallsSpec := { mmapSpec with post := P }

private theorem groupMmapWithPost {P : Call → CFG.Output Value KernelData Reg.count →
    List (KernelState × Decision) → Prop} (sat : SatisfiesCalls image "__mmap" (mmapPost P))
    (base : ∀ c o rs, P c o rs → mmapSpec.post c o rs) {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {budget : Nat} {acc : List α} (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (task : CallsTaskEntry m tid) (wr : Writable image.code m (word v 4+16) 8)
    (push : Writable image.code m (word v 4-8) 8)
    (pre : ∀ u,MmapCallRegs v u → MmapPre ⟨u,mmapCallMem v m⟩ u (mmapCallMem v m))
    (resume : ∀ u,MmapCallRegs v u → ∀ o rs, (∀ r∈rs,HeapReply (mmapCallMem v m).current r) →
      P ⟨u,mmapCallMem v m⟩ o rs →
      CallsSegment L tid obs Q budget (acc++callsObserved obs rs) (blk 66 Fn.alloc_slot.b66 o.values o.store s)) :
    CallsSegment L tid obs Q (12+(1+callsBudget image "__mmap" (mmapPost P) 0+1+budget)) acc
      (blk 65 Fn.alloc_slot.b65 v m s) := by
  obtain ⟨u,call,regs⟩ := b65_call_regs v m s wr push
  have entered : Thread.enterFn image "__mmap" u (mmapCallMem v m) (.call "alloc_slot" 66 (some ⟨64,0x407130⟩)::s)=
      some (mBlock 0 Fn.__mmap.b0 u (mmapCallMem v m) (.call "alloc_slot" 66 (some ⟨64,0x407130⟩)::s)) := by
    rw [Thread.enterFn_of_func func___mmap];rfl
  obtain ⟨n,t,path,hn,step,fnEq,stk,_⟩ := steps_to_last (t:=blk 65 Fn.alloc_slot.b65 v m s) func_alloc_slot
    (by rw [call,entered]; simp)
  have short : n≤12 := Nat.le_trans (Nat.le_of_lt hn) (by change max 1 (((Fn.alloc_slot.ir place_alloc_slot).counts 65).length-0)≤12; decide)
  have local65 : ExpiryLocalImage image → ExpiryLocal image.code (Fn.alloc_slot.b65 place_alloc_slot) :=
    fun loc => loc "alloc_slot" _ 65 _ func_alloc_slot rfl
  refine (CallsInvariant.steps (b:=1+callsBudget image "__mmap" (mmapPost P) 0+1+budget) local65 path ?_).mono (by omega)
  obtain ⟨b,save⟩ := (KeptBytes.store m (word v 4+16) (word v 10)).eq
  obtain ⟨b',put⟩ := (KeptBytes.store (memStore m (word v 4+16) (word v 10)) (word v 4-8) (0x407130:BitVec 64)).eq
  have task' : CallsTaskEntry (mmapCallMem v m) tid := by
    apply task.of_tasks <;> rw [mmapCallMem,put] <;> simp only [save]
  apply SatisfiesCalls.call_cont sat (c:=⟨u,mmapCallMem v m⟩) (Nat.zero_le _)
    (pre u regs) task'.current task'.alone (fun hi => (stepsN_expiredKernel hi (local65 hi) path 0 {} ⟨.monotonic,0⟩ default).2.1)
    (by rw [step,call,fnEq,stk])
  · intro o rs post
    have original := base _ _ _ post
    have ret : (⟨u,mmapCallMem v m⟩ : Call).Returns o := by
      rcases original with ⟨_,_,_,_,_,_,_,_,_,_,r,_⟩|⟨_,_,r,_⟩ <;> exact r
    have tag := ret.1
    change o.tag=some ⟨64,memLoad (mmapCallMem v m) (word u 4) 64⟩ at tag
    rw [regs.rsp,mmapCallMem,memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ (push.memStore _ _)] at tag
    have site : HeapMmapSite u := ⟨Or.inr (regs.args ▸ rfl),Or.inl (regs.args ▸ rfl),regs.args ▸ rfl,regs.args ▸ rfl⟩
    rw [fnEq,stk]
    exact ⟨_,ret_call_next image "alloc_slot" 66 _ s o _ (Fn.alloc_slot.b66 place_alloc_slot)
      (by rw [tag]; simp [Frame.accepts]) func_alloc_slot rfl,resume u regs o rs (site.replies original) post⟩
  · intro _ _ _ impossible
    exact impossible.elim

/-- Invoke the proved musl mmap wrapper at the real call and resume block
66 at the exact return address for every reply admitted by the call game. -/
theorem group_mmap_call {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {budget : Nat} {acc : List α} (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (task : CallsTaskEntry m tid) (wr : Writable image.code m (word v 4+16) 8)
    (push : Writable image.code m (word v 4-8) 8)
    (pre : ∀ u,MmapCallRegs v u → MmapPre ⟨u,mmapCallMem v m⟩ u (mmapCallMem v m))
    (resume : ∀ u,MmapCallRegs v u → ∀ o rs, (∀ r∈rs,HeapReply (mmapCallMem v m).current r) →
      mmapSpec.post ⟨u,mmapCallMem v m⟩ o rs →
      CallsSegment L tid obs Q budget (acc++callsObserved obs rs) (blk 66 Fn.alloc_slot.b66 o.values o.store s)) :
    CallsSegment L tid obs Q (12+(1+callsBudget image "__mmap" mmapSpec 0+1+budget)) acc
      (blk 65 Fn.alloc_slot.b65 v m s) :=
  groupMmapWithPost (P := mmapSpec.post) mmap_satisfies (fun _ _ _ h => h) v m s task wr push pre resume

/-- The mmap wrapper returns the same DF value on the errno and success
branches. The call block also retains the allocator's incoming DF. -/
theorem group_mmap_df_call {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {budget : Nat} {acc : List α} (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (task : CallsTaskEntry m tid) (wr : Writable image.code m (word v 4+16) 8)
    (push : Writable image.code m (word v 4-8) 8)
    (pre : ∀ u,MmapCallRegs v u → MmapPre ⟨u,mmapCallMem v m⟩ u (mmapCallMem v m))
    (resume : ∀ u,MmapCallRegs v u → ∀ o rs, (∀ r∈rs,HeapReply (mmapCallMem v m).current r) →
      mmapSpec.post ⟨u,mmapCallMem v m⟩ o rs → o.values[22] = v[22] →
      CallsSegment L tid obs Q budget (acc++callsObserved obs rs) (blk 66 Fn.alloc_slot.b66 o.values o.store s)) :
    CallsSegment L tid obs Q (12+(1+callsBudget image "__mmap" mmapDFSpec 0+1+budget)) acc
      (blk 65 Fn.alloc_slot.b65 v m s) := by
  apply groupMmapWithPost (P := mmapDFSpec.post) mmap_df_satisfies (fun _ _ _ h => h.1) v m s task wr push pre
  intro u regs o rs replies post
  exact resume u regs o rs replies post.1 (post.2.trans (regs.kept 22 (by decide) (by decide)))

end ProvableZdr.Mallocng.AllocSlot
