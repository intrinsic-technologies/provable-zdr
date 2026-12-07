import ProvableZdr.Mallocng.Public.GroupWord

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word savedControls)
open ProvableZdr.Llama2c.Musl.Mman
open AllocSlot hiding blk

theorem group_call : Edge Group65 Group66 (12+(1+callsBudget image "__mmap" mmapDFSpec 0+1)) := by
  intro c s rs t hp h K L tid task α obs base Q b next
  cases h with
  | mk before issued large path regs req state counts pages =>
    rename_i sc d v m H w z planned
    have site := Group65.mk before issued large path regs req state counts pages
    have pre := group_map_input hp site
    have sp := congrArg (Value.get 64) (List.cons.inj regs).1
    change word w 4=word v 4 at sp
    have rwSite : RecursiveSite H m (word w 4) := sp ▸ issued.site
    have push := state.kept.writable (rwSite.access (show (word w 4-8,8) ∈ recursiveWrites w by simp [recursiveWrites])).2
    have bounds := rwSite.window.words.2.1
    have low := rwSite.depth
    have sub : (word w 4-96).toNat=(word w 4).toNat-96 := ProvableZdr.Llama2c.rsp_sub_toNat low
    have wr : Writable image.code z (word w 4+16) 8 :=
      state.kept.writable (rwSite.wr.sub (by omega) (by omega))
    obtain ⟨back,eq⟩ := state.kept.eq
    have alone : CallsTaskEntry z tid := by
      apply CallsTaskEntry.of_tasks (m:=m) ⟨issued.memory.frame.kernel.current.trans task.current,
        issued.memory.frame.kernel.taskAlone task.alone⟩ <;> rw [eq]
    have put := (ProvableZdr.Llama2c.KeptBytes.store z (word w 4+16) (word w 10)).trans
      (ProvableZdr.Llama2c.KeptBytes.store _ (word w 4-8) (0x407130 : BitVec 64))
    obtain ⟨_,stores⟩ := put.eq
    have current : (mmapCallMem w z).current=c.call.mem.current := by
      rw [mmapCallMem,stores,task.current]
      exact alone.current
    have old : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r := by
      cases before with
      | mk hist spill h => cases hist with | mk _ _ _ _ _ trace => exact trace
    refine (group_mmap_df_call (budget:=b) w z (slotFrames s) alone wr push pre ?_).mono (by omega)
    intro u entry o zs _ post df
    have reps := (HeapMmapSite.rwPrivate entry.args).siteReplies (E := c.E)
      (c := ⟨u,mmapCallMem w z⟩) (mmapFloor_of_private (by rw [entry.args])) post
    have trace : ∀ r ∈ rs++zs, SiteReply c.E c.call.mem.current r := by
      change ∀ r ∈ zs, SiteReply c.E (mmapCallMem w z).current r at reps
      rw [current] at reps
      exact fun r hr => (List.mem_append.mp hr).elim (old r) (reps r)
    simpa [callsObserved,List.flatMap_append,List.append_assoc] using
      next _ _ (Group66.returned site entry post (map_reply post) df trace)

/-- The two block-66 continuations supplied by `group_frame`. -/
structure GroupFrame : Prop where
  /-- Prepare the metadata recycle theorem at block 66. -/
  failed : ∀ {c s rs v m}, HeapPre c c.call.args c.call.mem →
    Group66 c s rs (AllocSlot.blk 66 Fn.alloc_slot.b66 v m (slotFrames s)) → word v 0=BitVec.allOnes 64 →
    SlotTail c s rs (AllocSlot.blk 66 Fn.alloc_slot.b66 v m (slotFrames s))
  /-- Supply the mapped-group publication premises at block 67. -/
  mapped : ∀ {c s rs zs v m u o w sc count pages}, HeapPre c c.call.args c.call.mem →
    Group65 c s rs (AllocSlot.blk 65 Fn.alloc_slot.b65 v m (slotFrames s)) → MmapCallRegs v u →
    mmapSpec.post ⟨u,mmapCallMem v m⟩ o zs → MapReply ⟨u,mmapCallMem v m⟩ o zs → o.values[22]=v[22] → (∀ r ∈ rs++zs, SiteReply c.E c.call.mem.current r) →
    word o.values 0≠BitVec.allOnes 64 → word v 12=BitVec.ofNat 64 sc → sc<48 →
    word v 3=BitVec.ofNat 64 count → count≤32 → word v 10=BitVec.ofNat 64 (4096*pages) → pages≤256 →
    MappedRegs w (word v 5) (word o.values 0) sc count (16*sizeClass sc) pages →
    word w 4=word v 4 → w[22]=o.values[22] → savedControls w=savedControls v →
    SlotTail c s (rs++zs) (AllocSlot.blk 67 Fn.alloc_slot.b67 w o.store (slotFrames s))

structure GroupFrameFor (result : Cut) : Prop where
  /-- Prepare the metadata recycle theorem at block 66. -/
  failed : ∀ {c s rs v m}, HeapPre c c.call.args c.call.mem →
    Group66 c s rs (AllocSlot.blk 66 Fn.alloc_slot.b66 v m (slotFrames s)) → word v 0=BitVec.allOnes 64 →
    result c s rs (AllocSlot.blk 66 Fn.alloc_slot.b66 v m (slotFrames s))
  /-- Supply the mapped-group publication premises at block 67. -/
  mapped : ∀ {c s rs zs v m u o w sc count pages}, HeapPre c c.call.args c.call.mem →
    Group65 c s rs (AllocSlot.blk 65 Fn.alloc_slot.b65 v m (slotFrames s)) → MmapCallRegs v u →
    mmapSpec.post ⟨u,mmapCallMem v m⟩ o zs → MapReply ⟨u,mmapCallMem v m⟩ o zs → o.values[22]=v[22] → (∀ r ∈ rs++zs, SiteReply c.E c.call.mem.current r) →
    word o.values 0≠BitVec.allOnes 64 → word v 12=BitVec.ofNat 64 sc → sc<48 →
    word v 3=BitVec.ofNat 64 count → count≤32 → word v 10=BitVec.ofNat 64 (4096*pages) → pages≤256 →
    MappedRegs w (word v 5) (word o.values 0) sc count (16*sizeClass sc) pages →
    word w 4=word v 4 → w[22]=o.values[22] → savedControls w=savedControls v →
    result c s (rs++zs) (AllocSlot.blk 67 Fn.alloc_slot.b67 w o.store (slotFrames s))

theorem group_resume_to {result : Cut} (f : GroupFrameFor result) : Edge Group66 result 8 := by
  apply PureEdge.edge (P:=Group66) (Q:=result)
  · intro c s all t hp h
    cases h with
    | @returned rs zs v m u o before entry post effect df reps =>
      by_cases fail : word o.values 0=BitVec.allOnes 64
      · exact ⟨_,(ProvableZdr.Llama2c.StepsLe.refl image _).mono (by decide),
          f.failed hp (.returned before entry post effect df reps) fail⟩
      obtain ⟨read,len⟩ := group_length hp before entry post fail
      have ret : (⟨u,mmapCallMem v m⟩ : Call).Returns o := by
        rcases post with ⟨_,_,_,_,_,_,_,_,_,_,ret,_⟩ | ⟨_,_,ret,_⟩ <;> exact ret
      cases before with
      | @mk sc d start init H v m planned before issued large path regs req state counts plan =>
        have site := Group65.mk before issued large path regs req state counts plan
        obtain ⟨count,pages,bytes,bx,_,pmax,_,cmax,_⟩ := plan
        have eqs := List.cons.inj (List.cons.inj regs).2
        have c12 := List.cons.inj eqs.2
        have c13 := List.cons.inj c12.2
        have c14 := List.cons.inj c13.2
        have c15 := List.cons.inj c14.2
        have cls := (congrArg (Value.get 64) c12.1).trans issued.class12
        obtain ⟨w,steps,ready,sp,flag,ctl⟩ := mmap_success_resume (slotFrames s) sc count (16*sizeClass sc) pages
          entry ret ((congrArg (Value.get 64) c15.1).trans issued.ctx) cls
          ((congrArg (Value.get 64) c14.1).trans issued.class14)
          ((congrArg (Value.get 64) c13.1).trans issued.stride) bx (len.trans bytes) read fail
        exact ⟨_,steps,f.mapped hp site entry post effect df reps fail cls (issued.input.chosen.fits issued.input.small).1
          bx cmax bytes pmax ready sp flag ctl⟩
  · intro c s rs t hx hi
    cases hx
    exact hi "alloc_slot" _ 66 _ func_alloc_slot rfl

theorem group_resume (f : GroupFrame) : Edge Group66 SlotTail 8 := by
  intro c s rs t
  exact group_resume_to (c:=c) (s:=s) (rs:=rs) (t:=t) ⟨f.failed,f.mapped⟩

end ProvableZdr.Mallocng.Malloc.Public
