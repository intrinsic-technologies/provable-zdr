import ProvableZdr.Mallocng.Public.ParentTimers
import ProvableZdr.Mallocng.Public.ParentDispatch

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word NumDisjoint KeptBytes)
open ProvableZdr.Llama2c.StackWords (slot save_kept)
open AllocSlot hiding blk

theorem recursive_call_stores {c H m w u z} (sp : word w 4=c.call.rsp-168)
    (regs : RecursiveCallRegs w u) (edits : HeapStores H (saved ⟨u,nestedCallMem w m⟩) z) :
    ∃ W, KeptBytes m z W ∧ ∀ x∈W, InnerWrite c H x := by
  let d : Call := ⟨u,nestedCallMem w m⟩
  have stack : d.rsp=c.call.rsp-176 := by rw [show d.rsp=word w 4-8 from regs.rsp,sp,BitVec.sub_sub];rfl
  obtain ⟨_,changed,sites⟩ := edits
  refine ⟨_,(recursiveCall_kept w m).trans ((save_kept d (spills d) d.mem).trans changed),?_⟩
  intro x hx
  rcases List.mem_append.mp hx with first|last
  · simp only [recursiveWrites,List.mem_cons,List.not_mem_nil,or_false] at first
    rcases first with rfl|rfl|rfl
    · exact .inl ⟨144,by decide,by change 128+8≤144;decide,by dsimp only;rw [sp];bv_omega⟩
    · exact .inl ⟨152,by decide,by change 128+4≤152;decide,by dsimp only;rw [sp];bv_omega⟩
    · exact .inl ⟨176,by decide,by change 128+8≤176;decide,by dsimp only;rw [sp];bv_omega⟩
  · rcases List.mem_append.mp last with saves|body
    · obtain ⟨⟨j,val⟩,hj,rfl⟩ := List.mem_map.mp saves
      have bound := j.isLt
      refine .inl ⟨176+8*j.val,by unfold stackScratch;omega,by dsimp;omega,?_⟩
      change slot d j=_
      rw [slot,stack,BitVec.sub_sub,BitVec.ofNat_add];rfl
    · exact .inr (sites x body).1

/-- All reusable rings of the recursive parent rejoin block 102 with the pending child slot. -/
theorem parent_reused_post {x : ParentContext} {sc d v H o P}
    (hp : HeapPre x.c x.c.call.args x.c.call.mem) (h : Issued x.c sc d v x.m H)
    (nested : 16*unitsAt x.m sc+16≤2048) (arg : word x.v 7=BitVec.ofNat 64 (parentClass (unitsAt x.m sc)))
    (dx : word x.v 2=BitVec.ofNat 64 (groupCount sc (useAt x.m sc)))
    (bx : word x.v 3=BitVec.ofNat 64 (groupCount sc (useAt x.m sc)))
    (keep : ∀ j (hj : j<Reg.count), j∈[4,5,12,13,14,15,22,39,53] → x.v[j]=v[j])
    (regs : RecursiveCallRegs x.v x.args)
    (reused : ParentReused x.c.E ⟨x.args,nestedCallMem x.v x.m⟩ H (parentClass (unitsAt x.m sc))
      (16*unitsAt x.m sc+12) o P)
    (reps : ∀ r∈x.rs, SiteReply x.c.E x.c.call.mem.current r) :
    ∀ z, TimersExpired o.store z → parentSpec.post x {o with store:=z} [] := by
  have sp : word x.v 4=word v 4 := congrArg (Value.get 64) (keep 4 (by decide) (by decide))
  have top : word x.v 4=x.c.call.rsp-168 := by rw [sp,h.sp,h.input.rsp,BitVec.sub_sub];rfl
  obtain ⟨_,kb,sites⟩ := recursive_call_stores top regs reused.edits
  obtain ⟨mem,caller⟩ := inner_store_frame hp h.memory h.caller kb sites reused.inv reused.regions reused.allocs reused.base
  have ctx := (hp.scratchApart (scratchBase x.c,stackScratch) (by simp [scratch])).1
  have outer (i : Fin 7) : NumDisjoint (slot d i,8) (ctxAddr,ctxSize) := by
    rw [inner_slot_addr h.input]
    exact NumDisjoint.within (stack_within hp (by omega) (by have := i.isLt;unfold stackScratch;omega))
      ⟨Nat.le_refl _,Nat.le_refl _⟩ ctx
  have live := parent_reuse_live d x.v x.args h.memory.inv h.memory.inj h.issued h.unused
    (sp ▸ h.site) regs h.stack (sp.trans h.sp) h.innerSaves reused.edits outer (sp ▸ h.pair) h.nullLinks
  have smaller := (recursiveParent_class (h.input.chosen.fits h.input.small).1 nested).2.1
  have ne : sc≠parentClass (unitsAt x.m sc) := Nat.ne_of_lt smaller
  have empty := (reused.state.other sc ne).trans h.empty
  have flag : o.values[22].get 1=0 := (congrArg (Value.get 1) (reused.df.trans
    ((regs.kept 22 (by decide) (by decide)).trans (keep 22 (by decide) (by decide))))).trans h.df
  intro z timers
  obtain ⟨final,after,localFrame⟩ := parent_return_timers timers mem caller live
  refine ⟨reused.returns,?_⟩
  simpa only [List.append_nil] using (parent_selected_tail (o:={o with store:=z}) (s:=x.s) hp h nested arg dx bx keep regs
    reused.returns flag final after localFrame (reused.state.issued _ h.issued) (reused.state.unlisted h.unused) empty
    reused.chosen (.reuse reused.pages) reused.vacancies reps)

end ProvableZdr.Mallocng.Malloc.Public
