import ProvableZdr.Mallocng.Public.Entry
import ProvableZdr.Mallocng.Public.Promote
import ProvableZdr.Mallocng.Public.DedicatedAssembly
import ProvableZdr.Mallocng.Public.Reuse
import ProvableZdr.Mallocng.Public.MetaEntry
import ProvableZdr.Mallocng.Public.MetaRefinement
import ProvableZdr.Mallocng.Public.MetaProtected
import ProvableZdr.Mallocng.Public.ColdParent
import ProvableZdr.Mallocng.Public.WarmParent
import ProvableZdr.Mallocng.Public.GroupPublish
import ProvableZdr.Mallocng.Public.NullUnlock
import ProvableZdr.Mallocng.Calloc.Contract

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe)
open AllocSlot hiding blk

/-- The non-null meta path spills the pointer twice before entering group sizing.
The null path uses the existing failure-return theorem, starting at 132 itself. -/
theorem meta_cases : Edge Meta132 (EitherCut SlotTail At133) 16 := by
  apply PureEdge.edge (P:=Meta132) (Q:=EitherCut SlotTail At133)
  · intro c s rs t hp h
    cases h with
    | @mk before after t d args m o start call ctx pre post reps =>
      have site := SlotReply.mk (body:=Fn.alloc_slot.b132) start call ctx pre post reps
      by_cases fail : word o.values 0=0
      · exact ⟨_,(StepsLe.refl image _).mono (by decide),.inl (meta_null_frame hp site fail)⟩
      obtain ⟨write,aligned,frame⟩ := meta_issued_frame hp site fail
      obtain ⟨w,step,addr,stride,regs⟩ := b132_step o.values o.store (slotFrames s) write aligned
      rw [ite_eq_right fail] at step
      obtain ⟨sc,alloc,H,good⟩ := frame w addr stride regs
      exact ⟨_,StepsLe.blockAt func_alloc_slot step (by decide),.inr (.mk site step good)⟩
  · intro c s rs t h hi
    cases h
    exact hi "alloc_slot" _ 132 _ func_alloc_slot rfl

private theorem identity_edge (P : Cut) : Edge P P 0 := by
  intro c s rs t _ h K L tid task α obs acc dest n next
  simpa using next rs t h

theorem fresh_edge (room : ∀ c, HeapPre c c.call.args c.call.mem → SlotRoomAt c) (metaCall : SatisfiesCalls image "__malloc_alloc_meta" metaCallerSpec) :
    ∃ n, Edge FreshSite SlotTail n := by
  have groups : Edge Group65 SlotTail _ := Edge.trans (P:=Group65) (Q:=Group66) (R:=SlotTail)
    group_call (group_resume group_frame)
  have later : Edge (EitherCut Group65 Parent101) SlotTail _ := Edge.either (P:=Group65) (Q:=Parent101) (R:=SlotTail)
    groups (parent_edge coldParent)
  have plan : Edge Planned SlotTail _ := Edge.either (P:=SlotTail) (Q:=EitherCut Group65 Parent101) (R:=SlotTail)
    (identity_edge SlotTail) later
  have sized : Edge At133 SlotTail _ := Edge.trans (P:=At133) (Q:=Planned) (R:=SlotTail) (size_cases warm_frame) plan
  have outcome : Edge (EitherCut SlotTail At133) SlotTail _ := Edge.either (P:=SlotTail) (Q:=At133) (R:=SlotTail)
    (identity_edge SlotTail) sized
  have resume : Edge Meta132 SlotTail _ := Edge.trans (P:=Meta132) (Q:=EitherCut SlotTail At133) (R:=SlotTail)
    meta_cases outcome
  have call : Edge FreshSite Meta132 _ := call_edge (P:=FreshSite) (Q:=Meta132) metaCall (slot_meta_site room) (by
    intro c s rs t hx hi; cases hx; exact hi "alloc_slot" _ 131 _ func_alloc_slot rfl)
  exact ⟨_,Edge.trans (P:=FreshSite) (Q:=Meta132) (R:=SlotTail) call resume⟩

private theorem malloc_edges :
    ∃ d n, Edge Dedicated Footer d ∧ Edge SlotCall Footer n := by
  have metaCall := refined (refined AM.am_satisfies_sites amDF) am_frame
  obtain ⟨d,dedicated⟩ := dedicated_edge publicMetaRoom.dedicated metaCall
  obtain ⟨n,fresh⟩ := fresh_edge publicMetaRoom.slot metaCall
  have doneFresh : Edge FreshSite Slot19 _ := Edge.trans (P:=FreshSite) (Q:=SlotTail) (R:=Slot19) fresh slot_tail_edge
  have paths : Edge (EitherCut ReuseSite FreshSite) Slot19 _ :=
    Edge.either (P:=ReuseSite) (Q:=FreshSite) (R:=Slot19) (reuse_frame_edge reuse_frame) doneFresh
  have slots : Edge SlotStart Slot19 _ :=
    Edge.trans (P:=SlotStart) (Q:=EitherCut ReuseSite FreshSite) (R:=Slot19) slot_cases paths
  have entered : Edge SlotCall Slot19 _ := Edge.trans (P:=SlotCall) (Q:=SlotStart) (R:=Slot19) (slot_enter slot_push) slots
  have signed : Edge Slot19 (EitherCut Failed53 Footer) 16 := PureEdge.edge (P:=Slot19) (Q:=EitherCut Failed53 Footer)
    slot_handoff (by intro c s rs t hx hi; cases hx; exact hi "__libc_malloc_impl" _ 19 _ func_malloc rfl)
  have unlock : Edge Failed53 Footer 16 := PureEdge.edge (P:=Failed53) (Q:=Footer) failed_unlock (by
    intro c s rs t hx hi; cases hx; exact hi "__libc_malloc_impl" _ 53 _ func_malloc rfl)
  have finish : Edge Slot19 Footer _ := Edge.trans (P:=Slot19) (Q:=EitherCut Failed53 Footer) (R:=Footer) signed
    (Edge.either (P:=Failed53) (Q:=Footer) (R:=Footer) unlock (identity_edge Footer))
  exact ⟨_,_,dedicated,Edge.trans (P:=SlotCall) (Q:=Slot19) (R:=Footer) entered finish⟩

/-- The frozen malloc implementation satisfies the public heap contract for every kernel rule. -/
theorem malloc_satisfies (Rule : KernelState × Decision → Prop) :
    SatisfiesCalls image "__libc_malloc_impl" (mallocSpec Rule) := by
  obtain ⟨_,_,dedicated,slots⟩ := malloc_edges
  exact satisfies_of_edges promote dedicated slots Rule

theorem malloc_satisfies_sites (Rule : KernelState × Decision → Prop) :
    SatisfiesCalls image "__libc_malloc_impl" (mallocSiteSpec Rule) := by
  obtain ⟨_,_,dedicated,slots⟩ := malloc_edges
  exact satisfies_of_edges_sites promote dedicated slots Rule

theorem heapContracts (Rule : KernelState × Decision → Prop) : HeapContracts image Rule :=
  heapContracts_of_malloc (malloc_satisfies Rule)

end ProvableZdr.Mallocng.Malloc.Public
