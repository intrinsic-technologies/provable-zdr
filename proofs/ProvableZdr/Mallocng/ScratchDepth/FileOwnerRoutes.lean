import ProvableZdr.Mallocng.ScratchDepth.FileMalloc
import ProvableZdr.Mallocng.ScratchDepth.FileSite

namespace ProvableZdr.Mallocng.ScratchDepth
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open Malloc Malloc.Public

abbrev MappedFooter := OwnerFooter 720 (fun g => g.maplen ≠ 0)

private abbrev OtherCall : Cut := fun c _ _ _ => ¬ (request c = 1264 ∧ c.H.metas = [])
private abbrev FileResult := EitherCut MappedFooter OtherCall

private theorem immediately {P Q : Cut} (f : ∀ {c s rs t}, P c s rs t → Q c s rs t) : Edge P Q 0 := by
  intro c s rs t hp h K L tid task α obs acc target b next
  simpa only [Nat.zero_add] using next rs t (f h)

private theorem file_finish : Edge Mapped19 MappedFooter 32 := by
  have hand : Edge Mapped19 (EitherCut (Failed53At 720) MappedFooter) 16 := PureEdge.edge (P := Mapped19) (Q := EitherCut (Failed53At 720) MappedFooter)
    slot_handoff_mapped (by intro c s rs t h hi; cases h; exact hi "__libc_malloc_impl" _ 19 _ func_malloc rfl)
  have unlock : Edge (Failed53At 720) MappedFooter 16 := PureEdge.edge (P := Failed53At 720) (Q := MappedFooter)
    (failed_unlock_where (by decide) (by decide)) (by intro c s rs t h hi; cases h; exact hi "__libc_malloc_impl" _ 53 _ func_malloc rfl)
  have finish : Edge (EitherCut (Failed53At 720) MappedFooter) MappedFooter 16 := by
    intro c s rs t hp h K L tid task α obs acc Q b next
    rcases h with stop | done
    · exact unlock hp stop task obs acc Q b next
    · exact (next rs t done).mono (by omega)
  intro c s rs t
  exact Edge.trans (Q := EitherCut (Failed53At 720) MappedFooter) hand finish

/-- A first FILE malloc cannot reuse a ring member or nest in a parent.
    Every successful slot is published by the direct mapping edge. -/
theorem firstFile_routes (room : ∀ c, HeapPre c c.call.args c.call.mem → SlotRoomAt c)
    (metaCall : SatisfiesCalls image "__malloc_alloc_meta" metaCallerSpec) :
    ∃ cost, Edge SlotCall FileResult cost := by
  have tail : Edge MappedTail FileResult _ := Edge.trans (Q := Mapped19) mapped_tail_return
    (Edge.trans (Q := MappedFooter) file_finish (immediately (fun h => Or.inl h)))
  have mapRet : Edge Group66 FileResult _ := Edge.trans (Q := MappedTail) (group_resume_to group_frame_mapped) tail
  have mapping : Edge Group65 FileResult _ := Edge.trans (Q := Group66) group_call mapRet
  have parent : Edge Parent101 FileResult 0 := immediately (fun h => .inr (fun first => file_parent_excluded first.1 h))
  have cold : Edge (EitherCut Group65 Parent101) FileResult _ := Edge.either (P := Group65) (Q := Parent101) mapping parent
  have warm : WarmFrameFor OtherCall := by
    intro c s rs sc d v m H hp before h nested hot first
    have chosen := h.input.chosen
    rw [first.1] at chosen
    obtain rfl := file_chosen_class chosen
    exact (Nat.not_le_of_lt (file_group_must_map _)) nested
  have other : Edge OtherCall FileResult 0 := immediately (fun h => Or.inr h)
  have sized : Edge At133 FileResult _ := Edge.trans (Q := EitherCut OtherCall (EitherCut Group65 Parent101))
    (size_cases_to warm) (Edge.either (P := OtherCall) (Q := EitherCut Group65 Parent101) other cold)
  have reply : Edge Meta132 FileResult _ := Edge.trans (Q := EitherCut MappedTail At133) meta_cases_mapped
    (Edge.either (P := MappedTail) (Q := At133) tail sized)
  have invoke : Edge FreshSite Meta132 _ := call_edge (P := FreshSite) (Q := Meta132) metaCall (slot_meta_site room) (by
    intro c s rs t hx hi; cases hx; exact hi "alloc_slot" _ 131 _ AllocSlot.func_alloc_slot rfl)
  have fresh : Edge FreshSite FileResult _ := Edge.trans (Q := Meta132) invoke reply
  have reuse : Edge ReuseSite FileResult 0 := immediately (by
    intro c s rs t h
    right
    intro first
    cases h with
    | returned _ _ _ used => cases used <;> simp_all [first.2])
  have dispatch : Edge SlotStart FileResult _ := Edge.trans (Q := EitherCut ReuseSite FreshSite) slot_cases
    (Edge.either (P := ReuseSite) (Q := FreshSite) reuse fresh)
  exact ⟨_,Edge.trans (P := SlotCall) (Q := SlotStart) (R := FileResult) (slot_enter slot_push) dispatch⟩

end ProvableZdr.Mallocng.ScratchDepth
