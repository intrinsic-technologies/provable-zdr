import ProvableZdr.Mallocng.ScratchDepth.SlotReuse
import ProvableZdr.Mallocng.Public.GroupPublish
import ProvableZdr.Mallocng.Public.WarmParent
import ProvableZdr.Mallocng.Public.MetaEntry
import ProvableZdr.Mallocng.Public.MetaReturn

namespace ProvableZdr.Mallocng.ScratchDepth

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word StepsLe)
open Malloc Malloc.Public
open AllocSlot hiding blk

/-- A cold parent is the sole remaining continuation after bounded reuse,
metadata refusal, available-parent publication, and mapped group publication. -/
abbrev GroupRoute := EitherCut (FooterAt 720) Parent101

private theorem map_edge {P Q R : Cut} {n} (edge : Edge P Q n)
    (f : ∀ {c s rs t}, Q c s rs t → R c s rs t) : Edge P R n := by
  intro c s rs t hp h K L tid task α obs acc target b next
  exact edge hp h task obs acc target b (fun zs t q => next zs t (f q))

private theorem skip_edge {P Q : Cut} (f : ∀ {c s rs t}, P c s rs t → Q c s rs t) :
    Edge P Q 0 := by
  intro c s rs t hp h K L tid task α obs acc target b next
  simpa only [Nat.zero_add] using next rs t (f h)

theorem meta_cases_mapped : Edge Meta132 (EitherCut MappedTail At133) 16 := by
  apply PureEdge.edge (P:=Meta132) (Q:=EitherCut MappedTail At133)
  · intro c s rs t hp h
    cases h with
    | @mk before after t d args m o start call ctx pre post reps =>
      have site := SlotReply.mk (body:=Fn.alloc_slot.b132) start call ctx pre post reps
      by_cases fail : word o.values 0=0
      · exact ⟨_,(StepsLe.refl image _).mono (by decide),.inl (meta_null_frame_at_depth_owner hp site fail)⟩
      obtain ⟨write,aligned,frame⟩ := meta_issued_frame hp site fail
      obtain ⟨w,step,addr,stride,regs⟩ := b132_step o.values o.store (slotFrames s) write aligned
      rw [ite_eq_right fail] at step
      obtain ⟨sc,alloc,H,good⟩ := frame w addr stride regs
      exact ⟨_,StepsLe.blockAt func_alloc_slot step (by decide),.inr (.mk site step good)⟩
  · intro c s rs t h hi; cases h; exact hi "alloc_slot" _ 132 _ func_alloc_slot rfl

theorem meta_cases_at_depth : Edge Meta132 (EitherCut (SlotTailAt 720) At133) 16 := by
  intro c s rs t
  exact map_edge (Q := EitherCut MappedTail At133) meta_cases_mapped (fun h => h.imp_left MappedTail.forget)

theorem grouped_routes (room : ∀ c, HeapPre c c.call.args c.call.mem → SlotRoomAt c)
    (metaCall : SatisfiesCalls image "__malloc_alloc_meta" metaCallerSpec) :
    ∃ cost, Edge SlotCall GroupRoute cost := by
  have finish : Edge (Slot19At 720) GroupRoute 32 :=
    map_edge (Q:=FooterAt 720) (slot_finish_at_depth (by decide) (by decide)) (fun h => .inl h)
  have tail : Edge (SlotTailAt 720) GroupRoute _ :=
    Edge.trans (Q:=Slot19At 720) slot_tail_at_depth finish
  have groupRet : Edge Group66 GroupRoute _ :=
    Edge.trans (Q:=SlotTailAt 720) (group_resume_to group_frame_at_depth) tail
  have mapping : Edge Group65 GroupRoute _ := Edge.trans (Q:=Group66) group_call groupRet
  have parent : Edge Parent101 GroupRoute 0 := skip_edge (fun h => .inr h)
  have cold : Edge (EitherCut Group65 Parent101) GroupRoute _ :=
    Edge.either (P:=Group65) (Q:=Parent101) mapping parent
  have plan : Edge (EitherCut (SlotTailAt 720) (EitherCut Group65 Parent101)) GroupRoute _ :=
    Edge.either (P:=SlotTailAt 720) (Q:=EitherCut Group65 Parent101) tail cold
  have sized : Edge At133 GroupRoute _ := Edge.trans
    (Q:=EitherCut (SlotTailAt 720) (EitherCut Group65 Parent101)) (size_cases_to warm_frame_at_depth) plan
  have outcomes : Edge (EitherCut (SlotTailAt 720) At133) GroupRoute _ :=
    Edge.either (P:=SlotTailAt 720) (Q:=At133) tail sized
  have reply : Edge Meta132 GroupRoute _ :=
    Edge.trans (Q:=EitherCut (SlotTailAt 720) At133) meta_cases_at_depth outcomes
  have invoke : Edge FreshSite Meta132 _ := call_edge (P:=FreshSite) (Q:=Meta132) metaCall (slot_meta_site room) (by
    intro c s rs t hx hi; cases hx; exact hi "alloc_slot" _ 131 _ func_alloc_slot rfl)
  have fresh : Edge FreshSite GroupRoute _ := Edge.trans (Q:=Meta132) invoke reply
  have reuse : Edge ReuseSite GroupRoute _ := Edge.trans (Q:=Slot19At 720) (reuse_at_depth (by decide) (by decide)) finish
  have branch : Edge (EitherCut ReuseSite FreshSite) GroupRoute _ := Edge.either (P:=ReuseSite) (Q:=FreshSite) reuse fresh
  have dispatch : Edge SlotStart GroupRoute _ := Edge.trans (Q:=EitherCut ReuseSite FreshSite) slot_cases branch
  exact ⟨_,Edge.trans (P:=SlotCall) (Q:=SlotStart) (R:=GroupRoute) (slot_enter slot_push) dispatch⟩

end ProvableZdr.Mallocng.ScratchDepth
