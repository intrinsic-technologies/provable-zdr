import ProvableZdr.Mallocng.ScratchDepth.SlotCuts

namespace ProvableZdr.Mallocng.ScratchDepth

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (ExecWithin)
open Malloc Malloc.Public

/-- The frame belongs to the same heap selected by the physical alloc_slot return. -/
inductive SlotTailAt (depth : Nat) (c : HeapCall) (s : Frames) (rs : Replies) : Thread KernelData → Prop
  | ready {sc d n start post} (input : SlotInput c sc d) (tail : Tail c.E d n start post)
      (reps : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r)
      (frame : ∀ o, ExecWithin image n (start []) o → d.Returns o → post o →
        ∃ H, Slot19State c o.values o.store H sc ∧ HeapFrameW c.H (ownWrites c depth) c.call.mem o.store H) :
    SlotTailAt depth c s rs (start (slotFrames s))

theorem SlotTailAt.forget {depth c s rs t} (h : SlotTailAt depth c s rs t) : SlotTail c s rs t := by
  cases h with
  | ready inp tail reps frame =>
    exact .ready inp tail reps fun o run ret good => (frame o run ret good).imp fun _ pair => pair.1

theorem slot_tail_at_depth {depth} : Edge (SlotTailAt depth) (Slot19At depth) 1406 := by
  intro c s rs t hp h K L tid task α obs base Q b next
  cases h with
  | ready input tail reps frame =>
    obtain ⟨o,run,ret,good,⟨k,bound,path⟩,loc⟩ := slot_tail_path input tail s
    obtain ⟨H,state,kept⟩ := frame o run ret good
    exact (CallsInvariant.steps loc path (next rs _ (.mk state kept reps))).mono (by omega)

/-- Shared constructors for the original and the 720-byte post at block 102. -/
def SlotTailWithFrame (keepFrame : Bool) : Cut := if keepFrame then SlotTailAt 720 else SlotTail

theorem slot_tail_with_frame {keepFrame c s rs sc d n start post} (input : SlotInput c sc d)
    (tail : Tail c.E d n start post) (reps : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r)
    (result : ∀ o, ExecWithin image n (start []) o → d.Returns o → post o →
      ∃ H, Slot19State c o.values o.store H sc ∧
        (keepFrame=true → HeapFrameW c.H (ownWrites c 720) c.call.mem o.store H)) :
    SlotTailWithFrame keepFrame c s rs (start (slotFrames s)) := by
  cases keepFrame with
  | false =>
    exact SlotTail.ready input tail reps fun o run ret post => (result o run ret post).imp fun _ h => h.1
  | true =>
    exact SlotTailAt.ready input tail reps fun o run ret post => (result o run ret post).imp fun _ h => ⟨h.1,h.2 rfl⟩

end ProvableZdr.Mallocng.ScratchDepth
