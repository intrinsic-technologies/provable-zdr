import ProvableZdr.Mallocng.ScratchDepth.SlotTail

namespace ProvableZdr.Mallocng.ScratchDepth
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word ExecWithin)
open Malloc Malloc.Public

/-- On a successful slot index the selected ring head is a mapped group. -/
def MappedHead (v : ProvableZdr.Llama2c.Regs) (H : HeapState) (sc : Nat) : Prop :=
  ((word v 0).setWidth 32).msb ≠ true → ∀ g ∈ H.metas, H.active sc = g.addr → g.maplen ≠ 0

inductive MappedTail (c : HeapCall) (s : Frames) (rs : Replies) : Thread KernelData → Prop
  | ready {sc d n start post} (input : SlotInput c sc d) (tail : Tail c.E d n start post)
      (reps : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r)
      (frame : ∀ o, ExecWithin image n (start []) o → d.Returns o → post o →
        ∃ H, Slot19State c o.values o.store H sc ∧ HeapFrameW c.H (ownWrites c 720) c.call.mem o.store H ∧
          MappedHead o.values H sc) : MappedTail c s rs (start (slotFrames s))

theorem MappedTail.forget {c s rs t} (h : MappedTail c s rs t) : SlotTailAt 720 c s rs t := by
  cases h with
  | ready input tail reps frame =>
    exact .ready input tail reps fun o run ret good => (frame o run ret good).imp fun H h => ⟨h.1,h.2.1⟩

inductive Mapped19 (c : HeapCall) (s : Frames) (rs : Replies) : Thread KernelData → Prop
  | mk {v m H sc} (input : Slot19State c v m H sc) (frame : HeapFrameW c.H (ownWrites c 720) c.call.mem m H)
      (reps : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r) (head : MappedHead v H sc) :
      Mapped19 c s rs (blk 19 Fn.__libc_malloc_impl.b19 v m s)

theorem mapped_tail_return : Edge MappedTail Mapped19 1406 := by
  intro c s rs t hp h K L tid task α obs base Q b next
  cases h with
  | ready input tail reps frame =>
    obtain ⟨o,run,ret,good,⟨k,bound,path⟩,loc⟩ := slot_tail_path input tail s
    obtain ⟨H,state,kept,head⟩ := frame o run ret good
    exact (CallsInvariant.steps loc path (next rs _ (.mk state kept reps head))).mono (by omega)

inductive OwnerFooter (depth : Nat) (P : Meta → Prop) (c : HeapCall) (s : Frames) (rs : Replies) : Thread KernelData → Prop
  | failed {v m H} (state : ReturnState c v m H) (frame : HeapFrameW c.H (ownWrites c depth) c.call.mem m H)
      (reps : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r) : OwnerFooter depth P c s rs (blk 23 Fn.__libc_malloc_impl.b23 v m s)
  | selected {v m H g i} (state : Selected c v m H g i) (frame : HeapFrameW c.H (ownWrites c depth) c.call.mem m H)
      (reps : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r) (owner : P g) :
      OwnerFooter depth P c s rs (blk 48 Fn.__libc_malloc_impl.b48 v m s)

theorem OwnerFooter.forget {depth P c s rs t} (h : OwnerFooter depth P c s rs t) : FooterAt depth c s rs t := by
  cases h with
  | failed state frame reps => exact .failed state frame reps
  | selected state frame reps _ => exact .selected state frame reps

end ProvableZdr.Mallocng.ScratchDepth
