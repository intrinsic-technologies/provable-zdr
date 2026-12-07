import ProvableZdr.Mallocng.Public.SlotStoreFrame
import ProvableZdr.Mallocng.ScratchDepth.DedicatedFrame

namespace ProvableZdr.Mallocng.ScratchDepth

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Range KeptBytes)
open Malloc Malloc.Public

/-- A stack-only store bounded at both ends in entry-RSP coordinates. -/
def SlotStackStore (c : HeapCall) (offset : Nat) (w : Range) : Prop :=
  ∃ k, k ≤ 720 ∧ offset+w.2 ≤ k ∧ w.1=c.call.rsp-BitVec.ofNat 64 k

theorem SlotStackStore.wide {c offset w} (h : SlotStackStore c offset w) : Below c offset w :=
  let ⟨k,cap,hi,addr⟩ := h
  ⟨k,Nat.le_trans cap (by decide),hi,addr⟩

/-- A concrete group store in the context, heap, or between the stated upper
frame offset and malloc's 720-byte lower limit. -/
def SlotStore (c : HeapCall) (H : HeapState) (offset : Nat) (w : Range) : Prop :=
  SlotStackStore c offset w ∨
    Within w (ctxAddr,ctxSize) ∨ Free.MetaWrite H w

theorem SlotStore.wide {c H offset w} (h : SlotStore c H offset w) :
    Below c offset w ∨ Within w (ctxAddr,ctxSize) ∨ Free.MetaWrite H w :=
  h.imp (fun ⟨k,cap,hi,addr⟩ => ⟨k,Nat.le_trans cap (by decide),hi,addr⟩) id

theorem slot_stores_frame {c m z H J sc offset W} (hp : HeapPre c c.call.args c.call.mem)
    (mem : MemoryState c m H) (caller : SlotCaller c m H sc)
    (frame : HeapFrameW c.H (ownWrites c 720) c.call.mem m H)
    (kb : KeptBytes m z W) (writes : ∀ w ∈ W, SlotStore c H offset w)
    (regions : J.regions=H.regions) : HeapFrameW c.H (ownWrites c 720) c.call.mem z J := by
  have pre := pre_at_depth hp (by decide : 720≤stackScratch)
  have wide := same_stack_within hp.stack.1 (by decide : 720≤stackScratch) 0
  apply bounded_stores frame kb mem.inj mem.sys mem.inv (hp.code ▸ caller.write.sub wide.1 wide.2) regions
  intro w hw
  rcases writes w hw with ⟨k,cap,hi,eq⟩ | other
  · have sub := Malloc.stack_within (i:=k) (n:=w.2) pre (by omega) cap
    exact .inl ⟨eq ▸ sub.1,eq ▸ sub.2⟩
  · exact .inr other

end ProvableZdr.Mallocng.ScratchDepth
