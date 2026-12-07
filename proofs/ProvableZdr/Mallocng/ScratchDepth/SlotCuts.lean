import ProvableZdr.Mallocng.Public.SlotReturn

namespace ProvableZdr.Mallocng.ScratchDepth

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open Malloc Malloc.Public

/-- The original slot-return witness and the frame of that same returned heap. -/
inductive Slot19At (depth : Nat) (c : HeapCall) (s : Frames) (rs : Replies) : Thread KernelData → Prop
  | mk {v m H sc} (state : Slot19State c v m H sc)
      (frame : HeapFrameW c.H (ownWrites c depth) c.call.mem m H)
      (reps : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r) :
    Slot19At depth c s rs (blk 19 Fn.__libc_malloc_impl.b19 v m s)

/-- A negative slot return reaches the unlock call with the same memory and heap. -/
inductive Failed53At (depth : Nat) (c : HeapCall) (s : Frames) (rs : Replies) : Thread KernelData → Prop
  | mk {v m H sc w} (input : Slot19State c v m H sc)
      (frame : HeapFrameW c.H (ownWrites c depth) c.call.mem m H)
      (negative : ((ProvableZdr.Llama2c.word v 0).setWidth 32).msb=true)
      (reps : ∀ r ∈ rs, SiteReply c.E c.call.mem.current r) (keep : ClassKeeps v w)
      (lock : ProvableZdr.Llama2c.word w 14=mallocLockAddr) :
    Failed53At depth c s rs (blk 53 Fn.__libc_malloc_impl.b53 w m s)

end ProvableZdr.Mallocng.ScratchDepth
