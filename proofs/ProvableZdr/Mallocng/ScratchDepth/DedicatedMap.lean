import ProvableZdr.Mallocng.Public.DedicatedMapView
import ProvableZdr.Mallocng.ScratchDepth.DedicatedFrame

namespace ProvableZdr.Mallocng.ScratchDepth

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs)
open Malloc.Public

theorem dedicated_stack {c : HeapCall} {m : KernelData} (hp : HeapPre c c.call.args c.call.mem)
    (wr : Writable image.code m (scratchBase c) stackScratch) :
    Writable c.E.code m (scratchBase c dedicatedDepth) dedicatedDepth := by
  have sub := same_stack_within (c := c) hp.stack.1 (by decide : dedicatedDepth ≤ stackScratch) 0
  exact hp.code ▸ wr.sub sub.1 sub.2

/-- Attach the concrete wrapper effect to the block-24 CALL and prologue. -/
theorem dedicated_mapped_frame {c : HeapCall} {v m z extra H owner pages ax}
    (hp : HeapPre c c.call.args c.call.mem) (regs : PublicRegs c v)
    (entry : m = dedicatedMapMem v (AllocSlot.saved c.call))
    (effect : GroupEffect c.E H m z ax owner pages extra (dedicatedWrites c)) :
    HeapFrameW c.H (ownWrites c dedicatedDepth) c.call.mem z (mapHeap c.H extra) := by
  obtain ⟨_,_,_,wrap⟩ := dedicated_mmap_scratch_le v [] hp regs.sp
  have pc : place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 108 = mapPC := by decide +kernel
  have reply := effect.frame
  rw [entry] at reply
  rw [pc] at wrap
  exact widen_frame (wrap extra z reply) (Nat.le_trans (by decide : dedicatedDepth ≤ stackScratch) hp.stack.1)
    (by decide)

theorem footer_forget {depth c s rs t} (h : FooterAt depth c s rs t) : Footer c s rs t := by
  cases h with
  | failed state _ replies => exact .failed state replies
  | selected state _ replies => exact .selected state replies

theorem pure_footer_forget {P depth n} (edge : PureEdge P (FooterAt depth) n) : PureEdge P Footer n := by
  intro c s rs t hp h
  obtain ⟨u,path,finish⟩ := edge hp h
  exact ⟨u,path,footer_forget finish⟩

end ProvableZdr.Mallocng.ScratchDepth
