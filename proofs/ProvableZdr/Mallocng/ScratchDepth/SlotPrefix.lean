import ProvableZdr.Mallocng.Public.SlotFootprint
import ProvableZdr.Mallocng.ScratchDepth.MallocSpec

namespace ProvableZdr.Mallocng.ScratchDepth

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word KeptBytes)
open ProvableZdr.Llama2c.StackWords (slot ranges save_kept)
open Malloc Malloc.Public

/-- Both sets of six register saves, the saved class and the return PC fit
in the first 128 bytes below malloc's entry RSP. -/
theorem slot_prefix_scratch_le {c sc d} (hp : HeapPre c c.call.args c.call.mem)
    (input : SlotInput c sc d) :
    ∃ W, KeptBytes c.call.mem (AllocSlot.saved d) W ∧
      ∀ w ∈ W, Within w (scratchBase c 128,128) := by
  have pre := pre_at_depth hp (by decide : 128 ≤ stackScratch)
  obtain ⟨v,regs,mem,_⟩ := input.source
  have l : word v 4+12=c.call.rsp-60 := by rw [regs.sp]; bv_omega
  have p : word v 4-8=c.call.rsp-80 := by rw [regs.sp]; bv_omega
  have saves := save_kept c.call (AllocSlot.spills c.call) c.call.mem
  have put := (KeptBytes.store (AllocSlot.saved c.call) (word v 4+12) ((word v 2).setWidth 32)).trans
    (KeptBytes.store _ (word v 4-8) slotPC)
  have call : KeptBytes (AllocSlot.saved c.call) d.mem [(word v 4+12,4),(word v 4-8,8)] := by
    rw [mem]; exact put
  refine ⟨_,(saves.trans call).trans (save_kept d (AllocSlot.spills d) d.mem),?_⟩
  intro w hw
  rcases List.mem_append.mp hw with first | inner
  · rcases List.mem_append.mp first with h | h
    · exact saved_sites_at_depth pre (by decide) h
    · rcases List.mem_cons.mp h with rfl | last
      · exact l ▸ Malloc.stack_within (i:=60) pre (by decide) (by decide)
      · obtain rfl := List.mem_singleton.mp last
        exact p ▸ Malloc.stack_within (i:=80) pre (by decide) (by decide)
  · obtain ⟨⟨j,x⟩,hj,rfl⟩ := List.mem_map.mp inner
    have atSlot : slot d j=c.call.rsp-BitVec.ofNat 64 (80+8*j.val) := by
      rw [slot,input.rsp,BitVec.sub_sub,BitVec.ofNat_add]; rfl
    have maxSlot := j.isLt
    exact atSlot ▸ Malloc.stack_within (i:=80+8*j.val) pre (by omega) (by omega)

end ProvableZdr.Mallocng.ScratchDepth
