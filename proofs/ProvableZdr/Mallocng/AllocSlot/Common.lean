import ProvableZdr.Mallocng.Common

namespace ProvableZdr.Mallocng.AllocSlot

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs)

set_option maxRecDepth 8192

theorem func_alloc_slot : image.func "alloc_slot" = some (Fn.alloc_slot.ir place_alloc_slot) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.alloc_slot.fn, place_alloc_slot⟩)
    (i := entries.findIdx (fun e => e.fn.name == "alloc_slot")) rfl

noncomputable abbrev blk (b : Nat) (body : Placement → Body KernelData) (v : Regs)
    (m : KernelData) (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"alloc_slot", b, 0, ⟨v, body place_alloc_slot, m⟩, s⟩

/-- The first block after `alloc_meta` requires a 16-byte-aligned frame even on a null
return. The six pushes and 40-byte local area subtract 88 from `alloc_slot`'s entry RSP. -/
theorem metaFrame_aligned (p : BitVec 64) (room : 88 ≤ p.toNat) :
    (p - 88).toNat % 16 = 0 ↔ p.toNat % 16 = 8 := by
  rw [show (p - 88).toNat = p.toNat - 88 from ProvableZdr.Llama2c.rsp_sub_toNat room]
  omega

macro "alloc_slot_jump" : tactic => `(tactic|
  (simp only [Thread.transfer_jump_local, Thread.enter_of_func func_alloc_slot,
     Fn.alloc_slot.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]; rfl))

macro "alloc_slot_regs" : tactic => `(tactic|
  (intro i hi; intros; change i < 55 at hi
   iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)))

end ProvableZdr.Mallocng.AllocSlot
