import ProvableZdr.Llama2c.Main.Cleanup.Resources
import ProvableZdr.Llama2c.Calls.Code

namespace ProvableZdr.Llama2c.Main.Cleanup

open X86Proofs LinuxUser LinuxUserProofs Spec Composition Llama2c.Calls

/-- CRT overwrites main's incoming RET word when it calls exit. The slot is
eight bytes into an aligned 16-byte pair and shares a page with the writable
byte below main's original RSP. -/
theorem Resources.returnSlot {l s base} (h : Resources l s base) :
    Writable Img.image.code s.external (base+968) 8 := by
  let sp := base+968
  let w := h.window
  have low : 32712 ≤ sp.toNat := w.low
  have high : sp.toNat + 8 ≤ Memory.userLimit := Nat.le_trans (Nat.add_le_add_left (by decide) _) w.high
  have pos := w.at_ (k:=968) (by decide)
  change ((base+968)-968).toNat = sp.toNat-968 at pos
  rw [BitVec.add_sub_cancel] at pos
  have aligned : sp.toNat % 16 = 8 := by have := h.aligned; omega
  obtain ⟨page,mapped,permission⟩ := (w.writeAt (k:=1) (n:=1) (by decide) (by decide)).2.1 0 (by decide)
  have below : (sp-1).toNat = sp.toNat-1 := w.at_ (k:=1) (by decide)
  change (Memory.space s.external).mapping? (((sp-1).toNat+0)/4096) = some page at mapped
  rw [below,Nat.add_zero] at mapped
  refine ⟨high,?_,?_⟩
  · intro i hi
    refine ⟨page,?_,permission⟩
    change (Memory.space s.external).mapping? ((sp.toNat+i)/4096) = some page
    have same : (sp.toNat+i)/4096 = (sp.toNat-1)/4096 := by omega
    rwa [same]
  · intro x member
    have addr := (code_bounds x member).2
    have floor : 0x419000 ≤ sp.toNat-32712 := h.stackBase
    apply w.injective.apart (Nat.succ_le_of_lt (code_low x member)) high
    left
    change x.1.toNat+1 ≤ sp.toNat
    omega

end ProvableZdr.Llama2c.Main.Cleanup
