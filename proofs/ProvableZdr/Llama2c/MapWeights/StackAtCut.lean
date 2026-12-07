import ProvableZdr.Llama2c.MapWeights.Room
import ProvableZdr.Llama2c.MapWeights.MallocSites

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs LinuxUser LinuxUserProofs Composition Concrete

/-- All ten mallocs push the return word at the same offset from mapper entry.
    Main's stack window supplies the physical text floor and the Linux address
    limit used to read that word. -/
theorem mallocStackAtCut {l ds H a v w} {p : Plan} (cut : CutState l .weights ds H)
    (outer : p.outer.rsp = reg (atPrefix l ds) .rsp)
    (sp : word v 4 = p.outer.rsp - 136) (args : Allocation.Args a v w) :
    0x401100 ≤ (word w 4).toNat ∧ (word w 4).toNat + 8 ≤ AddressSpace.userAddressLimit := by
  have slot : WeightsSlot l ds H (atPrefix l ds) := cut.extra.2.2
  let B := reg (atPrefix l ds) .rsp + 120
  have high := slot.top
  have low := slot.layout.stackBase
  change (B+968).toNat + 56 ≤ AddressSpace.userAddressLimit at high
  change 0x419000 ≤ (B+968).toNat - 32712 at low
  rw [args.rsp,sp,outer]
  have baseHigh : (B+968).toNat + 56 ≤ 2^47 := Nat.le_trans high (by decide)
  have noWrap : (B+968).toNat = B.toNat + 968 := by
    have := slot.heap.window.low
    change 32712 ≤ (B+968).toNat at this
    bv_omega
  change (reg (atPrefix l ds) .rsp + 120 + 968).toNat = _ at noWrap
  have lo : 32712 ≤ (reg (atPrefix l ds) .rsp + 120 + 968).toNat := slot.heap.window.low
  dsimp [B] at high low baseHigh noWrap
  change _ ≤ 2^47 - 4096 at high
  change _ ∧ _ ≤ 2^47 - 4096
  bv_omega

end ProvableZdr.Llama2c.MapWeights
