import ProvableZdr.Llama2c.RunState.Machine.Entry
import ProvableZdr.Llama2c.RunState.HeapSite

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Composition.Concrete

/-- At each field call the 120-byte local frame and its pushed return word
    put calloc's RSP 128 bytes below malloc_run_state entry. -/
theorem callocStackBounds {l ds H} (cut : CutState l .state ds H) {f : Field} {v w : Regs}
    (sp : word v 4 = (callAt (atPrefix l ds)).rsp - 120) (args : f.Args v w) :
    0x401100 ≤ (word w 4).toNat ∧ (word w 4).toNat + 8 < 2^64 := by
  let s := atPrefix l ds
  let top := (reg s .rsp + 8) + 968
  have slot : StateSlot l ds H s := cut.extra
  have win := slot.heap.window
  have deep : 32712 ≤ top.toNat := win.low
  have low : 0x419000 ≤ top.toNat - 32712 := slot.layout.stackBase
  have high : top.toNat + 56 ≤ Memory.userLimit := win.high
  have outer := (entryArgs cut.saved).1
  change (callAt s).rsp = reg s .rsp at outer
  have addr : word w 4 = top - 1104 := by
    rw [args.sp,sp,outer]
    dsimp [top,s]
    bv_omega
  have exactNat := win.at_ (k := 1104) (by decide)
  change (top - 1104).toNat = top.toNat - 1104 at exactNat
  rw [addr,exactNat]
  unfold Memory.userLimit at high
  omega

end ProvableZdr.Llama2c.RunState.Machine
