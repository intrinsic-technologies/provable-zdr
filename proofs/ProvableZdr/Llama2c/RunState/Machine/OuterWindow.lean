import ProvableZdr.Llama2c.RunState.Machine.Stack
import ProvableZdr.Llama2c.CallLegs.InvocationReceipts
import ProvableZdr.Llama2c.CallLegs.RowFrame

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng

/-- From the first calloc prefix through its pre-RET state, the actual
    stack pointer is strictly below the normal return cut of malloc_run_state. -/
theorem fieldBeforeBack {l row H root now x} (cut : CutState l .state row H)
    (entered : reg (atPrefix l root.key.entry) .rsp=reg (atPrefix l row) .rsp-128)
    (live : HeapInvocation.Live l root now x) : ¬ RowStop l .state (atPrefix l row) x.machine := by
  let s := atPrefix l row
  let top := reg s .rsp+8+968
  have slot : StateSlot l row H s := cut.extra
  have deep : 32712≤top.toNat := slot.heap.window.low
  have high := slot.heap.window.at_ (k:=968) (by decide)
  change (top-968).toNat = top.toNat-968 at high
  have low := slot.heap.window.at_ (k:=1104) (by decide)
  change (top-1104).toNat = top.toNat-1104 at low
  have first : reg (atPrefix l root.key.entry) .rsp=top-1104 := by
    rw [entered];dsimp [top,s];bv_omega
  have last : reg s .rsp+8=top-968 := by dsimp [top];bv_omega
  intro back
  have bound := live.bound live.inside
  rw [live.inside.physical.2,back.2,first] at bound
  change (reg s .rsp+8).toNat≤(top-1104).toNat at bound
  rw [last,high,low] at bound
  omega

end ProvableZdr.Llama2c.RunState.Machine
