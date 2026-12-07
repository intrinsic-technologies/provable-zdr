import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers
import ProvableZdr.Gate.Contracts.CallSetup.EffectSite

/-! # The PID-1 forward instruction census (shared interface)

`ForwardAt pc`: a selected PID-1 run at the gate instruction `pc`, from an
invariant state, whose successor `target` lies in gate text, arrives at
`target` by one of the `GateArrival` cases, or `pc` is a RET and `target` is
`stackTop` (the top frame's continuation by `SlotSaved.stackTop_eq` under the
stack invariant; `GateArrival.of_ret` then gives the continuation case). The conclusion is exactly `SelectedRunTransfer`'s, so
`ForwardCensus` gives the census of PID 1's own non-crypto instructions.

Sites state their `runs` premises as `ForwardRegion pcs` for the PCs they
execute. -/

namespace ProvableZdr.Gate.Proof.Census
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess CallSetup

theorem parentAt_selected {s : KernelState} (active : Control.selected s) : parentAt s s.RIP :=
  ⟨_,Control.activeContext active.1 active.2,rfl⟩

theorem parentAt_selected_eq {s : KernelState} {t} (active : Control.selected s) (at_ : parentAt s t) : t = s.RIP := by
  obtain ⟨ctx,found,rip⟩ := at_
  rw [Control.activeContext active.1 active.2] at found
  cases found
  exact rip.symm

end ProvableZdr.Gate.Proof.Census
