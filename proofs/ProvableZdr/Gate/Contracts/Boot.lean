import ProvableZdr.Gate.Contracts.Boot.Load
import ProvableZdr.Gate.Contracts.Boot.First

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate

theorem GateContract.qemuFirstInstruction : ProductiveBoot installed gateElf := by
  obtain ⟨t, step⟩ := Qemu.first_instruction Qemu.input Qemu.launch qemuBoot.choice
  exact ⟨Qemu.state, {}, t, [], Qemu.boot_ok, Qemu.loaded, step⟩

end ProvableZdr.Gate.Proof
