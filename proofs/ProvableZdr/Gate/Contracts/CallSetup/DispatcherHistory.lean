import ProvableZdr.Gate.Contracts.CallSetup.InstructionHistory

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser X86 X86Proofs

/-- record_phase pivots to the gate stack, calls gate_phase, and the
unsigned JA falls through into the single-instruction dispatch block. -/
def dispatcherPath : InstructionPath :=
  let pcs : Array (BitVec 64) := #[0x400014, 0x400016, 0x400019, 0x400020,
    0x4011a0, 0x4011a1, 0x4011a3, 0x4011a5, 0x4011a7, 0x4011a9, 0x4011aa,
    0x4011b1, 0x4011b4, 0x4011b7, 0x4011ba, 0x4011c0]
  ⟨fun i => pcs[i]?.getD 0, pcs.size - 1⟩

end ProvableZdr.Gate.Proof.CallSetup
