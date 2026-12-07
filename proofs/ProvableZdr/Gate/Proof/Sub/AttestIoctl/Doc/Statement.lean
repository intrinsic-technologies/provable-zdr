import ProvableZdr.Gate.Proof.Invariant

/-! # `DocRecordAt` (for `FrameWriteSource`)

At the ATTEST arm's return `0x400d4d` in `gate_main` (after `call record_phase` at `0x400d48`)
with a non-negative result, the session sends the document frame: its body is the record body at
`0x5510e9` and its size is `rax`. A negative result (`rax = -1` from `0x4057dd`, every failed
check of the arm) takes the `js` at `0x400d50` and is excluded. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl
open Spec Spec.Gate LinuxUser

def DocRecordAt (MachineInv : KernelState → Prop) : Prop :=
  ∀ {h s w}, Invariant installed h s w → MachineInv s → Control.selected s →
    s.RIP.toNat = 0x400d4d → (s.regValue .rax).msb = false →
    ∃ f next, (monAt installed h).session.phase = .sending f next ∧ f.kind = 0x81 ∧
      bytesAt s 0x5510e9 f.body ∧ s.regValue .rax = BitVec.ofNat 64 f.body.size

end ProvableZdr.Gate.Proof.Sub.AttestIoctl
