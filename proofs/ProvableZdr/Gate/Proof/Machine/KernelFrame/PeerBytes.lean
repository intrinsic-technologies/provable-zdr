import ProvableZdr.Gate.Proof.Machine.ParentBss
import ProvableZdr.Gate.Proof.Machine.Defs

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Every byte of the measured private BSS survives a peer instruction, even when
that instruction writes user memory. -/
theorem peer_run_gateByte {h s w u i es addr} (inv : Invariant installed h s w) (mi : MachineInv s)
    (idle : ¬ Control.selected s) (step : Engine.step P s (.run i) = .next u es) (range : Pid1BssAddress addr) :
    Control.gateByte u addr = Control.gateByte s addr :=
  BssStep.gateByte inv mi.peerPages (BssStep.run_peer idle mi.pid1.pid1Process mi.defaultActions step) range

end ProvableZdr.Gate.Proof.KernelFrame
