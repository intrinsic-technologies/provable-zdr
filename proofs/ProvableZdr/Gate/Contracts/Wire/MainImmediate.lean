import ProvableZdr.Gate.Contracts.Wire.MainLoads

namespace ProvableZdr.Gate.Proof.GateCase
open LinuxUser

/-- Execute the EAX limit load, including the framed guard of the following ECX load. -/
theorem limit_load_run {h s w} (inv : Invariant installed h s w) (history : h ≠ [])
    (active : gateUser s) (pc : s.RIP = 0x400c54) (i : StepInputs) : Quiet h s w (.run i) :=
  main_load_run .at400c54 inv history active pc i

end ProvableZdr.Gate.Proof.GateCase
