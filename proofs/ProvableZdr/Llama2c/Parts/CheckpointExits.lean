import ProvableZdr.Llama2c.Launch.HeapCarry
import ProvableZdr.Llama2c.Pipe.Site

namespace ProvableZdr.Llama2c.Parts.CheckpointExits

open LinuxUserProofs.VM ProvableZdr.Llama2c.Composition

/-- Common ordinary-step budget for b24 (165), b27/b29 (336), and b25 (17197 = 16958 + 239), plus `armedCount l.initial.external` for `checkpointDiagnosticExit` / `terminalGameToFramedToCut` caller-frame expiry room. -/
def diagnosticBudget (l : Launch) (_room : HeapRoom Concrete.accounts l)
    (_words : ShutdownWords l) (_device : PipeDevice l) : Nat :=
  17197 + armedCount l.initial.external

end ProvableZdr.Llama2c.Parts.CheckpointExits
