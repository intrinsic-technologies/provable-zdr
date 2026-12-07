import Hkdf.Proofs.Common.CallFrame.Push
import Hkdf.Proofs.ExpandFromPrk.LengthBranch
import Hkdf.Proofs.Common.ExtractCaller
import Hkdf.Proofs.Standard.Memory
import ProvableZdr.Gate.Proof.Crypto.Operation
import ProvableZdr.Gate.CryptoBridge.BodyRule

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows

open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge
open Hkdf.Spec.Program Hkdf.Proofs.Common Hkdf.Proofs.Common.ExtractCaller
attribute [local instance] bodyBindings

/-- The machine is ready and loaded at the exact raw tick of each spill. -/
theorem extractSpillState {initial : RamState} {args : ExtractArgs}
    (machine : MachineReady initial) (valid : extractOp.valid initial args)
    {site : _root_.Crypto.StoreOrigin} (member : site ∈ Spill.standardSpills) :
    _root_.Crypto.RawPrefix (returnBoundary initial) initial (7 + site.tick) (fun s =>
      s.RIP = site.pc ∧ s.regValue site.base = stackPtr initial - 520 ∧ ReadyToStep s ∧ ProgramLoaded s) := by
  obtain ⟨p, call⟩ := valid
  let ctx : Hkdf.Proofs.Standard.Context initial _ _ := ⟨machine.1, machine.2, call⟩
  obtain ⟨s, prefixRun, _, running, ip, sp, _, _⟩ := standard_prologue ctx
  have outside := (Hkdf.Proofs.Standard.returnBoundary_valid ctx).2.2
  apply (((Spill.standardWithStates call running outside sp ip).1 site member).prepend prefixRun).map
  intro t seen
  exact ⟨seen.1, seen.2.1, Machine.supportedMachine_readyToStep seen.2.2.machine, seen.2.2.loaded⟩

/-- The block-relative tick of every extract spill, counted from the measured CALL. -/
theorem extractSpillPrefix {initial : RamState} {args : ExtractArgs}
    (machine : MachineReady initial) (valid : extractOp.valid initial args)
    {site : _root_.Crypto.StoreOrigin} (member : site ∈ Spill.standardSpills) :
    _root_.Crypto.RawPrefix (returnBoundary initial) initial (7 + site.tick) (fun s =>
      s.RIP = site.pc ∧ s.regValue site.base = stackPtr initial - 520) := by
  exact (extractSpillState machine valid member).map (fun _ h => ⟨h.1,h.2.1⟩)

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
