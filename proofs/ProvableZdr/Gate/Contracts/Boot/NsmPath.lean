import ProvableZdr.Gate.Contracts.Boot.NsmOpen
import X86Proofs.Lift.Literal

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
local macro "searchDir" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.searchableDirectory))
local macro "walkDir" : tactic => do
  let walk := Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.walk)
  return ← `(tactic| unfold $walk)

private theorem known {d : Directory} {name : List UInt8} {id : Nat}
    (encoded : (d.entries.get? name).bind (fun | .known i => some i | _ => none) = some id) :
    d.entries.get? name = some (.known id) := by
  cases hit : d.entries.get? name with
  | none => rw [hit] at encoded; contradiction
  | some e => rw [hit] at encoded; cases e <;> simp_all

end ProvableZdr.Gate.Proof.Boot
