import Lean
import LinuxUser.Syscalls.UserMemory
import ProvableZdr.Gate.Contracts.Attempt.Private

/-! # Unfolding tactic for `writeUserScalar` (lean-x86)

In lean-x86, `LinuxUser.Syscalls.writeUserScalar` (the scalar store behind
`writeUser32`/`writeUser64`) is private. `unfold_writeUserScalar` unfolds it through its private
name at the goal or at a given location (`at h`). Nothing here restates a definition. -/
namespace ProvableZdr.Gate.LinuxLemmas

/-- `unfold` lean-x86's now-private `writeUserScalar`, at the goal or at a location. -/
syntax (name := unfoldWriteUserScalar) "unfold_writeUserScalar" (Lean.Parser.Tactic.location)? : tactic

open Lean.Parser.Tactic in
macro_rules
  | `(tactic| unfold_writeUserScalar $[$loc:location]?) =>
    `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.UserMemory
        `LinuxUser.Syscalls.writeUserScalar)) $[$loc:location]?)

end ProvableZdr.Gate.LinuxLemmas
