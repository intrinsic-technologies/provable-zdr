import ProvableZdr.Spec.Gate.Session

/-! # The chunk bytes a session has asked PID 1 to store

These definitions depend on the session specification only, so that the parse relation
(`Contracts.Reply`) and the file history (`Proof.Files`) can both state facts about them. -/

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate

/-- The chunk plaintexts of the session's `writeModel` actions, oldest first. -/
def writtenChunks (s : Session) : List ByteArray :=
  s.actions.toList.filterMap fun
    | .writeModel _ bytes _ => some bytes
    | _ => none

/-- All chunk bytes the session has asked PID 1 to store. -/
def modelBytes (s : Session) : List UInt8 := (writtenChunks s).flatMap (·.toList)

end ProvableZdr.Gate.Proof.Files
