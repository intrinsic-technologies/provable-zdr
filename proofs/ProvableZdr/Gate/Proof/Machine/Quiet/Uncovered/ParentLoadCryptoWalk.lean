import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadMarkers
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadCursor
import ProvableZdr.Gate.Contracts.Receive.LoadControl
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Chunk
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.Kept

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Chunk

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.Kept CallSetup Receive

/-- The six wrapper contracts on the prefixes leading to this creating CALL. -/
structure LoadCallsOn (h : List Edge) : Prop where
  sec1 : Crypto.AtCallOn h Crypto.sec1Op
  ecdh : Crypto.AtCallOn h Crypto.ecdhOp
  publicKey : Crypto.AtCallOn h Crypto.publicOp
  extract : Crypto.AtCallOn h Crypto.extractOp
  expand : Crypto.AtCallOn h Crypto.expandOp
  openGcm : Crypto.AtCallOn h Crypto.openOp

local macro "load_prologue" : tactic =>
  let id := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Gate.Contracts.Receive.LoadControl
    `ProvableZdr.Gate.Proof.Receive.LoadPrologueState)
  `(tactic| unfold $id:ident)

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
