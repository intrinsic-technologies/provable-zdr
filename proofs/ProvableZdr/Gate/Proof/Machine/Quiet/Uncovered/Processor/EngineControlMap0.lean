import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineX87D9

namespace ProvableZdr.Gate.Proof.Census.KeepsCtl
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Lean Elab Command in
/-- Certify every generated arm whose control frame is independent of CPL and long mode.
The caller supplies the opcode suffixes handled by the privileged and far-transfer proofs. -/
elab "#ordinary_controls " id:ident " except " skipped:str : command => do
  let decoder ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let .defnInfo body ← getConstInfo decoder | throwError "expected a decoder definition"
  let armPrefix := decoder.toString ++ "_Opcode_"
  let specialArms := skipped.getString.splitOn " "
  let arms := body.value.getUsedConstants.filter (fun c =>
    c.toString.startsWith armPrefix && !specialArms.contains ((c.toString.drop armPrefix.length).toString))
  if arms.isEmpty then throwError "no instruction arms for {decoder}"
  for name in arms do
    liftTermElabM <| withCurrHeartbeats do
      try
        discard <| Walk.ensureKeeps name
      catch ex =>
        throwError "while certifying {name}: {ex.toMessageData}"
  logInfo m!"certified {arms.size} control frames for {decoder}"

#ordinary_controls X86.Helpers.Decode_Legacy_0 except "CF F4 FF"

end ProvableZdr.Gate.Proof.Census.KeepsCtl
