import ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.ConfigCalls
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.CryptoApart

/-! # PID 1's call buffers miss CONFIG

The bounds are in `KillSrc/ConfigCalls.lean`, which does not import the history induction. This
module keeps `configCallMisses`, the call obligations of the original row engine, with the source
facts read through `Invariant.sourceFacts`. Premise: `SlotCalls.OutputSpill` (explicit
hypothesis). -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation.ConfigCalls
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUser.Syscalls LinuxUserProofs X86Proofs CallSetup
open Census Census.Prov Pid1Prov
open Sub.Kept
open Sub.Kept.SlotCalls (IoctlRbx OutputSpill Operands toNat_add_of callerRsp callerRspAt)

/-- Every call of a kept row whose bytes lie inside CONFIG misses them. -/
theorem configCallMisses (spill : OutputSpill) {r : Row} (sub : InConfig r.Q) :
    ∀ p ∈ r.live, CallMisses r p := fun _ _ =>
  { pending := fun inv _ call _ =>
      CallsCarrier.pendingCall_q (issueBounds sub spill) inv inv.sourceFacts call
    blocked := fun inv _ _ _ _ found phase _ =>
      CallsCarrier.blocked_q (issueBounds sub spill) inv inv.sourceFacts found phase
    crypto := fun inv parts call _ a q =>
      cfgCrypto_of sub Sub.Pid1Stack.cryptoOutputRegisters inv parts (past_of_inv inv) call a q }

end ProvableZdr.Gate.Proof.Sub.ExecIsolation.ConfigCalls
