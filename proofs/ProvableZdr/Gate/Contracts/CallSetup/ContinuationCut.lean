import ProvableZdr.Gate.Contracts.CallSetup.CallOrigins
import ProvableZdr.Gate.Contracts.CallSetup.BlockSites
import ProvableZdr.Gate.Contracts.CallSetup.RetStep

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

private def rowReturns (row : GateCallSite) : Bool :=
  savedContinuation (BitVec.add (n := 64) row.pc (BitVec.ofNat 64 row.form.length)).toNat

set_option maxRecDepth 8192 in
private theorem returns_checked : gateCallSites.all rowReturns = true := by decide +kernel

/-- Every outstanding frame, at any depth, has one of the saved continuation
PCs computed from the measured release. This only uses the pushing CALL. -/
theorem live_frame_continuation {h f} (member : f ∈ callStack h) :
    savedContinuation f.continuation.toNat = true := by
  obtain ⟨_,_,_,_,_,size⟩ := callStack_origin member
  obtain ⟨row,listed,pc,len⟩ := gateCallSite_of_length size
  have yes := List.all_eq_true.mp returns_checked row listed
  simpa only [CallFrame.continuation,pc,←len,rowReturns] using yes

end ProvableZdr.Gate.Proof.CallSetup
