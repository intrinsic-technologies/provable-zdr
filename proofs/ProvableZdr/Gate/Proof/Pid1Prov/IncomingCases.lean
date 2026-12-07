import ProvableZdr.Gate.Census.Prov.WrapperSteps
import ProvableZdr.Gate.Census.Prov.SessionSteps
import ProvableZdr.Gate.Census.Prov.DrawSteps
import ProvableZdr.Gate.Census.Prov.RegionSteps
import ProvableZdr.Gate.Proof.Pid1Prov.CleanupReturn
import ProvableZdr.Gate.Proof.Pid1Prov.EncoderReturn
import ProvableZdr.Gate.Proof.Pid1Prov.MemcpyReturn
import ProvableZdr.Gate.Proof.Pid1Prov.MemsetReturn
import ProvableZdr.Gate.Proof.Pid1Prov.PointerTransfer
import ProvableZdr.Gate.Proof.Pid1Prov.ReadReturn
import ProvableZdr.Gate.Proof.Pid1Prov.SessionSpillTable
import ProvableZdr.Gate.Proof.Pid1Prov.SessionWrapperReturn

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census.Prov

/-- Dispatch using the two PCs alone. This includes cases where the target row accepts every input. -/
def ordinaryCase (a b : Nat) : Bool :=
  !needsSource b || wrapperInstructions.contains a || sessionBlock.contains a ||
  firstDrawSites.contains a || a == 0x401450 ||
  (retryBody.contains a && !drawCalls.contains a && retryBody.contains b && b != 0x401453) ||
  ((sessionIngress.contains a || a == 0x403761) && !sessionCalls.contains a && sessionIngress.contains b) ||
  ((spillLive.contains a || a == 0x403920) && spillLive.contains b) ||
  (a == 0x405cf9 && sessionIngress.contains b) || knownPointerPair a b || childWrapperEntries.contains b

/-- Additional cases justified by a measured RET and its saved continuation. -/
def returnCase (a b : Nat) : Bool :=
  (a == 0x400157 && b == 0x401458) || sessionWrapperReturnPairs.contains (a,b) ||
  b == 0x405734 || retryMemcpyContinuations.contains (BitVec.ofNat 64 b) ||
  (a == 0x4000d0 && phaseReadContinuations.contains b) || (a == 0x400297 && b == 0x4039a1) ||
  (a == 0x400509 && cleanupContinuations.contains b) ||
  (a == 0x406714 && memsetContinuations.contains (BitVec.ofNat 64 b)) ||
  (a == 0x40681e && encoderCopyContinuations.contains (BitVec.ofNat 64 b))

/-- Classification of the actual successor, including the saved word on a matched return. -/
def IncomingCases (s : KernelState) : Prop :=
  ∀ {i u es}, Control.selected s → s.RIP ∉ CallSetup.syscallPCs → ReleasePC.reached s.RIP.toNat = true →
    Engine.step P s (.run i) = .next u es →
      ordinaryCase s.RIP.toNat u.RIP.toNat = true ∨
        (Pid1Phase.RetSuccessor s ∧ X86Proofs.stackTop s = u.RIP ∧ returnCase s.RIP.toNat u.RIP.toNat = true)

def retOpcode (a : Nat) : Bool :=
  decide (0x400000 ≤ a ∧ a < 0x407000 ∧ Qemu.image.byte (0x23000 + (a - 0x400000)) = 0xc3)

theorem retOpcode_iff {s : KernelState} : retOpcode s.RIP.toNat = true ↔ Pid1Phase.RetSuccessor s := by
  simp [retOpcode,Pid1Phase.RetSuccessor]

/-- The source proof also excludes a reached PC pair outside all measured ordinary
and return cases. Its exclusion uses the selected switch index and the live caller. -/
def outsideCases (a b : Nat) : Bool :=
  ReleasePC.reached a && !ordinaryCase a b && !(retOpcode a && returnCase a b)

def pointerTransferPair (a b : Nat) : Bool := knownPointerPair a b || outsideCases a b

end ProvableZdr.Gate.Proof.Pid1Prov
