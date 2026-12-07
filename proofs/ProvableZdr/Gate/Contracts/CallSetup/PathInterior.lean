import ProvableZdr.Gate.Contracts.CallSetup.DirectTargetMap
import ProvableZdr.Gate.Contracts.CallSetup.FallthroughHistory

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs

/-- Nearest measured instruction start within x86's maximum instruction
length before a target PC. -/
def previousStart (target : Nat) : Option Nat :=
  (List.range 15).findSome? fun n =>
    let pc := target - (n+1)
    if ReleasePC.reached pc then some pc else none

/-- Static conditions for the generic incoming-edge proof. The predecessor
is the expected measured instruction and the target is absent from the
release's direct, indirect, syscall and CALL continuation tables. -/
def pathInteriorClear (previous target : Nat) : Bool :=
  0x400000 < target && target < 0x407000 && previousStart target == some previous &&
    !markedBranchTarget target && !indirectTargets.contains target && !savedContinuation target &&
    !(ReleasePC.cryptoCalls.any fun row => row.2.2 == target)

def ProtectedInterior (p : InstructionPath) : Prop :=
  ∀ j : Fin p.steps, pathInteriorClear (p.pc j.val).toNat (p.pc (j.val+1)).toNat = true

/-- Raw NSM header construction through the direct CALL to ioctl. Its path
is definitionally equal to the attestation consumer's ioctlCallerSpan.path. -/
noncomputable def ioctlCallBlock : BlockSpan :=
  ⟨⟨Img.Fn.f_4011a0.fn,Img.place_f_4011a0⟩,90,0,8,by decide +kernel⟩

/-- Each protected PC is strictly inside the measured gate text. -/
theorem ProtectedInterior.atPC {p : InstructionPath} (safe : ProtectedInterior p) (j : Fin p.steps) :
    let t := (p.pc (j.val+1)).toNat
    0x400000 < t ∧ t < 0x407000 ∧ previousStart t = some (p.pc j.val).toNat ∧
      markedBranchTarget t = false ∧ t ∉ indirectTargets ∧ savedContinuation t = false ∧
      (∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ t) := by
  simpa [pathInteriorClear,Bool.and_eq_true,List.any_eq_true,and_assoc] using safe j

set_option maxRecDepth 8192 in
theorem ioctl_caller_protected : ProtectedInterior ioctlCallBlock.path := by
  unfold ProtectedInterior
  decide +kernel

end ProvableZdr.Gate.Proof.CallSetup
