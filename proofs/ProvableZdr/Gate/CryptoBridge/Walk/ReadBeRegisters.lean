import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

private abbrev allFlags : StatusFlag → Prop := fun _ => True
private abbrev noFlags : StatusFlag → Prop := fun _ => False

theorem readBeCapacityRows : RegisterEffect.Sequence table 6 0x11909a GuardOp.live 0x1190ab GuardOp.live := by
  apply RegisterEffect.Sequence.cons (target := 0x11909e) (after := GuardOp.live) (action := .write allFlags)
    (by check_register_row) (fun _ _ => trivial)
  apply RegisterEffect.Sequence.cons (target := 0x1190a1) (after := GuardOp.live) (action := .keep)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x1190a3) (after := GuardOp.live) (action := .keep)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x1190a6) (after := noFlags) (action := .write noFlags)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x1190a8) (after := noFlags) (action := .keep)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x1190ab) (after := GuardOp.live) (action := .write allFlags)
    (by check_register_row) (fun _ _ => trivial)
  exact .stop

theorem readBeSizeRows : RegisterEffect.Sequence table 8 0x1190b9 GuardOp.live 0x1190d4 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (target := 0x1190bc) (after := GuardOp.live) (action := .keep)
    (by check_register_row) (fun _ f => f)
  apply RegisterEffect.Sequence.cons (target := 0x1190bf) (after := noFlags) (action := .write noFlags)
    (by check_register_row) (fun _ f => f)
  apply RegisterEffect.Sequence.cons (target := 0x1190c2) (after := noFlags) (action := .keep)
    (by check_register_row) (fun _ f => f)
  apply RegisterEffect.Sequence.cons (target := 0x1190c6) (after := noFlags) (action := .write noFlags)
    (by check_register_row) (fun _ f => f)
  apply RegisterEffect.Sequence.cons (target := 0x1190ca) (after := GuardOp.live) (action := .write allFlags)
    (by check_register_row) (fun _ _ => trivial)
  apply RegisterEffect.Sequence.cons (target := 0x1190ce) (after := noFlags) (action := .write noFlags)
    (by check_register_row) (fun _ f => f)
  apply RegisterEffect.Sequence.cons (target := 0x1190d1) (after := GuardOp.live) (action := .write allFlags)
    (by check_register_row) (fun _ _ => trivial)
  apply RegisterEffect.Sequence.cons (target := 0x1190d4) (after := GuardOp.live) (action := .write allFlags)
    (by check_register_row) (fun _ _ => trivial)
  exact .stop

end ProvableZdr.Gate.CryptoBridge.P256Body
