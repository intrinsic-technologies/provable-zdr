-- Generated from the linked ECDH RadixDigits instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.Indexed
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Registers.RadixDigits.Rows.Page000

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixDigits
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings
open InverseWalk (Address)
open scoped InverseWalk

theorem digitBlock (k : Nat) (bound : k < 32) :
    Block layout 15 (point k 0x10ba30) (point k 0x10ba62) := by
  apply Block.cons (b := point k 0x10ba33)
  · apply digitRow row10ba30 (next := 0x10ba33)
    · exact .plain _
    · intro r; rfl
    · intro r; constructor <;> exact of_decide_eq_true rfl
  apply Block.cons (b := point k 0x10ba35)
  · apply digitRow row10ba33 (next := 0x10ba35)
    · exact .plain _
    · intro r; rfl
    · intro r; constructor <;> exact of_decide_eq_true rfl
  apply Block.cons (b := point k 0x10ba39)
  · apply digitRow row10ba35 (next := 0x10ba39)
    · exact .plain _
    · intro r; rfl
    · intro r; constructor <;> exact of_decide_eq_true rfl
  apply Block.cons (b := point k 0x10ba3c)
  · apply digitRow row10ba39 (next := 0x10ba3c)
    · exact .plain _
    · intro r; rfl
    · intro r; constructor <;> exact of_decide_eq_true rfl
  apply Block.cons (b := point k 0x10ba40)
  · apply digitRow row10ba3c (next := 0x10ba40)
    · apply indexedOperand (disp := 6) bound (by decide) rfl (by decide) (by decide)
      intro r; simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,
        BitVec.add_assoc]
      change stackPtr r + ((r.regValue .rcx <<< (0 : Nat)) + 6#64) = _
      rw [BitVec.shiftLeft_zero]
    · intro r; rfl
    · intro r; constructor <;> exact of_decide_eq_true rfl
  apply Block.cons (b := point k 0x10ba43)
  · apply digitRow row10ba40 (next := 0x10ba43)
    · exact .plain _
    · intro r; rfl
    · intro r; constructor <;> exact of_decide_eq_true rfl
  apply Block.cons (b := point k 0x10ba47)
  · apply digitRow row10ba43 (next := 0x10ba47)
    · apply indexedOperand (disp := 7) bound (by decide) rfl (by decide) (by decide)
      intro r; simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,
        BitVec.add_assoc]
      change stackPtr r + ((r.regValue .rcx <<< (0 : Nat)) + 7#64) = _
      rw [BitVec.shiftLeft_zero]
    · intro r; rfl
    · intro r; constructor <;> exact of_decide_eq_true rfl
  apply Block.cons (b := point k 0x10ba4a)
  · apply digitRow row10ba47 (next := 0x10ba4a)
    · exact .plain _
    · intro r; rfl
    · intro r; constructor <;> exact of_decide_eq_true rfl
  apply Block.cons (b := point k 0x10ba4c)
  · apply digitRow row10ba4a (next := 0x10ba4c)
    · exact .plain _
    · intro r; rfl
    · intro r; constructor <;> exact of_decide_eq_true rfl
  apply Block.cons (b := point k 0x10ba50)
  · apply digitRow row10ba4c (next := 0x10ba50)
    · exact .plain _
    · intro r; rfl
    · intro r; constructor <;> exact of_decide_eq_true rfl
  apply Block.cons (b := point k 0x10ba53)
  · apply digitRow row10ba50 (next := 0x10ba53)
    · exact .plain _
    · intro r; rfl
    · intro r; constructor <;> exact of_decide_eq_true rfl
  apply Block.cons (b := point k 0x10ba57)
  · apply digitRow row10ba53 (next := 0x10ba57)
    · apply indexedOperand (disp := 7) bound (by decide) rfl (by decide) (by decide)
      intro r; simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,
        BitVec.add_assoc]
      change stackPtr r + ((r.regValue .rcx <<< (0 : Nat)) + 7#64) = _
      rw [BitVec.shiftLeft_zero]
    · intro r; rfl
    · intro r; constructor <;> exact of_decide_eq_true rfl
  apply Block.cons (b := point k 0x10ba5a)
  · apply digitRow row10ba57 (next := 0x10ba5a)
    · exact .plain _
    · intro r; rfl
    · intro r; constructor <;> exact of_decide_eq_true rfl
  apply Block.cons (b := point k 0x10ba5e)
  · apply digitRow row10ba5a (next := 0x10ba5e)
    · apply indexedOperand (disp := 8) bound (by decide) rfl (by decide) (by decide)
      intro r; simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,
        BitVec.add_assoc]
      change stackPtr r + ((r.regValue .rcx <<< (0 : Nat)) + 8#64) = _
      rw [BitVec.shiftLeft_zero]
    · intro r; rfl
    · intro r; constructor <;> exact of_decide_eq_true rfl
  apply Block.cons (b := point k 0x10ba62)
  · apply digitRow row10ba5e (next := 0x10ba62)
    · apply indexedOperand (disp := 8) bound (by decide) rfl (by decide) (by decide)
      intro r; simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,
        BitVec.add_assoc]
      change stackPtr r + ((r.regValue .rcx <<< (0 : Nat)) + 8#64) = _
      rw [BitVec.shiftLeft_zero]
    · intro r; rfl
    · intro r; constructor <;> exact of_decide_eq_true rfl
  exact .stop _

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixDigits
