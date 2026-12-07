import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Memory

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field.Inverse
attribute [local instance] bodyBindings

/-- Pointers in a register or a saved stack word are relative to the original
callee entry. CALL also saves an absolute return address. -/
inductive Pointer where
  | relative (area : Area) (offset : Nat)
  | literal (value : BitVec 64)
  deriving DecidableEq

def Pointer.value (entry : RamState) : Pointer → BitVec 64
  | .relative a d => a.base entry + BitVec.ofNat 64 d
  | .literal x => x

inductive Place where
  | reg (index : BitVec 5)
  | slot (offset : Nat)
  deriving DecidableEq

def Place.read (entry current : RamState) : Place → BitVec 64
  | .reg n => current.GPR[gprIndex n]
  | .slot d => memLoad current.external (Area.stack.base entry + BitVec.ofNat 64 d) 64

abbrev Facts := List (Place × Pointer)
def Facts.Hold (facts : Facts) (entry current : RamState) : Prop :=
  ∀ f ∈ facts, f.1.read entry current = f.2.value entry

def initialFacts : Facts :=
  [(.reg 4,.relative .stack 704),(.reg 7,.relative .output 0),(.reg 6,.relative .input 0),
   (.reg 2,.relative .modulus 0),(.reg 8,.relative .adjuster 0),(.slot 704,.literal 0x11411e)]

theorem initialFacts_hold {s : RamState} (word : (returnBoundary s).rip = 0x11411e) : initialFacts.Hold s s := by
  intro f member
  simp only [initialFacts,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (BitVec.sub_add_cancel (stackPtr s) 704).symm
  · exact (BitVec.add_zero (s.regValue .rdi)).symm
  · exact (BitVec.add_zero (s.regValue .rsi)).symm
  · exact (BitVec.add_zero (s.regValue .rdx)).symm
  · exact (BitVec.add_zero (s.regValue .r8)).symm
  · change memLoad s.external (stackPtr s-704+704) 64 = 0x11411e
    rw [BitVec.sub_add_cancel]
    exact word

theorem keepReg {eff : Effect} {r t entry : RamState} (held : eff.Holds r t) {index : BitVec 5}
    (kept : .reg index ∉ eff.components) :
    (Place.reg index).read entry t = (Place.reg index).read entry r :=
  held.agrees.agree (.reg index) kept rfl

theorem keepSlot {eff : Effect} {r t entry : RamState} (held : eff.Holds r t) {offset : Nat}
    (outside : ∀ i < 8, ∀ c ∈ eff.components, ¬ c.Covers
      (Area.stack.base entry + BitVec.ofNat 64 offset + BitVec.ofNat 64 i)) :
    (Place.slot offset).read entry t = (Place.slot offset).read entry r := by
  apply memLoad_congr
  intro i hi
  apply congrArg (fun x : Option UInt8 => x.getD 0)
  exact held.agrees.memory _ (outside i hi)

theorem slotAway {s : RamState} {outer : ReturnBoundary} (pre : SafeGcdPre s outer)
    {slot off size : Nat} {a : Area} (fits : slot+8 ≤ 712) (span : off+size ≤ a.size)
    (write : a.writes = true) (separate : a = .stack → slot+8 ≤ off ∨ off+size ≤ slot) :
    ∀ i < 8, ¬ (Component.mem (a.base s + BitVec.ofNat 64 off) size).Covers
      (Area.stack.base s + BitVec.ofNat 64 slot + BitVec.ofNat 64 i) := by
  intro i hi ⟨j,hj,equal⟩
  simp only [BitVec.add_assoc,← BitVec.ofNat_add] at equal
  cases a <;> try contradiction
  · have eq := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp equal)
    have small : slot+i < 2^64 := by omega
    change off+size ≤ 712 at span
    have tiny : off+j < 2^64 := by omega
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt tiny] at eq
    rcases separate rfl with _ | _ <;> omega
  · have stack : (Area.stack.region s).Contains
        (Area.stack.base s + BitVec.ofNat 64 (slot+i)).toNat :=
      memoryRegion_contains_add (by rw [area_stack pre.stack]; exact pre.stack.1)
        (Nat.le_refl _) (Nat.le_refl _) (by change slot+i < 712; omega)
    have output : (registerRegion s .rdi 40).Contains
        (Area.output.base s + BitVec.ofNat 64 (off+j)).toNat :=
      memoryRegion_contains_add pre.outputBounded (Nat.le_refl _) (Nat.le_refl _) (by
        change off+size ≤ 40 at span
        change off+j < 40
        omega)
    rw [area_stack pre.stack] at stack
    exact pre.separation (1 : Fin 3) 2 (by decide) _ output (equal ▸ stack)

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
