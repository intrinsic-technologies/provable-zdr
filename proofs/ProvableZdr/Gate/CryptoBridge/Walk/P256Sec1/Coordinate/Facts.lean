import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Coordinate.Memory

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Sec1.Decompress.Convert
attribute [local instance] bodyBindings

/-- Pointers in a register or a saved stack word are relative to the original
callee entry. The scratch slot preserves the source pointer between product rows. -/
inductive Pointer where
  | relative (area : Area) (offset : Nat)
  | literal (word : BitVec 64)
  deriving DecidableEq

def Pointer.value (entry : RamState) : Pointer → BitVec 64
  | .relative a d => a.base entry + BitVec.ofNat 64 d
  | .literal word => word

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

theorem slotAway {s : RamState} {outer : ReturnBoundary} (pre : Pre s outer)
    {slot off size : Nat} {a : Area} (fits : slot+8 ≤ 168) (span : off+size ≤ a.size)
    (write : a.writes = true) (separate : a = .stack → slot+8 ≤ off ∨ off+size ≤ slot) :
    ∀ i < 8, ¬ (Component.mem (a.base s + BitVec.ofNat 64 off) size).Covers
      (Area.stack.base s + BitVec.ofNat 64 slot + BitVec.ofNat 64 i) := by
  intro i hi ⟨j,hj,equal⟩
  simp only [BitVec.add_assoc,← BitVec.ofNat_add] at equal
  cases a <;> try contradiction
  · have eq := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp equal)
    have small : slot+i < 2^64 := by omega
    change off+size ≤ 168 at span
    have tiny : off+j < 2^64 := by omega
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt tiny] at eq
    rcases separate rfl with _ | _ <;> omega
  · have stack : (Area.stack.region s).Contains
        (Area.stack.base s + BitVec.ofNat 64 (slot+i)).toNat :=
      memoryRegion_contains_add (by rw [area_stack pre.stack]; exact pre.stack.1)
        (Nat.le_refl _) (Nat.le_refl _) (by change slot+i < 168; omega)
    have output : (registerRegion s .rdi 32).Contains
        (Area.output.base s + BitVec.ofNat 64 (off+j)).toNat :=
      memoryRegion_contains_add pre.outputBounded (Nat.le_refl _) (Nat.le_refl _) (by
        change off+size ≤ 32 at span
        change off+j < 32
        omega)
    rw [area_stack pre.stack] at stack
    exact pre.separation (1 : Fin 3) 2 (by decide) _ output (equal ▸ stack)

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
