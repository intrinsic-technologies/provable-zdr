import Crypto.Compat.Lift.Simulation

namespace P256.Proofs.Field.Inverse.SafeGcd
open Prelude X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

/-- The lifted program cuts off the five panic paths after their entry
addresses. The following PCs, just past their initial MOV, are outside it. -/
def panicContinuations : List Nat := [0x11167f,0x111697,0x1116af,0x111b3e,0x111b56]

def Clear (start size : Nat) : Prop :=
  ∀ a ∈ panicContinuations, a < start ∨ start + size ≤ a

instance (start size : Nat) : Decidable (Clear start size) := by unfold Clear; infer_instance

theorem Clear.byte {p n : Nat} (safe : Clear p n) {i : Nat} (hi : i < n) :
    Clear (p+i) 1 := by
  intro a ha
  specialize safe a ha
  omega

/-- The core and its four helpers lie in this part of the P-256 text. Keeping
the caller outside this map allows its return address to serve as a boundary. -/
def coreCode (text : CodeMap) : CodeMap :=
  text.filter fun x => decide (0x111000 ≤ x.1.toNat ∧ x.1.toNat < 0x113000 ∧ Clear x.1.toNat 1)

theorem mem_coreCode {x : BitVec 64 × UInt8} {text : CodeMap} :
    x ∈ coreCode text ↔ x ∈ text ∧ 0x111000 ≤ x.1.toNat ∧ x.1.toNat < 0x113000 ∧ Clear x.1.toNat 1 := by
  simp only [coreCode,List.mem_filter,decide_eq_true_eq]

theorem coreCode_slice {p : BitVec 64} {bytes : List UInt8} {text : CodeMap}
    (lo : 0x111000 ≤ p.toNat) (bound : p.toNat + bytes.length ≤ 0x113000 ∧ Clear p.toNat bytes.length)
    (inside : ∀ x ∈ codeRange p bytes, x ∈ text) :
    ∀ x ∈ codeRange p bytes, x ∈ coreCode text := by
  obtain ⟨hi,safe⟩ := bound
  intro x hx
  obtain ⟨i,short,addr⟩ := exists_of_mem_codeRange hx
  refine mem_coreCode.mpr ⟨inside x hx,?_⟩
  rw [addr,BitVec.toNat_add_of_lt,BitVec.toNat_ofNat]
  · rw [Nat.mod_eq_of_lt (by omega : i < 2^64)]
    exact ⟨by omega,by omega,safe.byte short⟩
  · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64)]
    omega

theorem outside_coreCode {text : CodeMap} {b : ReturnBoundary}
    (away : b.rip.toNat < 0x111000 ∨ 0x113000 ≤ b.rip.toNat) :
    ReturnOutside b (coreCode text) := by
  intro x hx eq
  obtain ⟨_,lo,hi,_⟩ := mem_coreCode.mp hx
  rw [eq] at lo hi
  omega

end P256.Proofs.Field.Inverse.SafeGcd
