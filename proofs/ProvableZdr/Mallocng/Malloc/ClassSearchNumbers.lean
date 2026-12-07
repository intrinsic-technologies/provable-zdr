import ProvableZdr.Mallocng.Malloc.ClassBits

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img

def classBase (u : Nat) : Nat := 4 * (u+1).log2 - 4

def classTrial (u : Nat) : Nat :=
  let b := classBase u
  if sizeClass (b+1) < u+1 then b+2 else b

def classBaseWord (u : Nat) : BitVec 32 := (BitVec.ofNat 64 (u+1).log2 <<< 2 - 4).setWidth 32

def classWord (k : Nat) : BitVec 64 := (BitVec.ofNat 16 (sizeClass k)).setWidth 64

def classTrialWord (u : Nat) : BitVec 32 :=
  if (cmpSpec (classWord (classBase u+1)) (BitVec.ofNat 64 (u+1))).CF then
    ((classBaseWord u).setWidth 64 + 2).setWidth 32 else classBaseWord u

def classCarry (k u : Nat) : Bool := (cmpSpec (classWord k) (BitVec.ofNat 64 (u+1))).CF

private theorem tableCF (i u : Nat) (hi : u < 8191) :
    classCarry i u = decide (sizeClass i < u+1) := by
  have b := GetMeta.sizeClass_le i
  simp only [classCarry, classWord, Refine.cmpSpec_CF, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : sizeClass i < 2^16), Nat.mod_eq_of_lt (by omega : sizeClass i < 2^64),
    Nat.mod_eq_of_lt (by omega : u+1 < 2^64)]

/-- Both signed table indices are nonnegative and below 48 on the medium
branch. The last unsigned carry selects the next class exactly when needed. -/
theorem classIndices (u : Nat) (lo : 10 ≤ u) (hi : u < 8191) :
    classBase u + 1 < 48 ∧ classTrial u < 47 ∧
    cbwSpec 64 (((classBaseWord u).setWidth 64 + 1).setWidth 32) <<< 1 =
      BitVec.ofNat 64 (2 * (classBase u + 1)) ∧
    (classTrialWord u).signExtend 64 <<< 1 = BitVec.ofNat 64 (2 * classTrial u) ∧
    (classTrialWord u).signExtend 64 = BitVec.ofNat 64 (classTrial u) ∧
    (classTrialWord u).setWidth 64 = BitVec.ofNat 64 (classTrial u) ∧
    AllocSlot.parentClass u = (if classCarry (classTrial u) u then classTrial u+1 else classTrial u) := by
  let k := (u+1).log2
  have low : 3 ≤ k := (Nat.le_log2 (by omega : u+1≠0)).2 (by omega)
  have high : k < 13 := (Nat.log2_lt (by omega : u+1≠0)).2 (by omega)
  have indices := (show ∀ j, j < 13 → 3 ≤ j →
      let n := 4*j-4
      let b := (BitVec.ofNat 64 j <<< 2 - 4).setWidth 32
      let t := (b.setWidth 64+2).setWidth 32
      n+1 < 48 ∧ n+2 < 47 ∧
      cbwSpec 64 ((b.setWidth 64+1).setWidth 32) <<< 1 = BitVec.ofNat 64 (2*(n+1)) ∧
      (b.signExtend 64 <<< 1 = BitVec.ofNat 64 (2*n) ∧ b.signExtend 64 = BitVec.ofNat 64 n ∧ b.setWidth 64 = BitVec.ofNat 64 n) ∧
      (t.signExtend 64 <<< 1 = BitVec.ofNat 64 (2*(n+2)) ∧ t.signExtend 64 = BitVec.ofNat 64 (n+2) ∧ t.setWidth 64 = BitVec.ofNat 64 (n+2)) by decide +kernel) k high low
  have parent : AllocSlot.parentClass u = (if classCarry (classTrial u) u then classTrial u+1 else classTrial u) := by
    rw [tableCF _ _ hi, AllocSlot.parentClass, ite_eq_right (by omega : ¬u < 10)]
    by_cases test : sizeClass (classTrial u) < u+1
    · change (if sizeClass (classTrial u) < u+1 then _ else _) = _
      rw [ite_eq_left test, decide_eq_true test]; rfl
    · change (if sizeClass (classTrial u) < u+1 then _ else _) = _
      rw [ite_eq_right test, decide_eq_false test]; rfl
  have test := tableCF (classBase u+1) u hi
  unfold classCarry at test
  by_cases raised : sizeClass (classBase u+1) < u+1
  · rw [decide_eq_true raised] at test
    refine ⟨indices.1, ?_, indices.2.2.1, ?_, ?_, ?_, parent⟩
    all_goals simp only [classTrialWord, classTrial, test, raised, ↓reduceIte]
    · exact indices.2.1
    · exact indices.2.2.2.2.1
    · exact indices.2.2.2.2.2.1
    · exact indices.2.2.2.2.2.2
  · rw [decide_eq_false raised] at test
    refine ⟨indices.1, ?_, indices.2.2.1, ?_, ?_, ?_, parent⟩
    all_goals simp only [classTrialWord, classTrial, test, raised, Bool.false_eq_true, ↓reduceIte]
    · change 4*k-4 < 47; omega
    · exact indices.2.2.2.1.1
    · exact indices.2.2.2.1.2.1
    · exact indices.2.2.2.1.2.2

end ProvableZdr.Mallocng.Malloc
