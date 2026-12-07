import Lean
import ProvableZdr.Gate.Census.KeepsCoreStep

namespace ProvableZdr.Gate.Proof.Census.LiveCryptoDF

open ProvableZdr.Gate.Proof.Census.KeepsCore.Step
open ProvableZdr.Gate.CryptoBridge

def checkStrictSite (im : Text) (offset : Nat) : Bool :=
  let n := (im.lengths.getD offset).toNat
  n == 0 || (n ≤ 15 && offset + n ≤ im.lengths.size && strictEligible (im.bytes offset n))

def CheckedSlice (test : Nat → Bool) (width start : Nat) : Nat → Prop
  | 0 => True
  | n + 1 => CheckedSlice test width start n ∧ checkRange test ((start + n) * width) width = true

theorem CheckedSlice.atOffset {test width start count}
    (h : CheckedSlice test width start count) :
    ∀ i, start * width ≤ i → i < (start + count) * width → test i = true := by
  induction count with
  | zero => intro i hlo hhi; rw [Nat.add_zero] at hhi; omega
  | succ n ih =>
    intro i hlo hhi
    by_cases earlier : i < (start + n) * width
    · exact ih h.1 i hlo earlier
    · have hge : (start + n) * width ≤ i := Nat.le_of_not_gt earlier
      have hlt : i - (start + n) * width < width := by
        rw [Nat.add_succ, Nat.succ_mul] at hhi
        omega
      have result := of_checkRange h.2 (i - (start + n) * width) hlt
      rwa [Nat.add_sub_of_le hge] at result

theorem strictEligible_of_check {im : Text} {pc : Nat} {bytes : List UInt8}
    (site : im.Site pc bytes)
    (htest : ∀ i < im.lengths.size, checkStrictSite im i = true) :
    strictEligible bytes = true ∧ bytes.length ≠ 0 ∧ bytes.length ≤ 15 := by
  obtain ⟨i, hi, _, positive, rfl⟩ := site
  have tested := htest i hi
  dsimp only [checkStrictSite] at tested
  have hne0 : ((im.lengths.getD i).toNat == 0) = false := beq_false_of_ne positive
  rw [hne0, Bool.false_or] at tested
  simp only [Bool.and_eq_true, decide_eq_true_eq] at tested
  have hlen : (im.bytes i (im.lengths.getD i).toNat).length = (im.lengths.getD i).toNat := by
    simp [Text.bytes, Prelude.Bytes.Chunked.toListFrom]
  exact ⟨tested.2, by omega, by omega⟩

open Lean Elab Command in
elab "verify_strict_slice " image:ident width:num start:num count:num " as " result:ident : command => do
  let mut previous := mkIdent (result.getId.appendAfter "_zero")
  elabCommand (← `(private theorem $previous :
      CheckedSlice (checkStrictSite $image) $width $start 0 := True.intro))
  for i in [:count.getNat] do
    let n := Syntax.mkNumLit (toString (i + 1))
    let next := mkIdent (result.getId.appendAfter s!"_{i+1}")
    elabCommand (← `(private theorem $next : CheckedSlice (checkStrictSite $image) $width $start $n :=
        ⟨$previous, by decide +kernel⟩))
    previous := next
  elabCommand (← `(theorem $result :
      CheckedSlice (checkStrictSite $image) $width $start $count := $previous))

end ProvableZdr.Gate.Proof.Census.LiveCryptoDF
