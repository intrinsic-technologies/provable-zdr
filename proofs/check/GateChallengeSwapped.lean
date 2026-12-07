import ProvableZdr.Spec.Gate.Statements

/-!
# Control: a wrong gate challenge (check-statements.sh)

check/GateChallenge.lean with the two statements swapped: `zdr` is asked to prove the
faithfulness statement and `faithful` the zero-data-retention statement. The comparator must reject
the real solution against it, so that its acceptance of the real challenge is not vacuous.
-/

theorem ProvableZdr.Gate.Proof.ZdrInstance.zdr : ProvableZdr.Spec.Gate.faithful := sorry
theorem ProvableZdr.Gate.Proof.FaithfulInstance.faithful : ProvableZdr.Spec.Gate.zdr := sorry
