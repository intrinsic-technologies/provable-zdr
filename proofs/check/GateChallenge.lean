import ProvableZdr.Spec.Gate.Statements

/-!
# Challenge for the gate: the two gate statements

The comparator's challenge for check-statements.sh.
It imports only `ProvableZdr.Spec.Gate.Statements` (the root `ProvableZdr.Spec` does not import
`Spec.Gate`): no proof module and no generated file. Each theorem below has the name of the proving
theorem and, as its type, the gate statement constant itself, proved by `sorry`. `lake comparator`
checks that the solution's theorem of the same name has exactly this type over the same constants,
that its proof uses only the permitted axioms (check/gate-comparator.json), and that the kernels
accept the solution's export.

check-statements.sh copies this file to `proofs/ProvableZdr/GateChallenge.lean` in the
workspace it checks, and deletes it afterwards.
-/

theorem ProvableZdr.Gate.Proof.ZdrInstance.zdr : ProvableZdr.Spec.Gate.zdr := sorry
theorem ProvableZdr.Gate.Proof.FaithfulInstance.faithful : ProvableZdr.Spec.Gate.faithful := sorry
