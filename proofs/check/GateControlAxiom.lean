import ProvableZdr.Spec.Gate.Statements

/-!
# Control: a gate solution that rests on an added axiom (check-statements.sh)

Both gate statements, "proved" from one axiom that asserts them. The statements match the
challenge's, so only the axiom check can reject it: the comparator must report the axiom as not
permitted. Never imported by the package; copied into the workspace for the control only.
-/

axiom ProvableZdr.GateControl.statements : ProvableZdr.Spec.Gate.zdr ∧ ProvableZdr.Spec.Gate.faithful

theorem ProvableZdr.Gate.Proof.ZdrInstance.zdr : ProvableZdr.Spec.Gate.zdr :=
  ProvableZdr.GateControl.statements.1
theorem ProvableZdr.Gate.Proof.FaithfulInstance.faithful : ProvableZdr.Spec.Gate.faithful :=
  ProvableZdr.GateControl.statements.2
