import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs

private def agreesWithText (r : GateCallSite) : Bool :=
  match r.form with
  | .relative d => relativeBranchAt r.pc.toNat == some (branchTarget r.pc 5 (d.signExtend 64))
  | _ => true

set_option maxRecDepth 8192 in
private theorem checked : gateCallSites.all agreesWithText = true := by decide +kernel

/-- Every accepted E8 CALL lands at its encoded destination, including
external crypto entry points. In-gate targets also satisfy relative_branch_marked. -/
theorem direct_call_target {h s u i es target} (m : Control.MachineControl h s)
    (active : Control.selected s) (direct : gateCallLength s.RIP.toNat = some 5)
    (run : Engine.step P s (.run i) = .next u es) (arrived : parentAt u target) :
    0x400000 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x407000 ∧ relativeBranchAt s.RIP.toNat = some target := by
  obtain ⟨row,listed,ip,length⟩ := gateCallSite_of_length direct
  obtain ⟨rip,_,_,tables,_⟩ := row.enter m active ip run
  have current := tables.project KernelData.current (fun _ _ => rfl)
  have task := tables.project (fun k => k.task? pid1) (fun _ _ => rfl)
  have sel : Control.selected u := ⟨current.trans active.1,task ▸ active.2⟩
  obtain ⟨ctx,found,pc⟩ := arrived
  cases Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans found)
  change u.RIP = target at pc
  have known := List.all_eq_true.mp checked row listed
  cases form : row.form with
  | relative d =>
    have raw : relativeBranchAt row.pc.toNat = some (branchTarget row.pc 5 (d.signExtend 64)) := by
      simpa only [agreesWithText,form,beq_iff_eq] using known
    have dest : target = branchTarget row.pc 5 (d.signExtend 64) := by
      simpa only [form,CallForm.target] using pc.symm.trans rip
    exact ⟨ip ▸ row.control.1,ip ▸ row.control.2.1,by rw [ip,dest]; exact raw⟩
  | throughRip d => simp [form,CallForm.length] at length
  | throughR12 => simp [form,CallForm.length] at length

end ProvableZdr.Gate.Proof.CallSetup
