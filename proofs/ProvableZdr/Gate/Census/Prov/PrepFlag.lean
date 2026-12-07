import ProvableZdr.Gate.Census.Prov.QuietPath
import ProvableZdr.Gate.Contracts.Receive.LoadSlot
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepBody
import ProvableZdr.Gate.Census.Rows.F4011a0P06
import ProvableZdr.Gate.Census.Rows.F4011a0P08

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup X86 X86Proofs X86.UserProcess
open Receive F4011a0P06 F4011a0P08

private def flagPath (write : Bool) : InstructionPath := ⟨fun j => BitVec.ofNat 64
  ((if write then [0x4033e4,0x4033e7,0x4033e9] else [0x402c1b,0x402c1e,0x402c21] : List Nat).getD j 0),2⟩

/-- Both the first pipe error and the write error enter their conditional branches
with the preparation error byte set. The intervening test changes only flags. -/
theorem preparationFlag_at_errorBranch (write : Bool) {h s w} (inv : Invariant installed h s w)
    (past : PriorTransfers h) (branch : parentAt s (if write then 0x4033e9 else 0x402c21)) :
    (s.regValue .r13).extractLsb' 0 8 = 1 := by
  have target : parentAt s ((flagPath write).pc 2) := by cases write <;> exact branch
  have found : Solo pid1 s ∧ (s.regValue .r13).extractLsb' 0 8 = 1 := by
    apply quietField_of_arrivals (b := flagPath write) PriorTransfers
      (fun {h e} old {pre x tail} split => old (pre := pre) (post := tail ++ [e]) (by simp [split]))
      (fun old reached => old.noExceptional reached (by cases write <;> unfold ProtectedInterior <;> decide +kernel)
        (by cases write <;> decide +kernel)) (by cases write <;> decide +kernel)
      (fun prior sel pc => dispatcher_solo prior.endpoint sel (by rw [pc]; cases write <;> decide +kernel))
      (fun _ _ t => (t.regValue .r13).extractLsb' 0 8 = 1)
      (fun {j pre} e view _ _ prev => by rw [register_view view]; exact prev) _ past inv (k := 2) (by decide) (by change 2 ≤ 2; decide) target
    intro j pre t v i u es before on pc prev ran _
    have bound : j.val < 2 := j.isLt
    by_cases first : j.val = 0
    · rw [first] at pc
      cases write
      · obtain ⟨eff,_,external⟩ := row402c1b.step before.endpoint.refined.machine on pc ran
        refine ⟨by unfold KernelTables; rw [external],?_⟩
        have value : u.regValue .r13 = mergeGPR 8 1 (t.regValue .r13) := eff.writes
        rw [value]; exact setWidth_mergeGPR8 _ _
      · obtain ⟨eff,_,external⟩ := row4033e4.step before.endpoint.refined.machine on pc ran
        refine ⟨by unfold KernelTables; rw [external],?_⟩
        have value : u.regValue .r13 = mergeGPR 8 1 (t.regValue .r13) := eff.writes
        rw [value]; exact setWidth_mergeGPR8 _ _
    · have second : j.val = 1 := by omega
      have was := prev (by omega)
      rw [second] at pc
      cases write
      · obtain ⟨eff,_,external⟩ := row402c1e.step before.endpoint.refined.machine on pc ran
        have reg : u.regValue .r13 = t.regValue .r13 := eff.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
        exact ⟨by unfold KernelTables; rw [external],reg ▸ was⟩
      · obtain ⟨eff,_,external⟩ := row4033e7.step before.endpoint.refined.machine on pc ran
        have reg : u.regValue .r13 = t.regValue .r13 := eff.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
        exact ⟨by unfold KernelTables; rw [external],reg ▸ was⟩
  exact found.2

end ProvableZdr.Gate.Proof.Census.Prov
