import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeCases
import ProvableZdr.Gate.Proof.Pid1Prov.MmapArguments
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census.Prov CallSetup Pid1Prov

/-- All three call sites, including cleanup, use the same literal CLOCK_MONOTONIC
from the wrapper. Lookup uses the saved entry so scheduling does not change the operand. -/
theorem nanosleepClock {h s w tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 230) :
    tid = pid1 ∧ (Engine.syscallArguments call.entry.context).arg1 = 1 := by
  have parent : tid = pid1 := by
    apply Classical.byContradiction
    intro ne
    have allowed := src.machine.childCalls.pending_number ne call
    rw [nr] at allowed
    exact (by decide : (230 : Nat) ∉ childGateNumbers ++ Llama2c.allowedNumbers) allowed
  subst tid
  refine ⟨rfl,?_⟩
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨pc,_,ret,row,_⟩ := Coverage.pid1SiteNumbers_of_ctx src.machine.pid1Ctx _ _ found phase 230 (by rw [nr]; rfl)
  have ip : (savedIssueContext call.entry).RIP.toNat = 0x400349 := by
    change (call.entry.returnPoint.rip - 2).toNat = _
    rw [ret]
    change (pc+2-2).toNat = _
    rw [BitVec.add_sub_cancel]
    exact (by decide +kernel : ∀ p ∈ Coverage.syscallRows, p.2 = 230 → p.1 = 0x400349) _ row rfl
  have facts := savedTable_of_parent inv src.extra.transfers src.prefixMachine
    (entry := call.entry) ⟨_,found,.inl phase⟩ (ip ▸ by decide)
  let rs := Wrappers.pre400349.foldl (fun rs op => op.apply rs) OperandValue.input
  exact (privconst% ProvableZdr.Gate.Proof.Pid1Prov.WriteBounds ProvableZdr.Gate.Proof.Pid1Prov.registerAt)
    (rs := rs) facts rfl ip (r := .rdi) (n := 1) rfl

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
