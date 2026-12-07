import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.CallSocket
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.SessionInput
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.CallConnect
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.CallWrite
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.CallRead
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.CallClose

/-! # Boot ledger: edges while PID 1 carries a boot call (socket group)

PID 1 carries a call (pending, blocked or interrupted) issued from a `wrapperRow` position with
`callers h` in `socketChains`: `socket` and `connect` from each `boot::connect`, and the heartbeat `write`, `read` and `close`. Any accepted edge that is not a
selected PID-1 instruction: the reply or retry that completes the call (PID 1 returns to the
wrapper's RET row with the result in `rax`), one that blocks or keeps it, or another decision
(network, timer, schedule) that leaves it carried.

The per-call outcomes are in `BootLedger/CarriedCalls/Call*.lean`; `bootState_of_outcome`
(`K2b/Common.lean`) assembles the target state from them. -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

/-- Step lemma for `bootLedger_step`. -/
theorem carried_step_socket {h s w d u es task entry} (inv : Invariant installed h s w)
    (parts : Sub.Kept.Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Sub.Kept.Parts pre x.before)
    (target : MachineInv u) (st : BootState h s) (site : siteAt h s = .boot)
    (enterU : enterSite u = none) (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬ Control.selected s)
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    (transfers : PriorTransfers h) (chain : callers h ∈ socketChains) :
    BootState (h ++ [⟨s, d, u, es⟩]) u := by
  have k : Carried h s w d u es task entry :=
    ⟨inv, parts, past, target, st, site, enterU, step, notOwn, found, carries, transfers⟩
  refine bootState_of_outcome inv parts target st step notOwn found carries chain (k.noSessionInput chain) ?_
  have c := chain
  simp only [socketChains, List.mem_cons, List.mem_nil_iff, or_false] at c
  rcases c with c | c | c | c | c | c | c
  · exact outcome_socket k (.inl c)
  · exact outcome_socket k (.inr c)
  · exact outcome_connect k (.inl c)
  · exact outcome_connect k (.inr c)
  · exact outcome_write k c
  · exact outcome_read k c
  · exact outcome_close k c

end ProvableZdr.Gate.Proof.Boot
