import ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.BeforeFork
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketScan
import ProvableZdr.Gate.Proof.Machine.Quiet.RestLifetime

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup

/-- Before the first fork, a PID-1 socket call keeps both kernel tables
within the namespace-init entries already present at its source. -/
theorem socketDomains {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : siteAt h s = .boot) (transfers : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (step : Engine.step P s d = .next u es)
    (seen : (Edge.mk s d u es).call = some c) (who : c.tid = pid1)
    (nr : c.nr ∈ socketNumbers) :
    (∀ t, t ∈ u.external.tasks → t ∈ s.external.tasks) ∧
    (∀ p, p ∈ u.external.processes → p ∈ s.external.processes) := by
  have noChild := Extra.KernelStop.Pid1SocketFiles.noChild_before_fork
    (Boot.beforeFork inv site transfers machines)
  obtain ⟨_, facts⟩ := mi.procs
  have old : Procs.Facts s.external none := {facts with
    domain := noChild ▸ inv.endpoint.refined.lifetime.domain}
  have domain : ProcessDomain u.external none := by
    rcases Contracts.Attempt.call_cases seen with ⟨a, dec, current⟩ | ⟨a, dec⟩
    · change d = .reply a at dec
      subst d
      obtain ⟨ref, hit, num, _, _⟩ := Contracts.Attempt.call_reply (e := ⟨s,.reply a,u,es⟩) rfl seen
      change s.external.current = some c.tid at current
      apply Fields.Procs.reply_facts_with_fork inv mi old (by simp [current]) step (·.domain)
      intro tid r call pending number _ _
      by_cases same : tid = c.tid
      · subst tid
        cases Option.some.inj (pending.symm.trans hit)
        exact (number_ne nr (n := 57) (by decide) (by rw [num, number]; rfl)).elim
      · have allowed := mi.childCalls.pending_number (who ▸ same) call
        rw [number] at allowed
        exact absurd allowed (by decide)
    · change d = .resume c.tid a at dec
      subst d
      exact (QuietRest.resume_facts mi old step).domain
  obtain ⟨_, parent, _⟩ := inv.endpoint.pid1Process.task
  obtain ⟨_, group, _⟩ := inv.endpoint.pid1Process.group
  constructor
  · intro t mem
    rcases domain.task t mem with rfl | impossible
    · exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some parent)
    · cases impossible
  · intro p mem
    rcases domain.group p mem with rfl | impossible
    · exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some group)
    · cases impossible

end ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
