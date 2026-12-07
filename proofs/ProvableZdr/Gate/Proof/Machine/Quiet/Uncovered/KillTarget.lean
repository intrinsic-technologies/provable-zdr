import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillUnsent
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillWaitFlag

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- For a recorded fork with no later fork, kill or wait, the only remaining target
condition is the monitor's reason for issuing the signal. -/
theorem ForkResultAt.target {h s w word numbers} (r : ForkResultAt h word numbers)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (noFork : 57 ∉ numbers)
    (noWait : 61 ∉ numbers) (noKill : 62 ∉ numbers)
    (reason : ∀ i q, (monAt installed h).active = some i → (monAt installed h).attempts[i]? = some q →
      q.cleanupNeeded = true ∨ ∃ keys j due, (monAt installed h).session.phase = .collecting keys j due) :
    ActiveKillTarget installed h s word := by
  let tid : Tid := ⟨word.toInt.toNat⟩
  have current := r.tracked noFork noWait
  obtain ⟨i,q,act,get,child,waited⟩ :=
    Sub.ChildAssembly.AliveCleanupProof.active_of_outstanding inv.endpoint.monitor current
  have unsent := r.no_kill inv noFork noKill act get child
  have clear := wait_flag_clear (r.no_failed_wait inv noWait) get
  have eligible : KillEligible (monAt installed h).session.phase q := by
    refine ⟨unsent,waited,clear,?_⟩
    rcases reason i q act get with cleanup | ⟨keys,j,due,ph⟩
    · exact .inl cleanup
    · obtain ⟨q',atq,ok⟩ := (Launch.minv_monAt installed h).active i act
      cases Option.some.inj (atq.symm.trans get)
      rw [ph] at ok
      exact .inr ⟨ok.2.2.1,keys,j,due,ph⟩
  obtain ⟨low,high,_⟩ := ChildFds.engine_fork_origin inv current
  change 1 < tid.val at low
  change tid.val < pidMaxLimit at high
  have repr : word.toInt.toNat = word.toNat := by
    have pos := r.positive
    have eq := BitVec.toInt_eq_toNat_cond word
    have lt := word.isLt
    split at eq <;> omega
  obtain ⟨p,row⟩ := Option.isSome_iff_exists.mp (r.present inv src noFork noWait)
  obtain ⟨_,facts⟩ := src.machine.procs
  have group : tid.toProcessId ≠ .namespaceInit := by
    intro eq
    have val := congrArg ProcessId.val eq
    simp only [Tid.toProcessId, ProcessId.namespaceInit] at val
    omega
  refine ⟨i,q,tid,act,get,eligible,child,low,high,by simp [tid,repr],?_,p,row,facts.parents _ _ row group⟩
  cases found : s.external.task? tid with
  | none =>
    have member : s.external.processes.contains tid.toProcessId = true :=
      Std.TreeMap.contains_iff_mem.mpr (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row))
    simp [KernelData.signalGroup?, found, member]
  | some task => simp [KernelData.signalGroup?, found, facts.leaders tid task found]

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
