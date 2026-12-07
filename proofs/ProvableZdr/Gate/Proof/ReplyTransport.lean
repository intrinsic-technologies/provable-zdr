import ProvableZdr.Gate.Proof.ParentProcess
import ProvableZdr.Gate.Contracts.Cleanup.Quiet

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser

/-- Task lookup may change across syscall completion. Only these projections
of the selected task and process tables matter for PID 1's process invariants. -/
theorem reply_process_transport {k u : KernelData} {old new : Task}
    (process : Pid1ProcessFacts k) (quiet : Cleanup.Pid1SignalsQuiet k)
    (before : k.task? pid1 = some old) (after : u.task? pid1 = some new)
    (rootNs : u.hostFacts.nestedPidNamespace = k.hostFacts.nestedPidNamespace)
    (reaper : u.namespaceReaper = k.namespaceReaper)
    (group : u.process? .namespaceInit = k.process? .namespaceInit)
    (identity : new.process = old.process) (work : new.exitWork = old.exitWork)
    (filters : new.seccompFilters = old.seccompFilters)
    (pending : new.pendingSignals = old.pendingSignals)
    (wake : new.sharedSignalWake = old.sharedSignalWake)
    (blocked : new.blockedSignals = old.blockedSignals) :
    Pid1ProcessFacts u ∧ Cleanup.Pid1SignalsQuiet u := by
  obtain ⟨task, found, init, alive, seccomp⟩ := process.task
  have same := Option.some.inj (found.symm.trans before)
  subst task
  refine ⟨⟨rootNs.trans process.rootNamespace, reaper.trans process.reaper,
    ⟨new, after, identity.trans init, work.trans alive, filters.trans seccomp⟩,
    by rw [group]; exact process.group⟩, ?_⟩
  constructor
  · intro t found
    obtain rfl := Option.some.inj (found.symm.trans after)
    rw [pending, wake, blocked]
    exact quiet.task _ before
  · intro p found
    apply quiet.group p
    change k.process? .namespaceInit = some p
    exact group.symm.trans found

end ProvableZdr.Gate.Proof
