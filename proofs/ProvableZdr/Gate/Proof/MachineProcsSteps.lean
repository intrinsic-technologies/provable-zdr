import ProvableZdr.Gate.Proof.MachineProcs
import LinuxUserProofs.Process.InstructionFrame

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- PID 1 is live and the only possible zombie has an internal parent,
so the engine rejects an external reap on either member of the domain. -/
theorem no_external_zombie {k} (parents : ChildParents k) (init : Pid1ProcessFacts k) :
    VM.NoExternalZombie k := by
  intro pid group found
  by_cases same : pid = .namespaceInit
  · subst pid
    obtain ⟨p,lookup,_,live,_⟩ := init.group
    cases Option.some.inj (lookup.symm.trans found)
    simp [Process.exitStatus,live]
  · simp [parents pid group found same]

theorem reap_step {s u : KernelState} {pid events child} (old : Facts s.external child)
    (init : Pid1ProcessFacts s.external) (step : Engine.step P s (.reapExternal pid) = .next u events) :
    Facts u.external child := by
  rw [VM.engine_reap_noExternalZombie pid (no_external_zombie old.parents init)] at step
  contradiction

/-- A scheduler decision selecting the current task can succeed only as the
identity transition. This includes a pending fork or another pending reply. -/
theorem schedule_current_identity {s u : KernelState} {tid es}
    (current : s.external.current = some tid) (step : Engine.step P s (.schedule tid) = .next u es) :
    u = s ∧ es = [] := by
  simp only [Engine.step,current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false] at step
  unfold Engine.schedule at step
  cases lookup : s.external.taskAt? tid with
  | none => simp [lookup] at step
  | some ref =>
    cases phase : ref.task.phase <;>
      simp [lookup,current,phase,Id.run] at step <;>
      obtain ⟨rfl,rfl⟩ := step <;> exact ⟨rfl,rfl⟩

end ProvableZdr.Gate.Proof.Procs
