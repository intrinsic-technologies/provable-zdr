import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillGroupKernel
import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillResume

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.ExitCommit
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk KfSigkill

abbrev Rows (k : KernelData) := ChildExitCommitments k ∧ Procs.TaskLeaders k

theorem ofSetter {k u : KernelData} (h : Rows k) (frame : SetterFrame k u) : Rows u :=
  ⟨h.1.setter frame, leaders_of_setter frame h.2⟩

theorem tables {k u : KernelData} (h : Rows k) (tasks : u.tasks = k.tasks)
    (groups : u.processes = k.processes) : Rows u := ofSetter h (.of_tables tasks groups)

theorem memory {k u : KernelData} (h : Rows k) (edit : Procs.MemoryFrame k u) : Rows u := by
  cases edit
  exact tables h rfl rfl

theorem reap {k : KernelData} {id caller : ProcessId} {g : Process} {usage : ResourceUsage}
    (prior : Rows k) (live : ∀ t, GroupOpen k t)
    (found : k.process? id = some g) (zombie : g.exitStatus.isSome = true) :
    Rows ((k.reapProcess id).modifyProcess caller fun p => {p with reapedUsage := p.reapedUsage.add usage}) := by
  refine ⟨?_, (reap_keep (t := pid1) prior.2 (live _) found zombie).2⟩
  intro tid work child hit
  change ((k.reapProcess id).task? tid).bind Task.exitWork = some work at hit
  have views := congrArg (fun obs => obs.bind fun v => v.2.1) (reap_task_signalView k id tid)
  have same : ((k.reapProcess id).task? tid).bind Task.exitWork = (k.task? tid).bind Task.exitWork := by
    simpa only [Option.bind_map,Function.comp_def,taskSignalView] using views
  have was := same.symm.trans hit
  obtain ⟨t,row,_⟩ := Option.bind_eq_some_iff.mp was
  have ne : tid.toProcessId ≠ id := by
    intro eq
    have alive := live tid t row
    rw [prior.2 tid t row,eq,found] at alive
    cases e : g.exitStatus <;> simp [e] at alive zombie
  have commit := prior.1 child was
  unfold groupExitOf at commit ⊢
  rw [SigStep.process?_modifyProcess']
  split
  · rename_i eq
    subst caller
    rw [reap_process ne]
    cases atProc : k.process? tid.toProcessId <;> simp_all
  · rwa [reap_process ne]

end ProvableZdr.Gate.Proof.Extra.EngineReplay.ExitCommit
