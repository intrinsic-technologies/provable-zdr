import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillGroupKernel
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorLifetime
import ProvableZdr.Gate.Proof.Sub.KfSigkill.LoaderFatal

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.ExitCommit
open Spec Spec.Gate LinuxUser LinuxUserProofs Procs Walk KfSigkill

private theorem loneLive {k : KernelData} {child tid t} (domain : ProcessDomain k child)
    (off : tid ≠ pid1) (row : k.task? tid = some t) (live : t.exitWork = none) :
    ChildExitCommitments k := by
  intro q work other hit
  obtain ⟨v,atQ,_⟩ := Option.bind_eq_some_iff.mp hit
  obtain rfl := (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorLifetime
    ProvableZdr.Gate.Proof.KernelFrame.only_child) domain domain off row other atQ
  rw [row,Option.bind_some,live] at hit
  contradiction

private theorem loader {idx tid k} (failed : ExecCall.LoaderFailure idx tid k) : ChildExitCommitments k := by
  cases failed with
  | fatal active sel row ph child loader =>
    obtain ⟨p,grp,_,_,staged⟩ := loader_fatal_run active.ready child sel row
      (active.facts.leaders _ _ row) loader
    rw [staged]
    exact (loneLive active.facts.domain child row (by simp [Task.exitWork,ph])).stage active.facts.leaders grp _

theorem exec {s u : KernelState} {tid r answers es} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : ChildExitCommitments r.kernel := by
  obtain ⟨idx,facts⟩ := mi.procs
  obtain ⟨result,_,failure⟩ := ExecCall.dispatch_with_failure mi facts call nr ran
  have off := (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorLifetime
    ProvableZdr.Gate.Proof.KernelFrame.nonparent) mi call (.inl nr)
  generalize outcome : r.outcome = out at result
  cases result with
  | exits =>
    exact loader (failure outcome)
  | returns v h =>
    obtain ⟨pending,_,_,dead,_⟩ := completeSyscall_return_delivery outcome done_
    exact loneLive h.facts.domain off (Option.get_mem pending.present) dead
  | executes ip sp h =>
    obtain ⟨_,before,_⟩ := pendingSyscall_lookup call
    simp only [Engine.completeSyscall, Rseq.guardTransition, outcome,before] at done_
    split at done_ <;> try contradiction
    split at done_ <;> try contradiction
    rename_i owner task original selected current same
    split at done_ <;> try contradiction
    rename_i valid
    have proc : task.process = original.process := by
      simpa using (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr valid)).1
    have user : task.phase.isUser = true := by simpa using (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr valid)).2
    have raw : r.kernel.task? owner = some task := by simpa only [KernelData.currentTask?,selected,Option.bind_some] using current
    have ident : owner = tid := congrArg ProcessId.leaderTid
      ((h.facts.leaders _ _ raw).symm.trans (proc.trans (facts.leaders _ _ (before.trans same))))
    exact loneLive h.facts.domain (ident ▸ off) raw (by simp [Task.exitWork,user_of_isUser user])

end ProvableZdr.Gate.Proof.Extra.EngineReplay.ExitCommit
