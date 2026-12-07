import ProvableZdr.Gate.Proof.Sub.ChildSetup.ChildWriteFd
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalPipeGrowth
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalFork
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalReadEmpty
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalReporter
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalResume
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalWriter
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.Proof.Machine.Invariant

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs KfSigkill

/-- A published child status comes from inline exit_group or a reply advancing
the child's saved exit work. Both identify the selected task at the source. -/
theorem exitEventSource {h s w u d es tid st} (inv : Invariant installed h s w)
    (dom : ProcessDomain s.external (some tid)) (step : Engine.step P s d = .next u es)
    (mem : Event.exit tid.toProcessId st ∈ es) :
    ∃ answers, d = .reply answers ∧ s.external.current = some tid ∧
      ((∃ call : KernelData.PendingSyscall s.external tid,
        s.external.pendingSyscall? tid = some call ∧ Engine.syscallNumber call.entry.context = 231) ∨
        ∃ task work, s.external.task? tid = some task ∧ task.phase = .exiting work) := by
  have mi := inv.sourceFacts.machine
  obtain ⟨_,facts⟩ := mi.procs
  cases d with
  | run i => exact False.elim (run_noExits mi step _ _ mem)
  | schedule t => rw [Extra.EngineReplay.scheduleEvents mi step] at mem; cases mem
  | network id ev => exact False.elim (network_noExits step _ _ mem)
  | resume id ans => exact False.elim ((resume_kill mi (facts.leaders tid) step).2 _ _ mem)
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact False.elim (KernelFrame.accepted mi step)
  | reply ans =>
    cases KernelFrame.reply mi step with
    | syscall call r pending ran done_ _ _ ready noRestore =>
      have num : (Engine.syscallNumber call.entry.context).toNat = 231 := by
        by_cases eq : (Engine.syscallNumber call.entry.context).toNat = 231
        · exact eq
        · exact False.elim <| handlerExitFree call inv mi pending eq ran _ _ (Extra.EngineReplay.completionEvents ready noRestore done_ ▸ mem)
      have nr := BitVec.eq_of_toNat_eq (y := (231 : BitVec 64)) num
      obtain ⟨rfl,_⟩ := exit_group_g (L := False) inv mi facts.leaders dom call nr ran
      exact ⟨ans,rfl,call.selected,.inl ⟨call,pending,nr⟩⟩
    | @exit id task work r cur found phase =>
      have child : id ≠ pid1 := by
        rintro rfl
        have idle := (mi.pid1.settled task found).idle
        simp [Task.exitWork,phase] at idle
      have same := Option.some.inj ((dom.task id (Std.TreeMap.mem_iff_isSome_getElem?.mpr
        (Option.isSome_of_eq_some found))).resolve_left child)
      subst id
      exact ⟨ans,rfl,cur,.inr ⟨task,work,found,phase⟩⟩
    | start _ found phase => exact (inv.sourceFacts.extra.prefixRest.noStarting _ _ _ _ found phase).elim

end ProvableZdr.Gate.Proof.Sub.ChildExec
