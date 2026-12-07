import ProvableZdr.Gate.Proof.Sub.ChildExec.EarlyExit
import ProvableZdr.Gate.Proof.Sub.ChildExec.ReplyCause

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude Sub.ExecIsolation Sub.PhaseWindows

/-- A reporter write, fresh or retried, cannot increase the queue named by
the child's standard output. Its byte goes to the separate status channel. -/
def ReporterStdoutBound : Prop :=
  ∀ {h s w u d es tid}, Invariant installed h s w → MachineInv s →
    engineTurn s d = false → actor s d = some tid → tid ≠ pid1 →
    Engine.step P s d = .next u es →
    ((∃ answers, ∃ call : KernelData.PendingSyscall s.external tid, d = .reply answers ∧
      (Engine.syscallNumber call.entry.context).toNat = 1) ∨ ∃ answers, d = .resume tid answers) →
    ∀ f id, descriptorFile? s tid 1 = some f → f.target = .pipe id →
      (Llama2c.pipeBytes u id).length ≤ (Llama2c.pipeBytes s id).length

/-- An inline exit_group that publishes the child's status preserves the parent. -/
def PublishedExitGroupKeepsParent : Prop :=
  ∀ {h s w u es tid answers r} (call : KernelData.PendingSyscall s.external tid),
    Invariant installed h s w → MachineInv s → tid ≠ pid1 →
    s.external.pendingSyscall? tid = some call → (Engine.syscallNumber call.entry.context).toNat = 231 →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    Engine.completeSyscall P s tid r = .next u es →
    (∃ pid st, Event.exit pid st ∈ es) → Pid1Kept s u

/-- Classify the emitting decision and use the actual notify stage or inline
exit_group. Every other case would require the reporter to grow stdout. -/
theorem childEmitKeepsPid1_of (stdout : ReporterStdoutBound)
    (inline : PublishedExitGroupKeepsParent) : ChildEmitKeepsPid1 := by
  intro h s u w d es tid inv mi gate act other step frame emit
  rcases emitting_child_decision inv mi gate act other step frame emit with ⟨ans,rfl⟩ | ⟨ans,rfl⟩
  · cases KernelFrame.reply mi step with
    | syscall call r pending ran done_ allowed kept ready noRestore _ _ _ _ _ _ _ _ stored =>
      have eq := Option.some.inj (call.selected.symm.trans act)
      subst tid
      rcases emitting_pending_call inv mi call pending other ran stored
        (Extra.EngineReplay.completionEvents ready noRestore done_) step gate frame emit with
        ⟨nr,f,id,fd,target,grew⟩ | ⟨nr,pub⟩
      · exact False.elim <| Nat.not_lt_of_ge (stdout inv mi gate act other step
          (.inl ⟨ans,call,rfl,nr⟩) f id fd target) grew
      · exact inline call inv mi other pending nr ran done_ pub
    | exit r cur found phase ran finished =>
      have eq := Option.some.inj (cur.symm.trans act)
      subst tid
      exact exit_stage_keeps_parent inv mi other cur found phase ran finished step gate frame emit
    | start _ found phase => exact (inv.sourceFacts.extra.prefixRest.noStarting _ _ _ _ found phase).elim
  · obtain ⟨f,id,fd,target,grew⟩ := child_resume_emit_stdout inv mi gate other step frame emit
    exact False.elim <| Nat.not_lt_of_ge (stdout inv mi gate act other step
      (.inr ⟨ans,rfl⟩) f id fd target) grew

end ProvableZdr.Gate.Proof.Sub.ChildExec
