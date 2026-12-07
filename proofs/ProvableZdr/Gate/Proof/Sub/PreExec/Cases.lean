import ProvableZdr.Gate.Proof.Machine.Extra.ChildPathProgress
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackTrap

namespace ProvableZdr.Gate.Proof.Sub.PreExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack ChildExecPath

/-- A progress case sees the actual incarnation of the selected task. Its caller
can recover physical operands from this fork and the intervening accepted edges. -/
def RunCase (phase : Fin 4 → ChildTrack.Phase) (h : List Edge) (s : KernelState) (i : StepInputs) : Prop :=
  ∀ {tid pre f tail p j}, tid ≠ pid1 → KernelData.UserExecution s.external tid →
    childExecutable s tid ≠ some 4 → h = pre ++ f :: tail → Birth pre f tid p →
    (∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid) →
    Walk rules tid p f.after tail (phase j) s → PathState.Runs s i

/-- An executing gate child has either a setup or a reporter walk. In particular,
a task whose executable lookup disappeared at exit cannot supply a user execution. -/
theorem runs_of_cases {h s w tid i} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (owner : KernelData.UserExecution s.external tid) (gate : childExecutable s tid ≠ some 4)
    (setup : RunCase .setup h s i) (reporter : RunCase .reporter h s i) : PathState.Runs s i := by
  have hit := TaskAt.lookup owner.toTaskAt
  obtain ⟨pre, f, tail, p, ph, cut, birth, live, walk⟩ :=
    incarnation src.extra.childTrack inv.endpoint.refined.lifetime.domain other hit
  cases ph with
  | setup _ => exact setup other owner gate cut birth live walk
  | reporter _ => exact reporter other owner gate cut birth live walk
  | engine => exact (gate walk.last.2).elim
  | retired => cases walk.last.2.symm.trans hit
  | engineExit | reporterExit | loaderDeath | killed =>
    cases walk.last.2.symm.trans (resume_live owner)

/-- The same progress certificate rules out a gap and supplies trap delivery. -/
theorem gap_of_runs {s : KernelState} {tid i gap} (owner : KernelData.UserExecution s.external tid)
    (attempt : Attempt.run P s owner i = .gap gap) (runs : PathState.Runs s i) : gap.isEnvironment = true := by
  obtain ⟨u, es, ran⟩ := runs
  simp [Engine.step, owner.selected, user_execution_lookup owner, attempt] at ran

theorem trap_of_runs {s : KernelState} {tid i fault after} (owner : KernelData.UserExecution s.external tid)
    (attempt : Attempt.run P s owner i = .trap fault after) (ref : after.external.TaskAt tid)
    (runs : PathState.Runs s i) : Signal.pastEndGap after.external ref.task fault = false ∧
      ∃ sig, (if Signal.pastEndFault after.external ref.task fault then some Signal.SIGBUS
        else Signal.trapSignal fault after) = some sig := by
  obtain ⟨_, _, step⟩ := runs
  exact trap_signal_of_next owner attempt ref step

end ProvableZdr.Gate.Proof.Sub.PreExec
