import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalGood
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeOthersProof
import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillEdges
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # `StatusStep` by decision

`StatusEdge` from a `ConditionalStep` across the edge (`StatusEdge.of_step`) and the edge's exit report. `StatusStep` splits by decision
(`statusStep_of`); `StatusFor D` is `StatusStep` for the decisions `D`.

* `trigger` and `reapExternal` never step from a held source (no armed timer, no external child).
* A resume of PID 1 keeps every other task's and group's signal view (`pid1ResumeOthers`) and
  emits no exit (`resume_kill`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs
open Contracts.Attempt

/-- `StatusEdge` from the child's status fields across the edge and the edge's exit, loader and
task facts. -/
theorem StatusEdge.of_step {L voluntary : Prop} {tid : Tid} {e : Edge}
    (step : ConditionalStep ⟨L ∨ LoaderEdge tid e, voluntary⟩ tid e.before.external e.after.external)
    (good : Good ⟨L, voluntary⟩ tid e.before.external)
    (exits : ∀ st, Event.exit tid.toProcessId st ∈ e.events →
      ConditionalStatus ⟨L ∨ LoaderEdge tid e, voluntary⟩ st ∧
        ((e.after.external.process? tid.toProcessId).isSome = true →
          (e.after.external.process? tid.toProcessId).bind Process.exitStatus = some st) ∧
        (e.before.external.task? tid).isSome = true ∧
        (e.before.external.process? tid.toProcessId).isSome = true)
    (loader : LoaderEdge tid e → ChildInExitPhase e.after.external tid ∧ executed e tid = false)
    : StatusEdge L tid e voluntary :=
  have after := step.good (good.mono Or.inl)
  ⟨after, exits,
    step.published (good.mono Or.inl),
    step.group (good.mono Or.inl), step.exiting (good.mono Or.inl), loader, step.task (good.mono Or.inl)⟩

/-- No loader death off a reply edge. -/
theorem not_loader_of {tid : Tid} {e : Edge} (notReply : ∀ a, e.decision ≠ .reply a) :
    ¬ LoaderEdge tid e := by
  rintro ⟨answers, _, _, d, _⟩
  exact notReply answers d

/-- `StatusStep` for the decisions `D`. -/
def StatusFor (D : Decision → Prop) : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {d : Decision} {u : KernelState}
    {es : List Event} {tid : Tid} {L : Prop}, D d → Invariant installed h s w → SourceFacts h s →
    tid ≠ pid1 → ((Extra.taskResume? s tid).isSome = true → childExecutable s tid ≠ some 4) →
    ProcessDomain s.external (some tid) → Engine.step P s d = .next u es →
    (∀ c n, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n →
      False) →
    Good L tid s.external → StatusEdge L tid ⟨s, d, u, es⟩

/-- The per-decision status catalog, with a condition for a child exit_group. -/
def StatusForWhen (voluntary : Prop) (D : Decision → Prop) : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {d : Decision} {u : KernelState}
    {es : List Event} {tid : Tid} {L : Prop}, D d → Invariant installed h s w → SourceFacts h s →
    tid ≠ pid1 → ((Extra.taskResume? s tid).isSome = true → childExecutable s tid ≠ some 4) →
    ProcessDomain s.external (some tid) → Engine.step P s d = .next u es →
    (∀ c n, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n →
      False) →
    (∀ call : KernelData.PendingSyscall s.external tid,
      Engine.syscallNumber call.entry.context = 231 → voluntary) →
    Good ⟨L, voluntary⟩ tid s.external → StatusEdge L tid ⟨s, d, u, es⟩ voluntary

theorem StatusForWhen.unrestricted {D} (step : StatusForWhen True D) : StatusFor D :=
  fun which inv src other gate dom ran noFork =>
    step which inv src other gate dom ran noFork (fun _ _ => trivial)

/-- `StatusStep` from its decisions. `trigger` and `reapExternal` do not step from a held source. -/
theorem statusStep_of (run : StatusFor fun d => ∃ i, d = .run i)
    (reply : StatusFor fun d => ∃ a, d = .reply a)
    (resume : StatusFor fun d => ∃ t a, d = .resume t a)
    (schedule : StatusFor fun d => ∃ t, d = .schedule t)
    (network : StatusFor fun d => ∃ id ev, d = .network id ev) : StatusStep := by
  intro h s w d u es tid L inv src other gate dom step noFork good
  cases d with
  | run i => exact run ⟨i, rfl⟩ inv src other gate dom step noFork good
  | reply a => exact reply ⟨a, rfl⟩ inv src other gate dom step noFork good
  | resume t a => exact resume ⟨t, a, rfl⟩ inv src other gate dom step noFork good
  | schedule t => exact schedule ⟨t, rfl⟩ inv src other gate dom step noFork good
  | network id ev => exact network ⟨id, ev, rfl⟩ inv src other gate dom step noFork good
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers src.machine.timers.unarmed] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_, facts⟩ := src.machine.procs
    rw [reapExternal_rejected facts.parents src.machine.pid1.pid1Process] at step
    contradiction

/-! ## A resume of PID 1 -/

/-- Keeping every other task's and group's signal view keeps the child's status fields. -/
theorem ConditionalStep.of_others {L : ExitConditions} {tid : Tid} {k u : KernelData} (other : tid ≠ pid1)
    (tasks : ∀ c t, c ≠ pid1 → u.task? c = some t →
      ∃ old, k.task? c = some old ∧ taskSignalView t = taskSignalView old)
    (groups : ∀ pid p, pid ≠ .namespaceInit → u.process? pid = some p →
      ∃ old, k.process? pid = some old ∧ processSignalView p = processSignalView old) :
    ConditionalStep L tid k u := by
  apply ConditionalStep.of_views
  · intro p hit
    have ne : tid.toProcessId ≠ .namespaceInit := toProcessId_ne other
    obtain ⟨old, was, view⟩ := groups _ p ne hit
    have sh : p.sharedPending = old.sharedPending := congrArg (fun v => v.1) view
    have group : p.groupExit = old.groupExit := congrArg (fun v => v.2.1) view
    have leader : p.leaderExitStatus = old.leaderExitStatus := congrArg (fun v => v.2.2) view
    exact ⟨old, was, group.symm, leader.symm, fun _ m => .inl (sh ▸ m)⟩
  · intro t hit
    obtain ⟨old, was, view⟩ := tasks tid t other hit
    have work : t.exitWork = old.exitWork := congrArg (fun v => v.2.1) view
    have pend : t.pendingSignals = old.pendingSignals := congrArg (fun v => v.2.2.1) view
    exact ⟨old, was, work.symm, fun _ m => .inl (pend ▸ m)⟩

/-- A resume of PID 1. -/
theorem resume_pid1_status_when {voluntary} : StatusForWhen voluntary fun d => ∃ a, d = .resume pid1 a := by
  intro h s w d u es tid L which inv src other _ _ step _ _ good
  obtain ⟨a, rfl⟩ := which
  have mi := src.machine
  obtain ⟨_, facts⟩ := mi.procs
  obtain ⟨tasks, groups⟩ := pid1ResumeOthers mi step
  have lead : ∀ t, s.external.task? tid = some t → t.process = tid.toProcessId :=
    fun t hit => facts.leaders tid t hit
  have quiet := (resume_kill mi lead step).2
  exact StatusEdge.of_step (ConditionalStep.of_others other tasks groups) good
    (fun st mem => absurd mem (quiet _ st))
    (fun l => (not_loader_of (fun a' d => by cases d) l).elim)

end ProvableZdr.Gate.Proof.KfSigkill
