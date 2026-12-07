import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadReply
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeRetry
import ProvableZdr.Gate.Proof.Machine.Extra.WaitFormation
import ProvableZdr.Gate.Contracts.Wire.ReadWaitChildFrame
import ProvableZdr.Gate.Proof.Machine.ParentFrame
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # A blocked PID-1 entry across steps that are not its own

`passive_wait_before` (moved from `ReadIterator.lean`, same statement) and `passive_wait_before_on`,
which takes PID 1's phase across another task's call at this one edge in place of the global
`ChildStepHiddenParentFrame`. Nothing here reads the global history induction. -/

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files Contracts Wire Pid1OpenSites.Launch

/-- A step outside PID 1's reply or retry preserves any blocked entry and reason observed
in the successor. PID 1's phase across another task's call (`hiddenPhase`) is needed only when
another task handles a call. -/
theorem passive_wait_before_on
    {h s w d u es t entry wait} (inv : Invariant installed h s w) (mi : MachineInv s)
    (hiddenPhase : outstandingChild h ≠ none → Control.scrubContext s = none → ChildDecision (Edge.mk s d u es) →
      ∀ t, s.external.task? pid1 = some t → ∃ t', u.external.task? pid1 = some t' ∧ t'.phase = t.phase)
    (step : Engine.step P s d = .next u es) (found : u.external.task? pid1 = some t)
    (phase : t.phase = .blocked entry wait)
    (reply : ∀ a, d = .reply a → s.external.current ≠ some pid1)
    (resume : ∀ a, d ≠ .resume pid1 a) :
    ∃ old, s.external.task? pid1 = some old ∧ old.phase = .blocked entry wait := by
  have others (other : (∃ a, d = .reply a ∧ s.external.current ≠ some pid1) ∨
      (∃ id a, d = .resume id a ∧ id ≠ pid1)) := by
    apply read_wait_child_call inv mi other step found phase
    intro child hidden actor
    have acting : ChildDecision (Edge.mk s d u es) := by
      rcases actor with ⟨a,id,rfl,cur,away⟩ | ⟨id,a,rfl,away⟩
      · exact ⟨id,cur,away⟩
      · exact away
    exact hiddenPhase child hidden acting
  cases d with
  | run i => exact Coverage.WaitsKept.run mi step _ _ _ ⟨_,found,phase⟩
  | schedule tid =>
    have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
    exact (ScheduleRows.schedule ready step).waits _ _ _ ⟨_,found,phase⟩
  | network id event =>
    have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
    change EngineProjection.withoutNetworkObjects u = EngineProjection.withoutNetworkObjects s at view
    have same := congrArg (fun k : KernelState => k.external.task? pid1) view
    exact ⟨t,same ▸ found,phase⟩
  | trigger file ans => exact (Pid1Phase.trigger inv mi step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact (Pid1Phase.reapExternal inv mi step).elim
  | reply a => exact others (.inl ⟨a,rfl,reply _ rfl⟩)
  | resume id a => exact others (.inr ⟨id,a,rfl,fun eq => resume a (eq ▸ rfl)⟩)

/-- A step outside PID 1's reply or retry preserves any blocked entry and reason observed
in the successor. The hidden-parent frame is needed only when another task handles a call. -/
theorem passive_wait_before (hiddenFrame : ChildStepHiddenParentFrame)
    {h s w d u es t entry wait} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (found : u.external.task? pid1 = some t)
    (phase : t.phase = .blocked entry wait)
    (reply : ∀ a, d = .reply a → s.external.current ≠ some pid1)
    (resume : ∀ a, d ≠ .resume pid1 a) :
    ∃ old, s.external.task? pid1 = some old ∧ old.phase = .blocked entry wait :=
  passive_wait_before_on inv mi (fun child hidden acting =>
      (hiddenFrame (e := Edge.mk s d u es) ⟨Edge.mk s d u es,0⟩ inv mi step child hidden acting).1)
    step found phase reply resume

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
