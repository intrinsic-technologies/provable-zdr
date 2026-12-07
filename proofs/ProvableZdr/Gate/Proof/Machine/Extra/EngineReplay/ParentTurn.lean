import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.PremiseTypes
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ChildTurn

/-!
# PID 1's turns while no task runs the engine

While every child task is live without the engine image, a PID-1 decision that neither forks,
creates pipes nor kills gives no task the engine image (`ImageFrame`), and every current record
names an absent task (`currentImage`), as for the child's own decisions (`preExecChildStep`).
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs Extra.ChildTrack

/-- A PID-1 decision without a fork, a `pipe2` or a kill retains the engine replay while no task
runs the engine. -/
theorem engineFreeParentStepFromSource (frame : SourceImageFrame) {h s w d u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (act : actor s d = some pid1) (free : EngineFree s)
    (calls : ∀ c, (Edge.mk s d u es).call = some c → c.nr ≠ 57 ∧ c.nr ≠ 62 ∧ c.nr ≠ 293)
    (noExec : ∀ x, executed ⟨s,d,u,es⟩ x = false) (clear : u.external.notifyingChild = none) :
    EngineReplay (h ++ [⟨s,d,u,es⟩]) u := by
  have mi := src.machine
  have windows := Launch.strictWindowInv_monAt installed h (fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk))
  have image (x : Tid) (ne : x ≠ pid1) : ImageStep ⟨s,d,u,es⟩ x :=
    frame inv src ne step (fun c n hc _ fork _ => (calls c hc).1 fork)
  have noEngineAfter (x : Tid) (t' : Task) (ne : x ≠ pid1) (row : u.external.task? x = some t')
      (engine : childExecutable u x = some 4) : False := by
    rcases (image x ne).origin engine with old | hit
    · cases r : s.external.task? x with
      | none => simp [childExecutable,r] at old
      | some t => exact (free x t ne r).2 old
    · rw [noExec] at hit
      cases hit
  apply retainedRowsStepWith inv src.extra.replay
  · exact observe_rows _ _ (fun i q act idx => (windows.win.open_iff i q idx).mpr act)
      (fun c hc _ => ⟨(calls c hc).2.2,(calls c hc).1⟩)
  · intro x out
    rw [outstandingChild_snoc] at out
    cases hc : (Edge.mk s d u es).call with
    | none =>
      have keep : childAfter (outstandingChild h) ⟨s,d,u,es⟩ = outstandingChild h := by
        unfold childAfter; rw [hc]
      rw [keep] at out
      exact out
    | some c => exact childAfter_back hc (calls c hc).1 out
  · intro x t' i ne row _ engine
    exact (noEngineAfter x t' ne row engine).elim
  · intro x t' ne row _ engine
    exact (noEngineAfter x t' ne row engine).elim
  · intro x ne relevant win
    rcases relevant with ⟨t',row,_,engine⟩ | ⟨i,q,y,attempt,active,childAt,mem,hit⟩
    · exact (noEngineAfter x t' ne row engine).elim
    · cases r : s.external.task? x with
      | some t =>
        obtain ⟨live,notEngine⟩ := free x t ne r
        exact (notEngine (windowImageFromSource frame inv src attempt active childAt mem hit r live)).elim
      | none =>
        apply ignoredCut win
        · change Option.any _ _ = false
          cases hc : (Edge.mk s d u es).call with
          | none => rfl
          | some c => simp [(calls c hc).2.1]
        · exact noDeliveryOfAbsent r
  · exact noExec
  · intro x t' ne row _ engine
    exact (noEngineAfter x t' ne row engine).elim
  · intro x lo picked
    have same := selected_actor act picked
    subst same
    exact absurd lo (Nat.lt_irrefl 1)
  · intro i q run joint b req weights loaded past solo rec cur launch pre source
    have lo := ((inv.endpoint.refined.attempts.processes i q rec.attempt).child run.tid rec.channels.1).1
    have other : run.tid ≠ pid1 := by intro eq; rw [eq] at lo; exact Nat.lt_irrefl 1 lo
    cases r : s.external.task? run.tid with
    | some t =>
      obtain ⟨live,notEngine⟩ := free run.tid t other r
      exact (notEngine (currentImageFromSource frame inv src rec cur r live)).elim
    | none =>
      have goneU := (image run.tid other).absent r
      have keep : appendSelected run ⟨s,d,u,es⟩ = run := by
        have skip : ChildSink.selected run.tid ⟨s,d,u,es⟩ = false := by
          cases picked : ChildSink.selected run.tid ⟨s,d,u,es⟩ with
          | false => rfl
          | true => exact (other (selected_actor act picked)).elim
        simp [appendSelected,skip]
      rw [keep]
      exact ⟨past,solo,pre,absentSource goneU clear⟩

/-- A PID-1 reply whose call forks or creates pipes (`AdvanceParentFork`).
`NoChildAtFork` places a fork while PID 1 is alone. -/
def AdvanceParentFork : Prop :=
  ∀ {h s w answers u es c}, Invariant installed h s w → SourceFacts h s →
    s.external.current = some pid1 → (∀ t, executed ⟨s,.reply answers,u,es⟩ t = false) →
    (Edge.mk s (.reply answers) u es).call = some c → (c.nr = 57 ∨ c.nr = 293) →
    Engine.step P s (.reply answers) = .next u es → EngineReplay (h ++ [⟨s,.reply answers,u,es⟩]) u

/-- A PID-1 reply whose call is `kill` (`AdvanceParentKill`; plan:
`ProcFrames.deadlinePrefix_of_killedChild` and the kill frame). -/
def AdvanceParentKill : Prop :=
  ∀ {h s w answers u es c}, Invariant installed h s w → SourceFacts h s →
    s.external.current = some pid1 → (∀ t, executed ⟨s,.reply answers,u,es⟩ t = false) →
    (Edge.mk s (.reply answers) u es).call = some c → c.nr = 62 →
    Engine.step P s (.reply answers) = .next u es → EngineReplay (h ++ [⟨s,.reply answers,u,es⟩]) u

/-- Any other PID-1 reply while a child task runs the engine or has begun exit
(`AdvanceParentEngineReply`; plan: the parked-engine classification
`ParkedActivity` with `childSem_parked_step`). -/
def AdvanceParentEngineReply : Prop :=
  ∀ {h s w answers u es}, Invariant installed h s w → SourceFacts h s →
    s.external.current = some pid1 → (∀ t, executed ⟨s,.reply answers,u,es⟩ t = false) →
    (∀ c, (Edge.mk s (.reply answers) u es).call = some c → c.nr ≠ 57 ∧ c.nr ≠ 62 ∧ c.nr ≠ 293) →
    ¬ EngineFree s →
    Engine.step P s (.reply answers) = .next u es → EngineReplay (h ++ [⟨s,.reply answers,u,es⟩]) u

/-- A PID-1 run that is not a direct pass while a child task runs the engine or has begun exit
(`AdvanceParentEngineRun`). -/
def AdvanceParentEngineRun : Prop :=
  ∀ {h s w input u es}, Invariant installed h s w → SourceFacts h s →
    s.external.current = some pid1 → ¬ DirectParentRun s input → ¬ EngineFree s →
    Engine.step P s (.run input) = .next u es → EngineReplay (h ++ [⟨s,.run input,u,es⟩]) u

theorem advanceParentReplyOfFromSource (frame : SourceImageFrame) (fork : AdvanceParentFork) (kill : AdvanceParentKill)
    (engine : AdvanceParentEngineReply) : AdvanceParentReply := by
  intro h s w answers u es inv src current noExec step
  by_cases special : ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧ (c.nr = 57 ∨ c.nr = 293 ∨ c.nr = 62)
  · obtain ⟨c,hc,nr | nr | nr⟩ := special
    · exact fork inv src current noExec hc (.inl nr) step
    · exact fork inv src current noExec hc (.inr nr) step
    · exact kill inv src current noExec hc nr step
  · have calls (c : Call) (hc : (Edge.mk s (.reply answers) u es).call = some c) :
        c.nr ≠ 57 ∧ c.nr ≠ 62 ∧ c.nr ≠ 293 :=
      ⟨fun nr => special ⟨c,hc,.inl nr⟩,fun nr => special ⟨c,hc,.inr (.inr nr)⟩,
        fun nr => special ⟨c,hc,.inr (.inl nr)⟩⟩
    by_cases free : EngineFree s
    · obtain ⟨_,factsU⟩ := Fields.Procs.step_reply inv src.machine step
      exact engineFreeParentStepFromSource frame inv src step current free calls noExec factsU.noNotification
    · exact engine inv src current noExec calls free step

theorem advanceParentRunOfFromSource (frame : SourceImageFrame) (engine : AdvanceParentEngineRun) : AdvanceParentRun := by
  intro h s w input u es inv src current direct step
  by_cases free : EngineFree s
  · obtain ⟨_,facts⟩ := src.machine.procs
    have clear : u.external.notifyingChild = none :=
      (runEdits_notify (KernelFrame.run_edits src.machine step)).trans facts.noNotification
    exact engineFreeParentStepFromSource frame inv src step current free (fun c hc => nomatch hc)
      (fun x => by simp [executed,Id.run] <;> rfl) clear
  · exact engine inv src current direct free step

end ProvableZdr.Gate.Proof.Extra.EngineReplay
