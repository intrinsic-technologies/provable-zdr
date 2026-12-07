import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackCases
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildOutside

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra ChildTrack ExecIsolation

/-- While a child is outstanding a fork cannot introduce a replacement. Only a
collecting wait can change its index. -/
theorem retained_index {h s w u d es tid} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (live : outstandingChild h = some tid)
    (retains : outstandingChild (h ++ [⟨s,d,u,es⟩]) ≠ none) :
    outstandingChild (h ++ [⟨s,d,u,es⟩]) = some tid := by
  let e : Edge := ⟨s,d,u,es⟩
  rw [outstandingChild_snoc]
  by_cases same : childAfter (outstandingChild h) e = outstandingChild h
  · exact same.trans live
  rcases changes_child same with ⟨_,_,fork,_⟩ | ⟨_,_,was,wait,arg,flags⟩
  · exact (OutsideFrame.no_fork inv src live fork rfl rfl).elim
  · exact (retains (by rw [outstandingChild_snoc,was]; change childAfter _ e = none
                       simp [childAfter,wait,arg,flags])).elim

/-- All kernel decisions preserve a recorded engine or move it to engine exit or retirement. -/
theorem childTrack_engine_nonrun {h s w u tid d es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (other : tid ≠ pid1) (record : RecordedPhase h s tid .engine)
    (nonrun : ∀ i, d ≠ .run i) (step : Engine.step P s d = .next u es) :
    ChildTrack rules (h ++ [⟨s,d,u,es⟩]) u := by
  by_cases clear : outstandingChild (h ++ [⟨s,d,u,es⟩]) = none
  · exact of_no_child clear
  have image : childExecutable s tid = some 4 := by
    obtain ⟨_,_,_,_,_,_,_,walk⟩ := record
    exact walk.last.2
  have kept := SealSite.ChildGate.outsideKept inv src other record.index step (fun _ _ => .inl image)
  exact (record.engine_step (e := ⟨s,d,u,es⟩) (retained_index inv src record.index clear) kept step).childTrack
    (headerNoChild_step_of_run inv src.machine src.prefixMachine src.extra.transfers src.extra.childTrack.1
      (fun i eq => (nonrun i eq).elim) step)

/-- For an exiting child, every surviving task row remains in exit work. Preserve
its recorded cause, including through peer steps, and retire it upon removal. -/
theorem childTrack_exiting_nonrun {h s w u tid t work d es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (other : tid ≠ pid1) (found : s.external.task? tid = some t)
    (phase : t.phase = .exiting work) (nonrun : ∀ i, d ≠ .run i)
    (step : Engine.step P s d = .next u es) : ChildTrack rules (h ++ [⟨s,d,u,es⟩]) u := by
  obtain ⟨pre,f,tail,p,ph,cut,birth,live,walk⟩ :=
    incarnation src.extra.childTrack inv.endpoint.refined.lifetime.domain other found
  have record : RecordedPhase h s tid ph := ⟨pre,f,tail,p,cut,birth,live,walk⟩
  let e : Edge := ⟨s,d,u,es⟩
  by_cases clear : outstandingChild (h ++ [e]) = none
  · exact of_no_child clear
  have index := retained_index inv src record.index clear
  have header := headerNoChild_step_of_run (d := d) inv src.machine src.prefixMachine src.extra.transfers
    src.extra.childTrack.1 (fun i eq => (nonrun i eq).elim) step
  cases hit : u.external.task? tid with
  | none =>
    exact (record.advance (e := e) (b := .retired) index step (by cases ph <;> exact hit)
      (fun _ _ => retired_of_absent hit)).childTrack header
  | some row =>
    obtain ⟨next,died⟩ := ChildExec.ExitFrames.exitFrame inv src.machine other step t work found phase row hit
    have empty : taskResume? u tid = none := by simp [taskResume?,hit,died]
    have blocked (p : AttemptChannels) : BlockedAt u tid p := by
      intro task entry wait atTask waitPhase
      cases Option.some.inj (hit.symm.trans atTask)
      cases died.symm.trans waitPhase
    have finish (cause : ChildTrack.Phase) (known : ExitPhase cause) (change : Changes tid ph e cause) :
        ChildTrack rules (h ++ [e]) u := by
      apply (record.advance (e := e) (b := cause) index step change ?_).childTrack header
      intro channels _
      have exit : ∃ a w, u.external.task? tid = some a ∧ a.phase = .exiting w := ⟨row,next,hit,died⟩
      cases cause <;> first | exact known.elim | exact ⟨⟨exit,fun _ => blocked channels⟩,empty⟩
    cases ph with
    | setup j =>
      apply (record.advance (e := e) (b := .setup j) index step (.inl rfl) ?_).childTrack header
      intro channels _
      simp [e,Holds,rules,Position,SetupRow,empty]
      exact fun _ => blocked channels
    | reporter j =>
      apply (record.advance (e := e) (b := .reporter j) index step rfl ?_).childTrack header
      intro channels _
      simp [e,Holds,rules,Position,SetupRow,ReporterLoad,empty]
      exact fun _ => blocked channels
    | engine => exact finish .engineExit trivial trivial
    | retired => exact (nomatch walk.last.2.symm.trans found)
    | engineExit => exact finish .engineExit trivial rfl
    | loaderDeath => exact finish .loaderDeath trivial rfl
    | killed => exact finish .killed trivial rfl
    | reporterExit => exact finish .reporterExit trivial rfl

end ProvableZdr.Gate.Proof.Sub.ChildSetup
