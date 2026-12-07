import ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerRetryRun
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ScheduledReporter
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReporterWriteSource

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra ChildTrack ChildExecPath

private theorem markerRetryRow {s u : KernelState} {tid p j t e file es a}
    (old : Holds rules tid p (.reporter j) s) (was : s.external.task? tid = some t)
    (blocked : t.phase = .blocked e (.pipeWrite file (Engine.syscallArguments e.context).arg2 1 0))
    (ip : e.returnPoint.rip = 0x400170) (nr : Engine.syscallNumber e.context = 1)
    (slot : descriptorId s tid p.statusFd = some file)
    (post : MarkerRetry.Post s.external u.external tid t e (.pipeWrite file (Engine.syscallArguments e.context).arg2 1 0)) :
    ∃ ph, Changes tid (.reporter j) ⟨s,.resume tid a,u,es⟩ ph ∧ Holds rules tid p ph u := by
  rcases post with dead | ⟨rows,spaces,back,b,found,sid,phase⟩
  · cases present : u.external.task? tid with
    | none => exact ⟨.retired,present,retired_of_absent present⟩
    | some task =>
      obtain ⟨work,ph⟩ := dead task present
      refine ⟨.killed,trivial,⟨⟨⟨task,work,present,ph⟩,?_⟩,by simp [taskResume?,present,ph]⟩⟩
      intro _ q entry wait row stopped
      cases Option.some.inj (present.symm.trans row)
      cases ph.symm.trans stopped
  have saved : taskResume? s tid = some (entryView e) := by simp [taskResume?,entryView,was,blocked]
  have bytes (addr) : taskByte u tid addr = taskByte s tid addr := by
    simp only [taskByte,found,was,Option.bind_eq_bind,Option.bind_some,sid,KernelData.space?,spaces,back]
  obtain ⟨«slots»,table,channels⟩ := rows.setup (old.2.1 _ saved).1 (SetupChannels.of_row old.2.1 saved)
  have origin {r} (shown : taskResume? u tid = some r) : ResumeOrigin s tid r := by
    rcases phase with ⟨v,ph⟩ | ph | ⟨code,ph⟩
    · have after_ : taskResume? u tid = some (contextView (e.complete v)) := by simp [taskResume?,found,ph,contextView]
      exact Option.some.inj (after_.symm.trans shown) ▸ .completed e v saved
    · have after_ : taskResume? u tid = some (entryView e) := by simp [taskResume?,found,ph,entryView]
      exact Option.some.inj (after_.symm.trans shown) ▸ .saved saved
    · have after_ : taskResume? u tid = some (entryView e) := by simp [taskResume?,found,ph,entryView]
      exact Option.some.inj (after_.symm.trans shown) ▸ .saved saved
  have ctx {r} (shown : taskResume? u tid = some r) := (privconst% ProvableZdr.Gate.Proof.Sub.ChildSetup.ScheduledReporter
    ProvableZdr.Gate.Proof.Sub.ChildSetup.reporterContext) old bytes (origin shown)
  have region : ∀ q, taskResume? u tid = some q → InRegion u tid failPcs failWrappers q := fun _ shown => (ctx shown).2.1
  have load : ReporterLoad u tid p := fun _ shown => (ctx shown).2.2
  refine ⟨.reporter j,rfl,⟨⟨⟨region,load⟩,?_⟩,?_,load⟩⟩
  · intro _ q ent wait row stopped
    cases Option.some.inj (found.symm.trans row)
    rcases phase with ⟨v,ph⟩ | ph | ⟨code,ph⟩
    · cases ph.symm.trans stopped
    · obtain ⟨rfl,rfl⟩ := Task.Phase.blocked.inj (ph.symm.trans stopped)
      exact .inr ⟨ip,nr,file,(«slots» _).trans slot,rfl⟩
    · cases ph.symm.trans stopped
  · intro q shown
    exact ⟨table,.inr (.inr (.inr (region q shown))),channels.cwd,channels.input,channels.output,channels.status,channels.flag⟩

/-- Resume the actual blocked reporter. Its saved return identifies the reporter
phase and its original descriptor pins the status pipe throughout the retry. -/
theorem child_marker_resume {h s w u tid task e wait a es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (gate : childExecutable s tid ≠ some 4) (was : s.external.task? tid = some task)
    (blocked : task.phase = .blocked e wait) (nr : Engine.syscallNumber e.context = 1)
    (step : Engine.step P s (.resume tid a) = .next u es) : ChildTrack rules (h ++ [⟨s,.resume tid a,u,es⟩]) u := by
  apply extend (e := ⟨s,.resume tid a,u,es⟩) src.extra.childTrack step
    (headerNoChild_step_of_run inv src.machine src.prefixMachine src.extra.transfers src.extra.childTrack.1
      (fun _ impossible => nomatch impossible) step)
  · intro _ _ _ _ seen
    exact (other (Contracts.Attempt.call_resume (e := ⟨s,.resume tid a,u,es⟩) rfl seen).1.symm).elim
  intro who pre f tail p ph cut birth live walk index _
  obtain rfl := Option.some.inj (index.symm.trans (TaskBound.of_domain inv.endpoint.refined.lifetime.domain _ _ other was))
  rcases walk.last.1.2 gate task e wait was blocked with ⟨_,num,_⟩ | ⟨ip,_,file,slot,rfl⟩
  · cases nr.symm.trans num
  have saved : taskResume? s who = some (entryView e) := by simp [taskResume?,entryView,was,blocked]
  obtain ⟨j,rfl⟩ := reporter_of_saved (n := 1) walk.last saved (by simp [ip]) nr (by decide) (by decide) gate
  rcases reporterState_of_walk inv src other cut birth live walk with outside | state
  · rcases outside task was with engine | ⟨_,gone⟩
    · exact (gate engine).elim
    · cases blocked.symm.trans gone
  have pkt := markerWriteEntry walk.last state.2.1.2 saved nr
  exact markerRetryRow walk.last was blocked ip nr slot
    (MarkerRetry.run src other gate was blocked pkt (.of_descriptor slot) step)

end ProvableZdr.Gate.Proof.Sub.ChildSetup
