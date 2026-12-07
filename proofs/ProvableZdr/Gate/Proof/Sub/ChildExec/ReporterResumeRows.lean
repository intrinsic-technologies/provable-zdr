import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterReplyRows
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildMarkerRetry
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalWriter

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open Sub.SealSite.ChildGate

private theorem pending_write_quiet {tid status edge c}
    (called : edge.call = some c) (who : c.tid = tid) (nr : c.nr = 1) (count : c.args.arg3 = 1)
    (pending : c.result = none) : preExecObservation tid status edge = none := by
  have noExec := Sub.PhaseWindows.write_not_executed (tid := tid) called nr
  cases cf : edge.callFile c with
  | none => simp [preExecObservation,noExec,called,who,nr,count,cf,guard]
  | some file =>
    by_cases pipe : (file.target == .pipe status) = true <;>
      simp [preExecObservation,noExec,called,who,nr,count,cf,pipe,pending,guard,bind,Option.bind] <;> rfl

/-- A retry uses the pipe description retained by the wait. A parked one-byte
return records the marker; an interrupted or still-blocked write has no result. -/
theorem own_resume {h s u tid p j xs answers es t e wait} (src : SourceFacts h s) (other : tid ≠ pid1)
    (inside : ¬ Outside s tid) (held : Holds rules tid p (.reporter j) s)
    (state : ReporterState s tid p) (old : Positions s tid p.status xs)
    (was : s.external.task? tid = some t) (blocked : t.phase = .blocked e wait)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    Positions u tid p.status (xs ++ [⟨s,.resume tid answers,u,es⟩]) := by
  let edge : Edge := ⟨s,.resume tid answers,u,es⟩
  have gate : childExecutable s tid ≠ some 4 := fun eq => inside (fun _ _ => .inl eq)
  have saved : taskResume? s tid = some (entryView e) := by simp [taskResume?,was,blocked,entryView]
  rcases held.1.2 gate _ _ _ was blocked with ⟨pause,_,rfl⟩ | ⟨file,nr,fd,named,rfl⟩
  · have same := (pause_resume_row held src.machine was blocked step).2.1
    intro r hr
    cases Option.some.inj ((same.trans saved).symm.trans hr)
    change Row tid p.status _ _ (place e.returnPoint.rip.toNat)
    rw [pause]
    trivial
  · have pkt := markerWriteEntry held state.2.1.2 saved nr
    have open_ := KfSigkill.openFile_of_descriptor named (held.2.1 _ saved).2.2.2.2.2.1
    have empty := old _ saved
    change Row tid p.status xs (entryView e) (place e.returnPoint.rip.toNat) at empty
    rw [pkt.rip] at empty
    change firstPreExecOutcome tid p.status xs = none at empty
    rcases markerRetryRaw src other inside held state was blocked step with gone | ⟨_,_,_,b,now,_,phase⟩
    · intro r hr
      cases found : u.external.task? tid with
      | none => simp [taskResume?,found] at hr
      | some task =>
        obtain ⟨w,ph⟩ := gone task found
        simp [taskResume?,found,ph] at hr
    · let c (value : Option Int) : Call := ⟨tid,1,Engine.syscallArguments e.context,value⟩
      have fileAt (result) : edge.callFile (c result) = some (Llama2c.pipeFile p.status 1) := by
        simpa [edge,Edge.callFile,was,blocked,Task.heldWait,Wait.references] using open_
      have pending (call : edge.call = some (c none)) (r : Resume) (same : r = entryView e) :
          Row tid p.status (xs ++ [edge]) r (place r.pc) := by
        subst r
        change Row tid p.status _ _ (place e.returnPoint.rip.toNat)
        rw [pkt.rip]
        change firstPreExecOutcome tid p.status (xs ++ [edge]) = none
        exact (quiet_snoc (pending_write_quiet call rfl rfl pkt.count rfl)).trans empty
      intro r hr
      rcases phase with ⟨value,ph⟩ | ⟨reason,ph⟩ | ⟨code,ph,_⟩
      · have end_ : taskResume? u tid = some (contextView (e.complete value)) := by simp [taskResume?,now,ph,contextView]
        cases Option.some.inj (end_.symm.trans hr)
        apply completed_rows held old saved
        intro _ one
        subst value
        have called : edge.call = some (c (some 1)) := by
          simp [edge,Edge.call,was,blocked,now,ph,nr,Contracts.Attempt.complete_rax,c]
        exact marker_allows empty (Sub.PhaseWindows.marker_record called rfl rfl pkt.count (fileAt _) rfl rfl)
      · apply pending (by simp [edge,Edge.call,was,blocked,now,ph,nr,c]) r
        simpa [taskResume?,now,ph,entryView] using hr.symm
      · apply pending (by simp [edge,Edge.call,was,blocked,now,ph,nr,c]) r
        simpa [taskResume?,now,ph,entryView] using hr.symm

end ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit
