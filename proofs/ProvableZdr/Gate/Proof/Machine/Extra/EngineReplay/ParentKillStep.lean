import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillFrame
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitingSinkProof

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs Extra.ChildTrack

/-- The two exit codes needed when PID 1 resumes after a late kill. The last
selected child edge owned pending work. Its status must still be the status of the
surviving task and the one its group will publish. -/
def ParentKillExitStatus : Prop :=
  ∀ {h s w answers u es c i q run joint last status t work},
    Invariant installed h s w → SourceFacts h s →
    Engine.step P s (.reply answers) = .next u es →
    (Edge.mk s (.reply answers) u es).call = some c → c.tid = pid1 → c.nr = 62 →
    Recorded h i q run joint → Current h i q run.tid →
    run.steps.getLast? = some last → PendingWork run.tid last.after status →
    u.external.task? run.tid = some t → t.phase = .exiting work →
    work.status = status ∧ ((u.external.process? t.process).bind Process.groupExit).getD work.status = status

/-- The old and new tasks are in the same exit stage. The child's next reply cannot be
selected while PID 1 is current. An accepted schedule needs the sink and the exit codes. -/
private theorem parentKillExitSource {run past s u solo old t work}
    (source : NextSource run past s solo)
    (before : s.external.task? run.tid = some old) (was : old.phase = .exiting work)
    (after : u.external.task? run.tid = some t) (phase : t.phase = .exiting work)
    (away : u.external.current ≠ some run.tid) (clear : u.external.notifyingChild = none)
    (sink : ∀ last, run.steps.getLast? = some last →
      Llama2c.pipeBytes u run.sink = Llama2c.pipeBytes last.after run.sink)
    (codes : ∀ last status, run.steps.getLast? = some last → PendingWork run.tid last.after status →
      work.status = status ∧ ((u.external.process? t.process).bind Process.groupExit).getD work.status = status) :
    NextSource run past u solo := by
  have same {x} (found : u.external.task? run.tid = some x) : x = t := Option.some.inj (found.symm.trans after)
  constructor
  · intro x found live
    simp [same found,Task.exitWork,phase] at live
  · intro x found active
    rw [same found,phase] at active
    rcases active with eq | ⟨_,eq⟩ | ⟨_,eq⟩ <;> cases eq
  · exact fun pending => (away pending.selected).elim
  · intro x entry found waiting
    rw [same found,phase] at waiting
    rcases waiting with ⟨_,eq⟩ | ⟨_,eq⟩ <;> cases eq
  · intro x cause found ph
    rw [same found,phase] at ph
    cases ph
  · intro x found active
    rw [same found,phase] at active
    rcases active with eq | ⟨_,eq⟩ <;> cases eq
  · intro x w found ph
    rw [same found,phase] at ph
    cases Task.Phase.exiting.inj ph
    exact source.exitWork old work before was
  · intro last status seen _ pending e start picked _
    subst start
    refine ⟨sink last seen,.work after phase ?_,?_⟩
    · intro ans reply
      simp [ChildSink.selected,reply,clear] at picked
      exact (away picked).elim
    · intro x w found ph
      cases same found
      cases Task.Phase.exiting.inj (phase.symm.trans ph)
      exact codes last status seen pending
  · intro x found live
    simp [same found,Task.exitWork,phase] at live
  · intro x found live
    simp [same found,Task.exitWork,phase] at live

theorem advanceParentKillOfFromSource (frame : SourceImageFrame) (safe : Llama2c.PrefixConfined engineElf)
    (keeps : ParentTurnKeepsSink) (status : ParentKillExitStatus) : AdvanceParentKill := by
  intro h s w answers u es c inv src current noExec call nr step
  let e : Edge := ⟨s,.reply answers,u,es⟩
  have act : actor s (.reply answers) = some pid1 := current
  have who : c.tid = pid1 := Option.some.inj ((call_actor call).symm.trans act)
  obtain ⟨rows,active,out⟩ := parentKillMonitor inv call nr
  have kernel := parentKillFrame inv src step call who nr
  have held := src.extra.replay
  have image {tid} (other : tid ≠ pid1) : ImageStep e tid :=
    frame inv src other step (by
      intro otherCall n seen _ fork _
      cases Option.some.inj (seen.symm.trans call)
      omega)
  have peer {tid t} (other : tid ≠ pid1) (found : u.external.task? tid = some t) :
      ∃ old, s.external.task? tid = some old ∧ old.phase = t.phase := by
    have ph := (kernel.phases tid other).symm
    rw [found,Option.map_some] at ph
    exact Option.map_eq_some_iff.mp ph
  apply retainedRowsStepKill (e := e) inv held rows (fun _ found => out ▸ found)
    (fun _ _ _ _ _ _ _ hi => active _ hi) (fun _ _ _ _ _ _ hi => out.symm ▸ hi)
  · intro tid i q _ row chosen child window _ _
    rcases parentKillDeadline inv src step call who nr chosen row child with ⟨uncut,dead⟩ | cut
    · exact .inl ⟨uncut,fun live => nomatch dead.symm.trans live⟩
    · exact .inr cut
  · exact noExec
  · intro tid t other found live engine
    obtain ⟨old,prior,phase⟩ := peer other found
    have oldLive : old.exitWork = none := by simpa only [Task.exitWork,phase] using live
    have oldImage := ((image other).origin engine).resolve_right (by rw [noExec]; decide)
    refine ⟨old,prior,oldLive,oldImage,kernel.unkilled tid,fun _ => ?_⟩
    rw [← phase]
    exact engineAwayParked inv src held safe other prior oldLive oldImage
      (fun at_ => other (Option.some.inj (at_.symm.trans current)))
  · intro tid lo picked
    cases selected_actor act picked
    exact (Nat.lt_irrefl 1 lo).elim
  · intro i q run joint b req weights loaded past solo rec cur uncut launch pre source
    have lo := launch.2.1.child.1
    have other : run.tid ≠ pid1 := fun eq => by rw [eq] at lo; exact Nat.lt_irrefl 1 lo
    have skip : ChildSink.selected run.tid e = false := by
      cases picked : ChildSink.selected run.tid e with
      | false => rfl
      | true => exact (other (selected_actor act picked)).elim
    have same : appendSelected run e = run := by simp [appendSelected,skip]
    rw [same]
    refine ⟨past,solo,pre,?_⟩
    obtain ⟨_, afterFacts⟩ := Fields.Procs.step_reply inv src.machine step
    cases found : u.external.task? run.tid with
    | none => exact absentSource found afterFacts.noNotification
    | some t =>
      obtain ⟨old,prior,phase⟩ := peer other found
      cases workAt : old.exitWork with
      | none =>
        have oldImage := currentImageFromSource frame inv src rec cur prior workAt
        obtain ⟨j,a,_,_,_,_,_,_,_,record,chosen,_,ok,_⟩ :=
          held.locate _ _ other prior workAt oldImage
        cases Option.some.inj (chosen.symm.trans cur.1)
        cases Option.some.inj (record.attempt.symm.trans rec.attempt)
        have live : childLive run.tid s = true := by
          simp only [childLive,prior,Option.any_some,workAt,Option.isNone_none,Bool.true_and]
          exact ok.mpr cur.2.2
        rcases parentKillDeadline inv src step call who nr cur.1 rec.attempt rec.channels.1 with
          ⟨_,dead⟩ | ⟨cut,_⟩
        · cases live.symm.trans dead
        · cases uncut.symm.trans cut
      | some work =>
        have ph : old.phase = .exiting work := by
          cases was : old.phase <;> simp [Task.exitWork,was] at workAt
          cases workAt
          rfl
        have afterPhase := phase.symm.trans ph
        apply parentKillExitSource source prior ph found afterPhase
          (fun at_ => other (Option.some.inj (at_.symm.trans kernel.current))) afterFacts.noNotification
        · intro last atLast
          have output := current_record_sink keeps inv src rec cur prior
          simpa only [sinkAtEnd,atLast,Option.map_some,Option.getD_some,Llama2c.pipeBytes,
            KernelData.pipe?,kernel.pipes] using output.symm
        · intro last code atLast pending
          exact status inv src step call who nr rec cur atLast pending found afterPhase

end ProvableZdr.Gate.Proof.Extra.EngineReplay
