import ProvableZdr.Gate.Contracts.Wire.Decision
import ProvableZdr.Gate.Contracts.Wire.ScheduleWire
import ProvableZdr.Gate.Proof.NetworkControl
import LinuxUserProofs.VM.Decisions

namespace ProvableZdr.Gate.Proof.GateCase
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Control

private theorem schedule_region {h s ctx start count byte} (old : StosRegion h ctx start count byte) :
    StosRegion (h ++ [scheduleEdge s]) ctx start count byte := by
  rcases old with direct | record | ⟨site,dst,pre,entry,tail,original,split,saved,pc,run,selected,base,len,value,live⟩
  · exact .inl direct
  · exact .inr (.inl record)
  · refine .inr (.inr ⟨site,dst,pre,entry,tail ++ [scheduleEdge s],original,by simp [split],saved,pc,run,
      selected,base,len,value,?_⟩)
    intro e member i ran active
    rcases List.mem_append.mp member with earlier | last
    · exact live e earlier i ran active
    · obtain rfl := List.mem_singleton.mp last
      contradiction

private theorem schedule_scrub {h s} (old : ScrubProgress h s) : ScrubProgress (h ++ [scheduleEdge s]) s := by
  let e := scheduleEdge s
  constructor
  · intro ctx present pc
    obtain ⟨start,count,byte,p⟩ := old.stos ctx present pc
    exact ⟨start,count,byte,schedule_region p.region,p.fixedPositive,p.forward,p.fillByte,p.lower,
      p.remaining,p.noWrap,p.observed,p.nextReadable,p.readableRest⟩
  · intro pre z tail split peer ctx found pc start count byte progress
    rcases List.eq_nil_or_concat tail with rfl | ⟨prior,last,rfl⟩
    · obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp split
      exact progress.observed
    · have eq : h ++ [e] = (pre ++ z :: prior) ++ [last] := by
        simpa only [List.concat_eq_append,List.append_assoc,List.cons_append] using split
      exact old.peer pre z prior (List.append_singleton_inj.mp eq).1 peer ctx found pc start count byte progress
  · rintro (now | ⟨z,member,paused⟩)
    · exact old.terminal (.inl now)
    · rcases List.mem_append.mp member with earlier | last
      · exact old.terminal (.inr ⟨z,earlier,paused⟩)
      · obtain rfl := List.mem_singleton.mp last; exact old.terminal (.inl paused)
  · intro cut
    exact (old.pauseGuard cut).silent (e := scheduleEdge s) rfl rfl rfl rfl

private theorem schedule_refined {h s w}
    (inv : Invariant installed h s w) (wire : WireRefinement installed h s w)
    (step : Engine.step P s (.schedule pid1) = .next s []) :
    Refinement installed (h ++ [scheduleEdge s]) s w := by
  let e := scheduleEdge s
  let old := inv.endpoint.refined
  have hold := schedule_frame h s
  refine ⟨fun _ => wire_schedule wire,?_,?_,?_,?_⟩
  · apply Successor.attempts_quiet (e := e) old.attempts rfl
    · change (monAt installed (h ++ [scheduleEdge s])).attempts = _
      rw [hold.mon]
    · rfl
    · intro _; rfl
    · intro tid gt
      have ne : pid1 ≠ tid := by rintro rfl; contradiction
      simp [e,childSelected,ne]
    · rfl
    · intro _; rfl
    · intro _; rfl
  · apply Successor.machine_of_layout (Successor.image_no_store (e := e) old.machine.images rfl)
      (schedule_scrub old.machine.scrub) old.machine.dispatcher old.machine.privateWrites
      old.machine.backingPages old.machine.syscall
    intro user
    rcases old.machine.control user with gate|live
    · exact .inl gate
    · exact .inr (live.peer (by intro i impossible; contradiction) step)
  · constructor
    · simpa only [ActiveKillTarget,hold.mon] using old.kill.call
    · simpa only [ActiveKillTarget,hold.mon] using old.kill.syscall
    · simpa only [ActiveKillTarget,hold.mon] using old.kill.pending
  · exact old.lifetime.advance (e := e) rfl (fun _ found => found) (fun _ found => found) old.lifetime.parent

private theorem schedule_cuts {h s w} (ep : Endpoint installed h s w) :
    MachineCuts installed (h ++ [scheduleEdge s]) s w := by
  have hold := schedule_frame h s
  refine ⟨?_,?_,?_,ep.memory.paused,?_,ep.memory.createOpen.frame id rfl (by rw [hold.mon]),
    SendPendingCut.frame ep.memory.sendPending (by rw [hold.mon]), ep.memory.lowPagesClear⟩
  · simpa only [hold.inputs,hold.mon] using ep.memory.record
  · simpa only [hold.inputs] using ep.memory.serving
  · simpa only [hold.mon] using ep.memory.send
  · intro ctx
    exact (ep.memory.terminalPause ctx).frame rfl (by rw [hold.mon]) (by rw [hold.mon])

private theorem schedule_overflow {h s w} (ep : Endpoint installed h s w) :
    OverflowCleanup installed (h ++ [scheduleEdge s]) s := by
  rintro ⟨e,member,late⟩
  rcases List.mem_append.mp member with earlier | last
  · rw [(schedule_frame h s).mon]
    exact ep.overflow ⟨e,earlier,late⟩
  · obtain rfl := List.mem_singleton.mp last
    obtain ⟨_,_,call,_⟩ := late
    contradiction

/-- A successful schedule of the current PID 1 records one decision while
keeping its registers, pending operations, frame plan and sources. -/
theorem schedule_current {h s w task} (inv : Invariant installed h s w) (hist : h ≠ [])
    (cur : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .user ∨ ∃ entry, task.phase = .syscall entry) : Quiet h s w (.schedule pid1) := by
  let e := scheduleEdge s
  have step := VM.engine_schedule_current (p := P) cur found phase
  have shape : ModelFileShape s.external.fileSystem := by
    cases inv.reached with
    | boot => contradiction
    | @snoc pre before d _ es _ _ => exact shape_after (inv.edges ⟨before,d,s,es⟩ (by simp)).files
  have call : e.call = none := rfl
  have edge : EdgeFacts installed e := by
    refine ⟨onlyModelFile_of_frame shape ⟨rfl,fun _ _ _ _ => rfl⟩,inv.endpoint.sockets,inv.endpoint.sockets,?_,?_,?_⟩
    · intro id; change ttyWritten s s id = []; unfold ttyWritten; cases s.external.tty? id <;> simp
    · simp [call]
    · intro _ ex; contradiction
  have facts : ChildFacts h w e := ⟨.other rfl rfl,by simp [call],edge,
    (schedule_frame h s).mon ▸ inv.endpoint.monitor,schedule_cuts inv.endpoint,schedule_overflow inv.endpoint,
    schedule_refined inv (inv.endpoint.refined.wire hist) step,
    inv.endpoint.pid1Quiet,inv.endpoint.pid1Process,inv.endpoint.noKvm⟩
  unfold Quiet
  rw [step]
  exact ⟨child_effect inv facts,by simp [planned,framesAt,sessionFrames,vsockOut],
    congrArg Prod.fst (nsm_silent (e := e) rfl)⟩

end ProvableZdr.Gate.Proof.GateCase
