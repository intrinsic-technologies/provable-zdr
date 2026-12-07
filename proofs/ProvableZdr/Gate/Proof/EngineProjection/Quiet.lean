import ProvableZdr.Gate.Proof.Machine.Invariant
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.IO
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Observer
import ProvableZdr.Gate.Proof.Machine.Cut.Arrival
import ProvableZdr.Gate.Proof.NotifyEdge
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRun

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude Extra.EngineReplay

/-- On a call-free child turn, only a pipe append or an exit event could extend the
received history once the VSOCK and NSM observations are silent. -/
private theorem noCallQuiet {h s d u es tid} (actorAt : (Edge.mk s d u es).actor = some tid)
    (child : tid ≠ pid1) (frame : ChildFrame ⟨s,d,u,es⟩)
    (noCall : (Edge.mk s d u es).call = none) (pipes : u.external.pipes = s.external.pipes)
    (noExit : ∀ pid st, Event.exit pid st ∉ es) : NoEmission h s d u es := by
  obtain ⟨out,log⟩ := frame.isolated
  have ns := nsm_silent (e := ⟨s,d,u,es⟩) log
  obtain ⟨mon,sock⟩ := call_free_monitor (h := h) noCall out log
  refine ⟨out,ns,?_,sock,mon⟩
  have bytes (p : PipeId) : Llama2c.pipeBytes u p = Llama2c.pipeBytes s p := by
    simp only [Llama2c.pipeBytes,KernelData.pipe?,pipes]
  have «ends» (e : Event) (mem : e ∈ es) : (match e with
      | .exit pid st => some (pid,st)
      | _ => none) = none := by
    cases e <;> first | rfl | exact absurd mem (noExit _ _)
  cases fd : descriptorFile? s tid 1 with
  | none =>
    simp [rxAt,received,List.filterMap_append,noCall,actorAt,ns,fd,child,
      bind,Option.bind,guard,failure,Alternative.failure]
    all_goals exact «ends»
  | some f =>
    cases target : f.target <;>
      simp [rxAt,received,List.filterMap_append,noCall,actorAt,ns,fd,target,child,bytes,
        bind,Option.bind,guard,failure,Alternative.failure]
    all_goals exact «ends»

theorem quietChildFacts {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (turn : engineTurn s d = true) (step : Engine.step P s d = .next u es)
    (frame : ChildFrame ⟨s,d,u,es⟩) (quiet : NoEmission h s d u es) : ChildFacts h w ⟨s,d,u,es⟩ := by
  have before := edgeFactsBefore inv src step
  have target := MachineInv.step_local inv src step before
  have arrived := Cut.cut_arrival_wired inv src.machine target step quiet
  have endAt := (effect_machine_fields inv src.machine target step quiet arrived).1.endpoint
  exact ⟨frame, fun _ seen => childCaller turn seen, before.complete target.engineSockets,
    endAt.monitor, endAt.memory, endAt.overflow, endAt.refined,
    endAt.pid1Quiet, endAt.pid1Process, endAt.noKvm⟩

/-- An accepted instruction leaves the event list empty or reports its synchronous trap. -/
private theorem instructionEvents {s u tid i es} (mi : MachineInv s) (current : s.external.current = some tid)
    (step : Engine.step P s (.run i) = .next u es) : es = [] ∨ ∃ trap, es = [.trap tid trap] := by
  simp only [Engine.step,current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false] at step
  cases user : s.external.userExecution? tid with
  | none => simp [user] at step
  | some task =>
    simp only [user] at step
    cases ran : Attempt.run P s task i <;> simp only [ran] at step
    case reject => contradiction
    case gap => contradiction
    case completed => cases step; exact .inl rfl
    case syscall next =>
      cases caller : next.external.userExecution? tid with
      | none => rw [caller] at step; contradiction
      | some nextTask => rw [caller] at step; cases step; exact .inl rfl
    case trap trap mid =>
      cases reached : mid.external.taskAt? tid with
      | none => rw [reached] at step; contradiction
      | some ref =>
        rw [reached] at step
        exact .inr ⟨trap,(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.KernelEffects
          ProvableZdr.Gate.Proof.Extra.EngineReplay.trapEvents) mi task ran ref step⟩

/-- Instructions leave the gate cursor and both observed histories in place, including
when the CPU entered the kernel or delivered a synchronous trap. -/
theorem acceptedRun {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (turn : engineTurn s (.run i) = true) (step : Engine.step P s (.run i) = .next u es) :
    ChildFacts h w ⟨s,.run i,u,es⟩ := by
  cases cur : s.external.current with
  | none => simp [engineTurn,actor,cur] at turn
  | some tid =>
    have image : EngineAt s tid := by simpa [EngineAt,engineTurn,actor,cur] using turn
    have frame := runFrame src.machine image.1 cur step
    apply quietChildFacts inv src turn step frame
    apply noCallQuiet (s := s) (d := .run i) (u := u) (es := es) cur image.1 frame rfl (Sub.KfFields.SinkRun.run_pipes src.machine step)
    rcases instructionEvents src.machine cur step with rfl | ⟨trap,rfl⟩ <;> simp

/-- A scheduler turn leaves the child's pipes intact and emits no exit or device events. -/
theorem acceptedSchedule {h s w tid u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (turn : engineTurn s (.schedule tid) = true) (step : Engine.step P s (.schedule tid) = .next u es) :
    ChildFacts h w ⟨s,.schedule tid,u,es⟩ := by
  have image : EngineAt s tid := by simpa [EngineAt,engineTurn,actor] using turn
  have frame := scheduleFrame src.machine step
  apply quietChildFacts inv src turn step frame
  apply noCallQuiet rfl image.1 frame rfl (Sub.KfFields.SinkRun.schedule_pipes src.machine step)
  simp [scheduleEvents src.machine step]

end ProvableZdr.Gate.Proof.EngineProjectionCases
