import ProvableZdr.Gate.TraceProofs.TerminalTail
import ProvableZdr.Gate.Proof.FaithfulFacts

/-! Construct a finite solo execution from local selected decisions and peer frames. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser ProvableZdr.Gate.Proof

private theorem append_edges {s mid u : KernelState} {xs ys : List Edge}
    (a : AdmittedEdges s xs mid) (b : AdmittedEdges mid ys u) : AdmittedEdges s (xs ++ ys) u := by
  induction xs generalizing s with
  | nil => subst mid; exact b
  | cons e xs ih => exact ⟨a.1,a.2.1,ih a.2.2⟩

/-- Concrete solo decisions for one selected joint edge. A solo schedule can restore
a saved context before the matched decision. A silent selected joint schedule needs
no solo step. After an observed solo exit, the ordinary terminal cases stutter. -/
inductive EdgeMatch (tid : Tid) (left right : PipeId) (seen : List Event) (j : Edge) :
    KernelState → List Edge → KernelState → Prop where
  | paired {s u events} (actual : Engine.step P s j.decision = .next u events)
      (same : SameChildStep tid left right j ⟨s,j.decision,u,events⟩) :
      EdgeMatch tid left right seen j s [⟨s,j.decision,u,events⟩] u
  | schedule (s) (decision : j.decision = .schedule tid) (silent : j.events = [])
      (queue : Llama2c.pipeBytes j.before left = Llama2c.pipeBytes j.after left) :
      EdgeMatch tid left right seen j s [] s
  | terminal (s) {status} (prior : .exit tid.toProcessId status ∈ seen)
      (site : ChildTerminal j.before j.decision tid left status) :
      EdgeMatch tid left right seen j s [] s
  | install {s u es final} (actual : Engine.step P s (.schedule tid) = .next u [])
      (queue : Llama2c.pipeBytes s right = Llama2c.pipeBytes u right)
      (next : EdgeMatch tid left right seen j u es final) :
      EdgeMatch tid left right seen j s (⟨s,.schedule tid,u,[]⟩ :: es) final

theorem EdgeMatch.admitted {tid left right seen j s es u} (m : EdgeMatch tid left right seen j s es u) :
    AdmittedEdges s es u := by
  induction m with
  | paired actual _ => exact ⟨rfl,actual,rfl⟩
  | schedule | terminal => rfl
  | install actual _ _ ih => exact ⟨rfl,actual,ih⟩

theorem EdgeMatch.attach {tid left right seen j s es u} (m : EdgeMatch tid left right seen j s es u)
    (selected : ChildSink.selected tid j = true) (step : Engine.step P j.before j.decision = .next j.after j.events)
    {prior jointTail soloTail}
    (tail : ReplayAlignment tid left right (prior ++ j.events) (seen ++ es.flatMap Edge.events) jointTail soloTail) :
    ReplayAlignment tid left right prior seen (j :: jointTail) (es ++ soloTail) := by
  induction m with
  | paired _ obs => exact .paired obs (by simpa using tail)
  | schedule _ decision silent queue => exact .jointSchedule ⟨decision,silent,queue⟩ (by simpa [silent] using tail)
  | terminal _ code site =>
    apply align_terminal_prefix [j] code
    · simpa using site
    · simpa using selected
    · simpa using step
    · simpa using tail
  | install actual queue _ ih => exact .soloSchedule ⟨rfl,rfl,queue⟩ (ih (by simpa using tail))

/-- The chronological event condition at an endpoint. A shortened joint prefix
may be missing the one solo exit precisely when the last selected state commits it. -/
inductive EndEvents (tid : Tid) (unfinished : Bool) (joint solo : List Edge) : Prop where
  | same (events : joint.flatMap Edge.events = solo.flatMap Edge.events)
  | pending {last status} (cut : unfinished = true) (edge : joint.getLast? = some last)
      (extra : solo.flatMap Edge.events = joint.flatMap Edge.events ++ [.exit tid.toProcessId status])
      (unseen : .exit tid.toProcessId status ∉ joint.flatMap Edge.events)
      (committed : ((last.after.external.task? tid).bind (fun t => t.exitWork.map (·.status))) = some status ∨
        ∃ proc, last.after.external.process? tid.toProcessId = some proc ∧
          (proc.groupExit = some status ∨ proc.exitStatus = some status ∨ proc.leaderExitStatus = some status))

theorem EndEvents.observer {tid unfinished joint solo} (ending : EndEvents tid unfinished joint solo) :
    replayEvents tid unfinished joint solo = true := by
  cases ending with
  | same events => simp [replayEvents,events]
  | @pending last status cut edge extra unseen committed =>
    have different : joint.flatMap Edge.events ≠ joint.flatMap Edge.events ++ [.exit tid.toProcessId status] := by
      intro h
      have n := congrArg List.length h
      simp at n
    rcases committed with task | ⟨proc,found,group | code | leader⟩ <;>
      simp_all [replayEvents] <;> split <;> simp_all <;>
      (rename_i foundExit; obtain ⟨e,member,event⟩ := foundExit; exact unseen e member event)

end ProvableZdr.Gate.FrameProofs
