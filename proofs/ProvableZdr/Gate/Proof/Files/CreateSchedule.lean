import ProvableZdr.Gate.Proof.Files.ForkHistory
import ProvableZdr.Gate.Proof.Files.OpenMetadata
import ProvableZdr.Gate.Proof.Files.GeneratedFrame
import ProvableZdr.Gate.Proof.Files.OutsideTask

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- A postcondition at every accepted successor of a task decision. -/
def OnNext (post : KernelState → List Event → Prop) : Step.Result → Prop
  | .next u es => post u es
  | _ => True

/-- With only PID 1 live, scheduling can retain its state, select PID 1 as the
current task, or restore one saved context and enter signal delivery. -/
theorem single_schedule_cases (post : Tid → KernelState → List Event → Prop) {s u : KernelState} {tid es}
    (single : VM.OnlyTask s pid1) (process : Pid1ProcessFacts s.external)
    (same : post pid1 s []) (selected : post pid1 {s with external.current := some pid1} [])
    (incoming : ∀ (ref : KernelData.TaskAt s.external pid1) (ctx : Machine.ThreadContext)
      (interrupted : Option (BitVec 64 × Errno)),
      let k := ({s.external with current := some pid1} : KernelData).setTask pid1 {ref.task with phase := .user}
      OnNext (post pid1) (Engine.deliverSignals P {ctx.installUser s with external := k} pid1 [] interrupted))
    (step : Engine.step P s (.schedule tid) = .next u es) : post tid u es := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  suffices covers : OnNext (post tid) (Engine.schedule P s tid) by rwa [step] at covers
  unfold Engine.schedule
  simp only [Id.run]
  cases lookup : s.external.taskAt? tid with
  | none => trivial
  | some ref =>
    have who := single tid ref.task (Option.get_mem ref.present)
    subst tid
    dsimp only
    obtain ⟨init,found,group,running,_⟩ := process.task
    have original : ref.task = init := Option.some.inj ((show s.external.task? pid1 = some ref.task from Option.get_mem ref.present).symm.trans found)
    obtain ⟨p,atGroup,noExit,_,_⟩ := process.group
    have notExiting : (s.external.process? ref.task.process).bind (·.groupExit) = none := by rw [original,group,atGroup]; exact noExit
    have active : ref.task.exitWork = none := original ▸ running
    cases cur : s.external.current with
    | none =>
      simp only [Option.none_beq_some,Bool.false_eq_true,ite_false,notExiting,active,Option.isNone_none,
        Option.isSome_none,Bool.and_true]
      repeat' first | exact selected | exact incoming ref _ _ | trivial | split
    | some target =>
      by_cases eq : target = pid1
      · subst target
        simp only [BEq.rfl,ite_true]
        cases ref.task.phase <;> first | trivial | exact same
      · have absent : s.external.task? target = none := by
          cases found : s.external.task? target with
          | none => rfl
          | some t => exact (eq (single _ _ found)).elim
        simp only [show (some target == some pid1) = false by simp [eq],Bool.false_eq_true,ite_false,absent]
        repeat' first | trivial | split

end ProvableZdr.Gate.Proof.Files
