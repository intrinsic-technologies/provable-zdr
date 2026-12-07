import ProvableZdr.Spec.Gate.Statements
import X86Proofs.Step.ReadyToStepCore
import LinuxUserProofs.Process.EngineProjection

/-! # The solo engine is ready to step at its live user turns, from engine readiness (`SoloUserCore`)

`Sub.KfFields.EngineCore.of_solo` reduces `RunCoreEngine` to `SoloUserCore`: along
the standalone launch's admitted edges, before any exit, the launched task running in user mode is
ready to step.

That is not a consequence of `Llama2c.PrefixConfined`. `AllowedIn` admits POPF/POPFQ, and POPF can set TF.
A later repairable page fault then retries with the single-step latch set, writes DR6 and kills
the engine (`Check_Debug_Traps`). So readiness is its own engine fact, `EngineUserReady`, stated
like `T1p` over every exhausted prefix of every `LaunchFor` launch. The llama2.c proof has readiness at
every engine cut (`AtThread`, `instrRel.ready`), but `T5` does not export it.

* `admitted_trace`: admitted edges with no exit are an exhausted prefix ending at their last state.
* `soloUserCore_of`: `SoloUserCore` from `EngineUserReady`. -/

namespace ProvableZdr.Gate.Proof.Sub.GenModel
open Spec Spec.Gate LinuxUser

/-- **`EngineUserReady`**: in every launch of the engine, the state of an exhausted prefix is ready
to step whenever the launched task is current in user mode. -/
def EngineUserReady : Prop :=
  ∀ {loaded tid l lim body sys user ports},
    Llama2c.LaunchFor engineElf loaded tid l lim body sys user ports →
    ∀ ds, let tr := Ladder.trace P loaded ds
      tr.ending = .exhausted → tr.state.external.current = some tid →
      (tr.state.external.task? tid).map Task.phase = some .user → X86Proofs.ReadyToStepCore tr.state

/-- `Sub.KfFields.EngineCore.SoloUserCore`, the same text: along the standalone launch's
admitted edges, before any exit, the launched task current in user mode is ready to step. -/
def SoloUserCore : Prop := ∀ {b req weights run loaded past solo},
  runqLaunch gateElf b req weights run loaded → AdmittedEdges loaded past solo →
  (∀ e ∈ past, Ladder.exitStatus? e.events = none) → solo.external.current = some run.tid →
  (solo.external.task? run.tid).map Task.phase = some .user → X86Proofs.ReadyToStepCore solo

/-- Admitted edges with no exit are an exhausted prefix of their decisions, ending at their last
state. -/
theorem admitted_trace {s solo : KernelState} {past : List Edge} (walk : AdmittedEdges s past solo)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none) :
    (Ladder.trace P s (past.map Edge.decision)).state = solo ∧
      (Ladder.trace P s (past.map Edge.decision)).ending = .exhausted := by
  induction past generalizing s with
  | nil => exact ⟨walk, rfl⟩
  | cons e es ih =>
    obtain ⟨_, step, rest⟩ := walk
    have none_ : Ladder.exitStatus? e.events = none := live e (List.mem_cons_self ..)
    have tail := ih rest (fun x hx => live x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, Ladder.trace, step, none_, Option.isSome_none, Bool.false_eq_true,
      ite_false]
    exact tail

/-- **`SoloUserCore`**, from `EngineUserReady`: the admitted solo edges are a prefix of the
launch's decisions. -/
theorem soloUserCore_of (ready : EngineUserReady) : SoloUserCore := by
  intro b req weights run loaded past solo launch walk live current phase
  obtain ⟨state, ending⟩ := admitted_trace walk live
  have r := ready launch.2.1 (past.map Edge.decision) ending (state ▸ current) (state ▸ phase)
  rwa [state] at r

end ProvableZdr.Gate.Proof.Sub.GenModel
