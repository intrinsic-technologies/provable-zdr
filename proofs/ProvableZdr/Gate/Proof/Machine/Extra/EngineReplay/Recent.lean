import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Archive
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser

/-- The last physical edge selected this child. An open, uncut observer then
gets its output either from this exec or from this final retained edge. -/
def LastSelected (h : List Edge) (s : KernelState) (tid : Tid) : Prop :=
  ∃ pre last, h = pre ++ [last] ∧ s = last.after ∧ ChildSink.selected tid last = true

theorem Recorded.lastOutput {h j i q run joint} (record : Recorded h i q run joint)
    (open_ : q.finishAt = none) (current : Current h i q run.tid) (last : LastSelected h j run.tid) :
    sinkAtEnd run.sink (Llama2c.pipeBytes joint run.sink) run.steps = Llama2c.pipeBytes j run.sink := by
  obtain ⟨pre,e,rfl,rfl,picked⟩ := last
  have proj := record.projection
  obtain ⟨child,input,output⟩ := record.channels
  have uncut := current.2.2
  unfold childProjection at proj
  simp only [child,input,output,Option.bind_eq_bind,Option.bind_some,uncut,Option.getD_none] at proj
  have earlier : q.beginAt < pre.length := by
    apply Classical.byContradiction
    intro late
    have empty : attemptEdges (history (pre ++ [e])) q = [] := by
      apply List.drop_eq_nil_iff.mpr
      simp [open_]; omega
    rw [empty] at proj
    contradiction
  have window := window_snoc (e := e) open_ open_ rfl earlier
  rw [window,List.dropWhile_append] at proj
  generalize before : (attemptEdges (history pre) q).dropWhile (fun x => !executed x run.tid) = xs at proj
  cases xs with
  | nil =>
    cases committed : executed e run.tid
    · simp [committed,guard] at proj
      contradiction
    · simp [committed] at proj
      have start : some e.after = run.jointStart := congrArg ChildRun.jointStart proj
      have steps : [] = run.steps := congrArg ChildRun.steps proj
      rw [← Option.some.inj (start.trans record.started),← steps]
      rfl
  | cons old tail =>
    simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,List.cons_append,Option.pure_def,Option.some.injEq] at proj
    have steps := congrArg ChildRun.steps proj
    change (tail ++ [e]).filter (ChildSink.selected run.tid) = run.steps at steps
    simp [← steps,sinkAtEnd,picked]

end ProvableZdr.Gate.Proof.Extra.EngineReplay
