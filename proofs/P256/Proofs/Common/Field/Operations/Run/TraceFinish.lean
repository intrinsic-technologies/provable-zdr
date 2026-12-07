import Crypto.TraceWeaken
import P256.Proofs.Common.Field.Operations.Run.Trace

namespace P256.Proofs.Common.Field

syntax "trace_advance_finish" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| trace_advance_finish $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    `(tactic| (
      apply _root_.Crypto.TracedBlock.finishWith
      intro s s' _ hH
      refine ⟨?_, ?_, ?_, ?_⟩
      · x86_norm [$ls,*]
        all_goals (try (repeat constructor <;> rfl))
      · x86_norm [$ls,*]
        all_goals (try (repeat constructor <;> rfl))
      · intro i; cases i <;> x86_norm [$ls,*]
        all_goals (try (repeat constructor <;> rfl))
      · x86_norm [$ls,*]
        all_goals (try (repeat constructor <;> rfl))))

end P256.Proofs.Common.Field
