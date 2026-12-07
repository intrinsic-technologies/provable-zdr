import Crypto.BlockRows
import Crypto.TraceWeaken
import Hkdf.Proofs.Common.Field.Operations.Run.Compose

namespace Hkdf.Proofs.Common.Field
open X86 X86.Machine X86.UserProcess X86Proofs

/-- Register an HKDF block's first instruction using its actual raw precondition. -/
macro "trace_advance_begin " step:term " using " row:term : tactic => `(tactic| (
  refine _root_.Crypto.TracedBlock.startWithGuard ?k $step ?sub ?pre ?av ?next ?linked
  try (case sub => x86_sub)
  try (case pre => intro s hP; first
    | exact hP.rip | exact ⟨hP.rip⟩ | exact hP | exact hP.1
    | (refine LoadPre.of_holds (Effect.start_holds s) (Effect.start_obs s) hP.rip (by x86_addr_obs) ?_
       x86_norm; x86_frame)
    | (refine StorePre.of_holds (Effect.start_holds s) (Effect.start_obs s) hP.rip (by x86_addr_obs) ?_ ?_ <;> x86_norm <;> x86_frame))
  try (case av => intro _ _; x86_avoid)
  try (case next => intro _ _; x86_norm; assumption)
  case linked =>
    intro s pre ready guard
    apply $row s ?_ ready guard
    first | exact pre.rip | exact pre | exact pre.1 | exact guard.rip | exact guard
  case' k => x86_norm))

macro "trace_advance_then " step:term " using " row:term : tactic => `(tactic| (
  refine _root_.Crypto.TracedBlock.continueWithGuard ?k $step ?loc ?sub ?full ?mid ?linked
  try (case loc => x86_local)
  try (case sub => x86_sub)
  try (case full => x86_full)
  try (case mid => advance_mid)
  case linked =>
    intro s t pre held ready guard
    apply $row t ?_ ready guard
    first | exact guard.rip | exact guard | exact guard.1 | exact held.rip_of (by x86_norm <;> rfl)
  case' k => x86_norm))

syntax "trace_advance_finish" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| trace_advance_finish $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    `(tactic| (
      apply _root_.Crypto.TracedBlock.finishWith
      intro s t _ held
      refine ⟨?_, ?_, ?_, ?_⟩
      · x86_norm [$ls,*] <;> try (repeat constructor <;> rfl)
      · x86_norm [$ls,*] <;> try (repeat constructor <;> rfl)
      · intro i; cases i <;> x86_norm [$ls,*] <;> try (repeat constructor <;> rfl)
      · x86_norm [$ls,*] <;> try (repeat constructor <;> rfl)))

end Hkdf.Proofs.Common.Field
