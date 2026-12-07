import Hkdf.Proofs.Common.Field.Operations.Run.Trace

namespace Hkdf.Proofs.NewExpand.Expand.Finalize
open X86 X86.Machine X86.UserProcess X86Proofs

/-- Keep the exact number of raw instructions in blocks whose physical rows are paired separately. -/
private theorem countRow [Bindings] {pc : BitVec 64} {bytes : List UInt8} {guard : RamState → Prop} {effect : RamState → Effect}
    (step : StepEffect guard (codeRange pc bytes) effect) :
    ∀ s : RamState, s.RIP = pc → ReadyToStep s → guard s → _root_.Crypto.DecodedWithin (fun _ => some []) s (effect s) :=
  (_root_.Crypto.BlockRow.ignore [_root_.Crypto.BlockRow.ofStep pc step]).checked _ (List.mem_singleton_self _)

macro "count_advance_begin " step:term : tactic =>
  `(tactic| trace_advance_begin $step using (countRow $step))

macro "count_advance_then " step:term : tactic =>
  `(tactic| trace_advance_then $step using (countRow $step))

end Hkdf.Proofs.NewExpand.Expand.Finalize
