import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadCurrent
import ProvableZdr.Llama2c.Musl.Stdio.Heap
import ProvableZdr.Llama2c.CallLegs.Receipts
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Safety
import ProvableZdr.Llama2c.Game.Carry

/-! Launch-uniform budgets and interior invariants for the tokenizer's
    `fopen` and `fread` calls (`FopenCall` / `FreadCall`). The invariants
    exclude `AllocatorInterior`, so the RET transition in `ScopedHandoff.step`
    is admissible. -/

namespace ProvableZdr.Llama2c.Parts.TokenizerStdio

open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Musl.Stdio Img

/-- Launch-uniform decision budget for `fopen("/t", "rb")` (`Fopen.timerSpec l.tid`), covering shell walks, `SYS_open`, nested `malloc(1264)`, optional `SYS_close`, and timer expiries. -/
noncomputable def openBudget (l : Launch) : Nat :=
  callsBudget image "malloc" (mallocSpec (FileHeap.rule l.tid)) 0 + 683 +
    10 * armedCount l.initial.external

/-- Launch-uniform decision budget for `FreadCurrent.regularReadSpec` across all tokenizer reads (header/score/length = 4 B, piece ≤ 27 B), matching `FreadCall.tokFreadToCut` with limit 27. -/
noncomputable def readBudget (l : Launch) : Nat :=
  callsBudget image "fread" Llama2c.BuildTokenizer.Machine.FreadCurrent.regularReadSpec 27 + 1 +
    armedCount l.initial.external

/-- Interior invariant for a scoped open/close subcall: tracks `PhysicalFacts`, `KernelFacts`, and `WalkReceipts` at `ds ++ p` (partially applied to `(l, ds)` to match `List Decision → State image → Prop`; omits `AllocatorInterior` so the RET step in `ScopedHandoff.step` is admissible). -/
def openInvariant (l : Launch) (ds : List Decision)
    (p : List Decision) (y : State image) : Prop :=
  Calls.AllocatorReplies.PhysicalFacts l y.machine ∧
  KernelFacts l y.machine ∧
  CallLegs.WalkReceipts l (ds ++ p) ds (ds ++ p)

/-- Interior invariant for a scoped `fread` subcall: tracks `PhysicalFacts` and `KernelFacts` at `ds ++ p` (matching `FreadCall.freadInteriorPhysicalAndKernel`, partially applied to `l` to match `List Decision → State image → Prop`; omits `AllocatorInterior` so the RET step in `ScopedHandoff.step` is admissible). -/
def readInvariant (l : Launch)
    (_p : List Decision) (y : State image) : Prop :=
  Calls.AllocatorReplies.PhysicalFacts l y.machine ∧
  KernelFacts l y.machine

end ProvableZdr.Llama2c.Parts.TokenizerStdio
