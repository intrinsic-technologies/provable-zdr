import ProvableZdr.Ladder.Execution
import ProvableZdr.Ladder.Observable

/-!
# Ladder (vendored)

`ProvableZdr.Ladder.Execution` and `ProvableZdr.Ladder.Observable` are verbatim copies of
lean-x86-proofs' `LiftTesting/HelloWorld/Ladder/{Execution,Observable}.lean`, with only the
namespace `LiftTesting.HelloWorld.Ladder` renamed to `ProvableZdr.Ladder` (and the one import path that
names it). `check_ladder.sh` diffs them against the pinned files.

They import only lean-x86 (`LinuxUser`), never a proof library, so the Spec may import them.
-/
