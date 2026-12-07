import ProvableZdr.Llama2c.Certificates.ChatCode.Closure
import ProvableZdr.Llama2c.Img.Link
import ProvableZdr.Llama2c.Img.Fn.printf_core
import ProvableZdr.Mallocng.ScratchDepth.Interior.Reach

/-! `chat`'s static reachability predicate (`chatReach`), using the framework's
    `ProvableZdr.Mallocng.ScratchDepth.Interior.ReachClosed` API.

    For ordinary functions (`reach f = fun _ => True`), `reachClosed_true`
    discharges the reachability obligation trivially with zero per-block work.
    For `"printf_core"`, `chatReach "printf_core"` restricts the checked block
    domain to the 234 blocks reachable from `b0` (`b ≤ 195 ∨ (530 ≤ b ∧ b ≤ 567)`),
    stopping at the unlifted jump-table `cutBlock` in `b195`.
-/

namespace ProvableZdr.Llama2c.Certificates.ChatCode.ReachExt

open X86Proofs.VM
open ProvableZdr.Llama2c.Img
open ProvableZdr.Mallocng.ScratchDepth.Interior

/-- Decidable reachability predicate for `"printf_core"`:
    blocks `0..195` and `530..567` (234 blocks). -/
def printfCoreReachBool (b : Nat) : Bool :=
  decide (b ≤ 195 ∨ (530 ≤ b ∧ b ≤ 567))

/-- Static reachability predicate for the `chat` closure:
    restricted to `b ≤ 195 ∨ (530 ≤ b ∧ b ≤ 567)` for `"printf_core"`,
    and unrestricted (`True`) for every other symbol. -/
def chatReach : Sym → Nat → Prop
  | "printf_core" => fun b => printfCoreReachBool b = true
  | _ => fun _ => True

theorem chatReach_printfCore_iff (b : Nat) :
    chatReach "printf_core" b ↔ b ≤ 195 ∨ (530 ≤ b ∧ b ≤ 567) := by
  simp [chatReach, printfCoreReachBool]

/-- Static reachability closure of `"printf_core"`'s 234 reachable blocks,
    discharged in one kernel computation. -/
theorem printfCore_reachClosed :
    ReachClosed (Fn.printf_core.ir place_printf_core) (chatReach "printf_core") :=
  reachClosed_of_check (nblocks := 572) (Fn.printf_core.blocks_past place_printf_core)
    (by kernel_rfl)

end ProvableZdr.Llama2c.Certificates.ChatCode.ReachExt
