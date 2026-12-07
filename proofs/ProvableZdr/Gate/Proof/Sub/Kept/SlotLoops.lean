import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubSites
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.Const
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.Pipe

/-! # PID 1's loop stores miss `ACTIVE` and the child slot (slot loops)

The register-relative stores of PID 1's loops write only far from `ACTIVE` (`0x44e001`) and the
child slot (`[0x451098, 0x4510a0)`):
* the four `r14`-byte scrubs of `[0x4510c0, 0x4510c0 + r14)` in `gate_main` (bases `0x400dca`,
  `0x400edf`, `0x40100c`, `0x4010ef`; `SlotLoops/Scrub.lean`, `SlotLoops/ScrubSites.lean`) write
  at or above `0x4510c0`;
* the session wipe at `0x401091 .. 0x4010d8` (`SlotLoops/Const.lean`) writes at or above
  `0x5510e1`;
* `gate_cleanup`'s `movl $-1, (%rax)` at `0x400699` (`SlotLoops/Pipe.lean`) writes one of the six
  ints of `[0x451080, 0x451098)`.

The scrubs and the pipe loop carry their pointers in rows of the kept-since engine; the session
wipe takes the clause invariant of `Pid1Entries.Scrub`. The bound on the body length comes from
`Sub.Kept.PhaseSaveApart` (`Sub.Kept.r14_le_of_bound`, `Sub.Kept.scrubLength`). -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup

/-- The stores of PID 1's loops: the four scrubs (one byte store, then eight in the unrolled
loop), the 19 stores of the session wipe, and the pipe loop's `movl $-1, (%rax)`. -/
def mainLoopPCs : List Nat :=
  [0x400dda, 0x400df2, 0x400df5, 0x400df9, 0x400dfd, 0x400e01, 0x400e05, 0x400e09, 0x400e0d,
   0x400eef, 0x400f07, 0x400f0a, 0x400f0e, 0x400f12, 0x400f16, 0x400f1a, 0x400f1e, 0x400f22,
   0x40101c, 0x401034, 0x401037, 0x40103b, 0x40103f, 0x401043, 0x401047, 0x40104b, 0x40104f,
   0x4010ff, 0x401117, 0x40111a, 0x40111e, 0x401122, 0x401126, 0x40112a, 0x40112e, 0x401132,
   0x401091, 0x401094, 0x401098, 0x40109c, 0x4010a0, 0x4010a4, 0x4010a8, 0x4010ac, 0x4010b0,
   0x4010b4, 0x4010b8, 0x4010bc, 0x4010c0, 0x4010c4, 0x4010c8, 0x4010cc, 0x4010d0, 0x4010d4,
   0x4010d8,
   0x400699]

theorem mainLoopPCs_cases : ∀ pc ∈ mainLoopPCs,
    pc ∈ scrubPCs 0x400dca ∨ pc ∈ scrubPCs 0x400edf ∨ pc ∈ scrubPCs 0x40100c ∨
      pc ∈ scrubPCs 0x4010ef ∨ pc ∈ constPCs ∨ pc = 0x400699 := by
  decide +kernel

/-- PID 1's own step at a loop store keeps `ACTIVE` and the child slot. -/
theorem mainLoops_keep (apart : Sub.Kept.PhaseSaveApart) : ∀ pc ∈ mainLoopPCs,
    ∀ {h s w i u es}, Invariant installed h s w → Sub.Kept.Parts h s →
      (∀ {pre x tail}, h = pre ++ x :: tail → Sub.Kept.Parts pre x.before) → Control.selected s →
      s.RIP.toNat = pc → Engine.step P s (.run i) = .next u es →
      ∀ a, Sub.MTruncate.ChildSlotAddress a → Control.gateByte u a = Control.gateByte s a := by
  intro pc mem h s w i u es inv _ _ sel ip step
  rcases mainLoopPCs_cases pc mem with m | m | m | m | m | rfl
  · exact scrub_keep (scrub_400dca apart) pc m inv sel ip step
  · exact scrub_keep (scrub_400edf apart) pc m inv sel ip step
  · exact scrub_keep (scrub_40100c apart) pc m inv sel ip step
  · exact scrub_keep (scrub_4010ef apart) pc m inv sel ip step
  · exact const_keep apart pc m inv sel ip step
  · exact pipe_keep inv sel ip step

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
