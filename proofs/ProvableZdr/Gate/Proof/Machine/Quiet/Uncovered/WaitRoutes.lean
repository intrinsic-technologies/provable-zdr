import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkWaitStep

namespace ProvableZdr.Gate.Proof.QuietRest.WaitAfter
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census.Prov Sub.Kept

/-- Reachable instruction spans after either wait returns an error. The innermost
CALL comes first. At the three outer RETs the census determines the callers. -/
def spans : List Span :=
  [⟨0x40000f, 0x40000f, []⟩,
    ⟨0x400025, 0x400046, []⟩,
    ⟨0x400083, 0x4000b0, []⟩,
    ⟨0x4009a6, 0x4009b4, []⟩,
    ⟨0x400b5d, 0x400b5d, []⟩,
    ⟨0x400d4d, 0x400d99, []⟩,
    ⟨0x400dc3, 0x400e1d, []⟩,
    ⟨0x400e4a, 0x400e75, []⟩,
    ⟨0x400ea2, 0x400ea5, []⟩,
    ⟨0x400ecf, 0x400fa9, []⟩,
    ⟨0x400fd3, 0x40116f, []⟩,
    ⟨0x401183, 0x40118d, []⟩,
    ⟨0x40389a, 0x40389d, []⟩,
    ⟨0x4057d3, 0x4057f5, []⟩,
    ⟨0x400047, 0x400082, [0x40003e]⟩,
    ⟨0x4005f0, 0x400970, [0x40008a]⟩,
    ⟨0x400047, 0x400082, [0x40008f]⟩,
    ⟨0x400160, 0x400170, [0x400d8b]⟩,
    ⟨0x400160, 0x400170, [0x400e66]⟩,
    ⟨0x400330, 0x40034b, [0x400f56]⟩,
    ⟨0x400160, 0x400170, [0x400f7d]⟩,
    ⟨0x4003b0, 0x4003c8, [0x400fdc]⟩,
    ⟨0x400160, 0x400170, [0x40107b]⟩,
    ⟨0x400160, 0x400170, [0x40116a]⟩,
    ⟨0x405e40, 0x405e44, [0x40118d]⟩,
    ⟨0x400272, 0x400272, [0x403895]⟩,
    ⟨0x400400, 0x400509, [0x4057d6]⟩,
    ⟨0x400280, 0x400297, [0x40041a, 0x4057d6]⟩,
    ⟨0x400260, 0x400272, [0x400446, 0x4057d6]⟩,
    ⟨0x400220, 0x400234, [0x4004c7, 0x4057d6]⟩,
    ⟨0x400280, 0x400297, [0x400623, 0x40008a]⟩,
    ⟨0x400260, 0x400272, [0x400643, 0x40008a]⟩,
    ⟨0x400220, 0x400234, [0x4006a7, 0x40008a]⟩,
    ⟨0x400220, 0x400234, [0x4006f7, 0x40008a]⟩,
    ⟨0x4003d0, 0x4003e8, [0x4008c9, 0x40008a]⟩,
    ⟨0x400220, 0x400234, [0x4008d6, 0x40008a]⟩,
    ⟨0x4003d0, 0x4003e8, [0x400900, 0x40008a]⟩,
    ⟨0x400330, 0x40034b, [0x400951, 0x40008a]⟩,
    ⟨0x405e30, 0x405e34, [0x405e44, 0x40118d]⟩,
    ⟨0x4003f0, 0x4003f1, [0x405e34, 0x405e44, 0x40118d]⟩,
    ⟨0x400083, 0x400083, [0x4003f1, 0x405e34, 0x405e44, 0x40118d]⟩]

/-- The wait result comparison and the two main-loop error tests are the only
conditional exits. The record boundary itself is excluded by the terminal monitor. -/
def branches : List (Nat × Nat) :=
  [(0x40389d, 0x4038a3), (0x400e1d, 0x400e23), (0x400ea5, 0x400eab)]

theorem span_window {h ctx p} (mem : p ∈ spans) (on : onSpan h ctx p) :
    ChildWindow ctx.RIP.toNat := by
  have checked : spans.all (fun p => decide (
      (0x400000 ≤ p.lo ∧ p.hi < 0x4011a0) ∨
      (ReleasePC.parentStart ≤ p.lo ∧ p.hi ≤ 0x40389d) ∨
      (ReleasePC.overflowCleanup ≤ p.lo ∧ p.hi < ReleasePC.noChild) ∨
      (0x4057d3 ≤ p.lo ∧ p.hi < 0x406580) ∨ (0x4065a5 ≤ p.lo ∧ p.hi < 0x407000))) = true := by decide
  have b := of_decide_eq_true (List.all_eq_true.mp checked p mem)
  obtain ⟨lo,hi,_⟩ := on
  unfold ChildWindow
  omega

end ProvableZdr.Gate.Proof.QuietRest.WaitAfter
