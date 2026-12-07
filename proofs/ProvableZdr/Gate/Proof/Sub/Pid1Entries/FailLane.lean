import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRows
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateDefs
import ProvableZdr.Gate.Proof.Sub.Kept.Closed

/-! # `rbx` at `gate_phase`'s failure-lane clear `0x4039a1`

`movq $0, 0x3058(%rbx)` at `0x4039a1` clears the failure lane of the child slot.
The `Session.rbxRow` does not reach it (its spans stop at `0x4036a3`), so this file adds its own
row.
`failLaneRbxRow` is the backward closure of `0x4039a1` for `rbx`. Its only anchor is
`mov %rdi,%rbx` at `0x4011b1`; no `push %rbx`/`pop %rbx` callee lies on the way. Its live spans
are:
* `gate_phase`'s prologue tail;
* the `.request`/`.load`/`.weights` arms that jump into the failure lane;
* the lane itself, `0x4036a8 .. 0x40375b` and `0x40398d .. 0x4039a1`;
* nine leaf-callee positions (`memset` and small wrappers), under their CALLs.

None of them writes `rbx` (`kept_closed`).

The row and the `rdi` row at the anchor are used through `Row.holds_of_regs`, with the engine's
`Parts` at the state and at every earlier edge. This avoids `Row.holds_regs`, which goes through
`Invariant.sourceFacts`, so `FailLaneRbx` can sit inside `StateStep`'s history induction. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.State
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census
open Sub.Kept
open Pid1Entries.Phase (ctxOf here_of anchor_step pc_of_at rbx_of_mov rdiRow rdi_closed)

/-- `rbx` from `mov %rdi,%rbx` at `0x4011b1` to the failure-lane clear `0x4039a1`. -/
def failLaneRbxRow : Row where
  anchors := [Span.at 0x4011b1 []]
  live := [
    ⟨0x4011b4, 0x4011ba, []⟩,
    ⟨0x4012ad, 0x4012b3, []⟩,
    ⟨0x402bdf, 0x402d1b, []⟩,
    ⟨0x4032c7, 0x403415, []⟩,
    ⟨0x4036a8, 0x40375b, []⟩,
    ⟨0x40398d, 0x4039a1, []⟩,
    ⟨0x4066d0, 0x406714, [0x402bfc]⟩,
    ⟨0x400100, 0x400117, [0x402c16]⟩,
    ⟨0x400100, 0x400117, [0x402c2e]⟩,
    ⟨0x400100, 0x400117, [0x402c3f]⟩,
    ⟨0x4066d0, 0x406714, [0x402c62]⟩,
    ⟨0x400160, 0x400170, [0x403379]⟩,
    ⟨0x400220, 0x400234, [0x403409]⟩,
    ⟨0x400310, 0x40032a, [0x4036db]⟩,
    ⟨0x400280, 0x400297, [0x40399c]⟩]
  regs := [.rbx]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem failLaneRbx_closed : failLaneRbxRow.closed = true := by kept_closed failLaneRbxRow

/-- `rdi = 0x44e040` at a live position of `rdiRow`, from the engine's parts (a copy of
`Phase.rdi_at` through `Row.holds_of_regs`). -/
theorem rdi_at_parts {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) {ctx} (here : Here s ctx)
    (on : ∃ p ∈ rdiRow.live, onSpan h ctx p) : ctx.get .rdi = 0x44e040 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
    Row.holds_of_regs rdiRow rdi_closed (fun _ mem => by simp [rdiRow] at mem) rfl
      (fun _ mem => by simp [rdiRow] at mem) inv parts past ctx here on
  rw [regs .rdi (by simp [rdiRow])]
  have step := anchor_step inv eq dec
  rcases anch with ⟨_, p, pmem, lo, hi, _⟩ | ⟨p, pmem, _⟩
  · simp only [rdiRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
    rcases pmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Phase.rdi_of_mov F400980P1.row400d32 inv0 sel0 step (pc_of_at rfl rfl lo hi)
    · exact Phase.rdi_of_mov F400980P1.row400da8 inv0 sel0 step (pc_of_at rfl rfl lo hi)
    · exact Phase.rdi_of_mov F400980P1.row400e30 inv0 sel0 step (pc_of_at rfl rfl lo hi)
    · exact Phase.rdi_of_mov F400980P1.row400e89 inv0 sel0 step (pc_of_at rfl rfl lo hi)
    · exact Phase.rdi_of_mov F400980P1.row400eb5 inv0 sel0 step (pc_of_at rfl rfl lo hi)
    · exact Phase.rdi_of_mov F400980P2.row400fb8 inv0 sel0 step (pc_of_at rfl rfl lo hi)
  · simp [rdiRow] at pmem

/-- **FailLaneRbx**, from the engine's parts. -/
theorem failLaneRbx_holds : FailLaneRbx := by
  intro h s w inv parts past sel pc
  have here := here_of sel
  have onLive : ∃ p ∈ failLaneRbxRow.live, onSpan h (ctxOf s) p := by
    refine ⟨⟨0x40398d, 0x4039a1, []⟩, by simp [failLaneRbxRow], ?_, ?_, List.nil_prefix⟩
    · show 0x40398d ≤ s.RIP.toNat
      omega
    · show s.RIP.toNat ≤ 0x4039a1
      omega
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
    Row.holds_of_regs failLaneRbxRow failLaneRbx_closed
      (fun _ mem => by simp [failLaneRbxRow] at mem) rfl
      (fun _ mem => by simp [failLaneRbxRow] at mem) inv parts past (ctxOf s) here onLive
  show (ctxOf s).get .rbx = 0x44e040
  rw [regs .rbx (by simp [failLaneRbxRow])]
  have step := anchor_step inv eq dec
  rcases anch with ⟨_, p, pmem, lo, hi, _⟩ | ⟨p, pmem, _⟩
  · simp only [failLaneRbxRow, List.mem_singleton] at pmem
    subst pmem
    have rip : e0.before.RIP = 0x4011b1 := pc_of_at rfl rfl lo hi
    have ripN : e0.before.RIP.toNat = 0x4011b1 := by rw [rip]; rfl
    show e0.after.regValue .rbx = 0x44e040
    rw [rbx_of_mov inv0 sel0 step rip]
    have parts0 : Parts h0 e0.before := past eq
    have past0 : ∀ {pre x tail}, h0 = pre ++ x :: tail → Parts pre x.before :=
      fun {pre x tail} sp => past (pre := pre) (x := x) (tail := tail ++ e0 :: rest)
        (by rw [eq, sp]; simp)
    exact rdi_at_parts inv0 parts0 past0 (here_of sel0) ⟨⟨0x4011a0, 0x4011b1, []⟩,
      by simp [rdiRow], by show 0x4011a0 ≤ e0.before.RIP.toNat; omega,
      by show e0.before.RIP.toNat ≤ 0x4011b1; omega, List.nil_prefix⟩
  · simp [failLaneRbxRow] at pmem

end ProvableZdr.Gate.Proof.Pid1Entries.State
