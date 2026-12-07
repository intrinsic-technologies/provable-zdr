import ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.ConfigWord
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.SleepTimespec
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSpillHistory

/-! # `KillOffsetAtClock` at states with source facts

Moved from `Sub/ExecIsolation/KillOffset.lean`, which keeps the Invariant-only forms; nothing here
imports the history induction. `killOffsetAtClock_at spill : KillOffsetAtClockAt`.

At the clock continuation 0x4036e0, `r15` is the configured kill offset 499700:
* `killOffsetR15`: `r15` is kept from the load `0x4036b3 mov 0x28(%rax),%r15` over 0x4036b7 to
  0x4036db, the clock_gettime wrapper 0x400310..0x40032a under the CALL 0x4036db, and back at
  0x4036e0;
* `configPtrRax`: at 0x4036b3, `rax` is what `0x4036ab mov 0xc8(%rsp),%rax` loaded, the CONFIG
  pointer spilled at `0x447a98`. That pointer is 0x44e008 at the read
  (`Pid1Prov.configWords_at_read_of_table`);
* CONFIG+0x28 = 0x44e030 holds 499700 at 0x4036b3 (`ConfigWord.killWord_at`).

Premise: `Sub.Kept.SlotCalls.OutputSpill` (explicit hypothesis), through
`ConfigWord`. -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup
open Sub.Kept
open Sub.Kept.SlotCalls (OutputSpill)

namespace KillOffsetProof

/-- `rax` from the CONFIG-pointer load 0x4036ab to the kill-offset load 0x4036b3. -/
def configPtrRax : Row where
  anchors := [⟨0x4036ab, 0x4036ab, []⟩]
  live := [⟨0x4036b3, 0x4036b3, []⟩]
  regs := [.rax]

theorem configPtrRax_closed : configPtrRax.closed = true := by kept_closed configPtrRax

/-- `r15` from the kill-offset load 0x4036b3 to the clock continuation 0x4036e0. -/
def killOffsetR15 : Row where
  anchors := [⟨0x4036b3, 0x4036b3, []⟩]
  live := [⟨0x4036b7, 0x4036e0, []⟩, ⟨0x400310, 0x40032a, [0x4036db]⟩]
  regs := [.r15]

theorem killOffsetR15_closed : killOffsetR15.closed = true := by kept_closed killOffsetR15

-- Adapted from `Sub/ChildAssembly/WaitSite.lean` (`captureGet`, `anchor_pc`), as in
-- `Sub/ExecIsolation/SleepSite.lean`.
private theorem captureGet (s : KernelState) (r : X86.Syntax.Reg) :
    (ThreadContext.capture s).get r = s.regValue r := by
  cases r <;> rfl

private theorem anchor_pc {r : Row} {h0 : List Edge} {e0 : Edge} {pc : Nat}
    (anchors : r.anchors = [⟨pc, pc, []⟩]) (returns : r.returns = []) (anch : r.Anchored h0 e0) :
    e0.before.RIP.toNat = pc := by
  rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
  · rw [anchors, List.mem_singleton] at mem
    subst mem
    exact Nat.le_antisymm hi lo
  · rw [returns] at mem
    cases mem

-- Adapted from Census/Prov/ClockReadChecks.lean (`phaseRsp`, private there).
private theorem phaseRsp {h s w} (inv : Invariant installed h s w) (on : Control.selected s)
    (lo : 0x4011b1 ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x4057e4) : s.regValue .rsp = 0x4479d0 :=
  BitVec.toNat_inj.mp (inv.endpoint.refined.machine.dispatcher.stack _
    (Control.activeContext on.1 on.2) (.inl (show 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4 from
      ⟨lo, hi⟩)))

/-- At the kill-offset load 0x4036b3, `rax` is the CONFIG pointer 0x44e008. -/
theorem rax_at_load_src {h : List Edge} {s : KernelState} {w : Cursor} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (pc : s.RIP = 0x4036b3) : s.regValue .rax = 0x44e008 := by
  obtain ⟨h1, e1, w1, rest1, j, hEq1, inv1, dec1, sel1, anch1, regs1, _, _, _⟩ :=
    Row.holds_regs_src configPtrRax configPtrRax_closed (by simp [configPtrRax]) rfl (by simp [configPtrRax])
      inv src
      _ (here_capture sel) ⟨⟨0x4036b3, 0x4036b3, []⟩, by simp [configPtrRax],
        by show 0x4036b3 ≤ s.RIP.toNat; rw [pc]; decide,
        by show s.RIP.toNat ≤ 0x4036b3; rw [pc]; decide, List.nil_prefix⟩
  have keep : s.regValue .rax = e1.after.regValue .rax := by
    rw [← captureGet]; exact regs1 .rax (by simp [configPtrRax])
  have ip1 : e1.before.RIP = 0x4036ab := BitVec.eq_of_toNat_eq (anchor_pc rfl rfl anch1)
  have st1 := (after_edge (hEq1 ▸ inv.reached)).1
  rw [dec1] at st1
  have load := (Census.F4011a0P09.row4036ab.step inv1.endpoint.refined.machine sel1 ip1 st1).1.writes
  change e1.after.regValue .rax = memLoad e1.before.external (e1.before.regValue .rsp + 0xc8) 64 at load
  rw [phaseRsp inv1 sel1 (by rw [ip1]; decide) (by rw [ip1]; decide),
    show (0x4479d0 : BitVec 64) + 0xc8 = 0x447a98 by decide] at load
  have src1 : SourceFacts h1 e1.before := src_prefix src hEq1
  have ptr : Census.Prov.configPointer e1.before = 0x44e008 :=
    (Pid1Prov.configWords_at_read_of_table inv1 src1
      (Pid1Prov.preparationHistory_of_source inv1 src1) sel1 ip1).1
  exact keep.trans (load.trans ptr)

end KillOffsetProof

open KillOffsetProof in
/-- `KillOffsetAtClockAt` from the output spill (through the CONFIG word). -/
theorem killOffsetAtClock_at (spill : OutputSpill) : SleepTimespecProof.KillOffsetAtClockAt := by
  intro h s w inv src sel pc
  obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, regs, _, _, _⟩ :=
    Row.holds_regs_src killOffsetR15 killOffsetR15_closed (by simp [killOffsetR15]) rfl (by simp [killOffsetR15])
      inv src
      _ (here_capture sel) ⟨⟨0x4036b7, 0x4036e0, []⟩, by simp [killOffsetR15],
        by show 0x4036b7 ≤ s.RIP.toNat; rw [pc]; decide,
        by show s.RIP.toNat ≤ 0x4036e0; rw [pc]; decide, List.nil_prefix⟩
  have keep : s.regValue .r15 = e0.after.regValue .r15 := by
    rw [← captureGet]; exact regs .r15 (by simp [killOffsetR15])
  have ip0 : e0.before.RIP = 0x4036b3 := BitVec.eq_of_toNat_eq (anchor_pc rfl rfl anch)
  have st0 := (after_edge (hEq ▸ inv.reached)).1
  rw [dec] at st0
  have load := (Census.F4011a0P09.row4036b3.step inv0.endpoint.refined.machine sel0 ip0 st0).1.writes
  change e0.after.regValue .r15 = memLoad e0.before.external (e0.before.regValue .rax + 0x28) 64 at load
  have src0 : SourceFacts h0 e0.before := src_prefix src hEq
  rw [keep, load, rax_at_load_src inv0 src0 sel0 ip0, show (0x44e008 : BitVec 64) + 0x28 = 0x44e030 by decide]
  exact ConfigWord.killWord_at_src spill inv0 src0 sel0 ip0

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
