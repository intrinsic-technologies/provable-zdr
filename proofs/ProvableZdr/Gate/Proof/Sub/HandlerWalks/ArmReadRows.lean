import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Kept.Engine
import ProvableZdr.Gate.Contracts.CallSetup.Joint
import ProvableZdr.Gate.Census.Rows.F4011a0P10
import ProvableZdr.Gate.Census.Rows.F4011a0P18

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUser.Machine Sub.Kept CallSetup Census

/-- From the marker descriptor load to the read, including the interrupted retry. -/
def markerFdRow : Row where
  anchors := [⟨0x4038b9, 0x4038b9, []⟩]
  live := [⟨0x4038bc, 0x4038e0, []⟩, ⟨0x4000c0, 0x4000d0, [0x4038d7]⟩]
  regs := [.r15]

/-- Both output loops keep the descriptor loaded from the output pair. -/
def outputFdRow : Row where
  anchors := [⟨0x403910, 0x403910, []⟩]
  live := [⟨0x403917, 0x40398b, []⟩, ⟨0x405734, 0x4057ce, []⟩,
    ⟨0x4000c0, 0x4000d0, [0x403954]⟩, ⟨0x4000c0, 0x4000d0, [0x405781]⟩]
  regs := [.r15]

/-- Each caller copies R15 into the first syscall argument; the wrapper leaves both registers
intact until the syscall is issued. The saved context is included by `Row.Holds`. -/
def readFdArgumentRow : Row where
  anchors := [⟨0x4038d1, 0x4038d1, []⟩, ⟨0x40394e, 0x40394e, []⟩, ⟨0x405778, 0x405778, []⟩]
  live := [⟨0x4038d4, 0x4038d7, []⟩, ⟨0x403951, 0x403954, []⟩, ⟨0x40577b, 0x405781, []⟩,
    ⟨0x4000c0, 0x4000ce, [0x4038d7]⟩, ⟨0x4000c0, 0x4000ce, [0x403954]⟩,
    ⟨0x4000c0, 0x4000ce, [0x405781]⟩]
  regs := [.rdi, .r15]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem markerFdRow_closed : markerFdRow.closed = true := by kept_closed markerFdRow
theorem outputFdRow_closed : outputFdRow.closed = true := by kept_closed outputFdRow
theorem readFdArgumentRow_closed : readFdArgumentRow.closed = true := by kept_closed readFdArgumentRow

theorem markerFd_since {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) : markerFdRow.Holds h s :=
  markerFdRow.holds_of_regs markerFdRow_closed (by simp [markerFdRow]) rfl (by simp [markerFdRow])
    inv parts past

theorem outputFd_since {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) : outputFdRow.Holds h s :=
  outputFdRow.holds_of_regs outputFdRow_closed (by simp [outputFdRow]) rfl (by simp [outputFdRow])
    inv parts past

/-- For a saved or running read at one of these three sites, recover the first argument
directly from the caller's descriptor register. -/
theorem armRead_arg1 {h s w ctx} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (here : Here s ctx) (pc : ctx.RIP.toNat = 0x4000ce)
    (chain : ∃ caller ∈ [0x4038d7, 0x403954, 0x405781], [caller] <+: callSites h) :
    ctx.get .rdi = ctx.get .r15 := by
  obtain ⟨caller, member, chainAt⟩ := chain
  have on : ∃ p ∈ readFdArgumentRow.live, onSpan h ctx p := by
    refine ⟨⟨0x4000c0, 0x4000ce, [caller]⟩, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> decide
    · change 0x4000c0 ≤ ctx.RIP.toNat ∧ ctx.RIP.toNat ≤ 0x4000ce ∧ _
      exact ⟨by rw [pc]; decide, by rw [pc]; decide, chainAt⟩
  obtain ⟨pre, e, _, _, i, split, before, run, active, anchor, regs, _⟩ :=
    readFdArgumentRow.holds_of_regs readFdArgumentRow_closed (by simp [readFdArgumentRow]) rfl
      (by simp [readFdArgumentRow]) inv parts past ctx here on
  rw [regs .rdi (by decide), regs .r15 (by decide)]
  have accepted := (CallSetup.last_segment (e := e) (split ▸ inv.reached)).1
  rw [run] at accepted
  rcases anchor with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
  · simp only [readFdArgumentRow, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    all_goals
      first
        | have ip : e.before.RIP = 0x4038d1 := BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
          have eff := (F4011a0P10.row4038d1.step before.endpoint.refined.machine active ip accepted).1
          have same : e.after.regValue .r15 = e.before.regValue .r15 :=
            eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl
          exact (show e.after.regValue .rdi = e.before.regValue .r15 from eff.writes).trans same.symm
        | have ip : e.before.RIP = 0x40394e := BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
          have eff := (F4011a0P10.row40394e.step before.endpoint.refined.machine active ip accepted).1
          have same : e.after.regValue .r15 = e.before.regValue .r15 :=
            eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl
          exact (show e.after.regValue .rdi = e.before.regValue .r15 from eff.writes).trans same.symm
        | have ip : e.before.RIP = 0x405778 := BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
          have eff := (F4011a0P18.row405778.step before.endpoint.refined.machine active ip accepted).1
          have same : e.after.regValue .r15 = e.before.regValue .r15 :=
            eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl
          exact (show e.after.regValue .rdi = e.before.regValue .r15 from eff.writes).trans same.symm
  · cases mem

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
