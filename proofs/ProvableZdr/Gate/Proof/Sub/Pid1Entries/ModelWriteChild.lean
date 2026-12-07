import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteOrigin
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Back
import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkFlagsBase
import ProvableZdr.Gate.Contracts.Cleanup.FlagBranch
import ProvableZdr.Gate.Census.Rows.F4011a0P09
import ProvableZdr.Gate.Proof.Sub.Kept.ForkRows
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore

/-! The shared write wrapper has one CALL in the child arm. Its control row
starts at the parent's fork test. The measured result at the fork RET is
nonzero, and the two intervening instructions give the flags at the branch. -/
namespace ProvableZdr.Gate.Proof.Pid1Entries.ModelFile
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open X86 X86Proofs CallSetup Census Census.Prov Sub.Kept Sub.Pid1FdSources

/-- The last PID-1 instruction setting a visible context at a singleton-predecessor
PC, with selection and the actual resulting register/flag context. -/
private theorem previous {h s w} {pc q : Nat} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (atPC : s.RIP.toNat = pc)
    (inc : incomingOnly pc [q] = true)
    (sys : Coverage.syscallRows.all (fun r => r.1 + 2 != pc) = true) :
    ∃ (pre : List Edge) (e : Edge) (j : StepInputs) (v : Cursor), Invariant installed pre e.before v ∧ SourceFacts pre e.before ∧
      Control.selected e.before ∧ e.before.RIP.toNat = q ∧
      Engine.step P e.before (.run j) = .next e.after e.events ∧
      ThreadContext.capture s = ThreadContext.capture e.after := by
  obtain ⟨pre, e, _, j, v, _, p, srcP, _, selP, mem, step, visible, _⟩ :=
    own_back inv src sel (atPC ▸ inc) (atPC ▸ sys)
  have active := Sub.MTruncate.own_selected p selP step visible
  exact ⟨pre, e, j, v, p, srcP, selP, List.mem_singleton.mp mem, step,
    Option.some.inj (visible.symm.trans (Control.activeContext active.1 active.2))⟩

private theorem fork_ret_rax {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400216) : s.regValue .rax ≠ 0 := by
  obtain ⟨pre, e, tail, task, en, v, split, _, found, carries, cap, visible, _⟩ :=
    setter_return inv src sel (by rw [pc]; decide +kernel)
  obtain ⟨u, prior⟩ := inv_at inv split
  have ctx := src.earlier split
  obtain ⟨row, ret⟩ := complete_row ctx.machine found carries v
  have atRet : (en.complete v).RIP.toNat = 0x400216 := by rw [← cap]; exact congrArg BitVec.toNat pc
  have atIssue : (Pid1Prov.savedIssueContext en).RIP.toNat = 0x400214 := by omega
  rw [atIssue] at row
  have nr := row_number row (m := 57) fork_row
  exact Sub.MTruncate.fork_complete_rax prior ctx.prefixMachine ctx.machine (step_at inv split)
    found carries nr visible

private theorem fork_test_rax {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x4037aa) : s.regValue .rax ≠ 0 := by
  have holds := Row.holds_regs_src forkRet forkRet_closed (by simp [forkRet]) rfl (by simp [forkRet]) inv src
  have on : ∃ p ∈ forkRet.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x4037aa, 0x4037aa, []⟩, by simp [forkRet], by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨pre, e, v, tail, i, split, prior, dec, active, anch, regs, _⟩ :=
    holds _ (here_capture sel) on
  rcases anch with ⟨_, p, pm, lo, hi, _⟩ | ⟨p, pm, _⟩
  · cases List.mem_singleton.mp pm
    have atRet : e.before.RIP = 0x400216 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have step := step_at inv split
    rw [dec] at step
    have kept := reg_kept (reg := .rax) (pc := 0x400216) (by decide +kernel) prior active
      (congrArg BitVec.toNat atRet) step
    intro zero
    exact fork_ret_rax prior (src.earlier split) active atRet (((regs .rax (by simp [forkRet])).trans kept).symm.trans zero)
  · simp [forkRet] at pm

theorem fork_branch_flag_of_source {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x4037b3) : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false := by
  obtain ⟨pre, sign, j, v, prior, srcP, active, atSign, step, ctx⟩ :=
    previous (q := 0x4037ad) inv src sel (congrArg BitVec.toNat pc) (by decide +kernel) (by decide +kernel)
  have keep := (Cleanup.fork_sign_preserves prior active (BitVec.eq_of_toNat_eq atSign) step).2
  obtain ⟨_, test, i, _, priorT, srcT, activeT, atTest, run, ctxT⟩ :=
    previous (q := 0x4037aa) prior srcP active atSign (by decide +kernel) (by decide +kernel)
  have testPC : test.before.RIP = 0x4037aa := BitVec.eq_of_toNat_eq atTest
  have testFlags := (F4011a0P09.row4037aa.step priorT.endpoint.refined.machine activeT testPC run).1.flags.2.2.2.1
  change (StatusFlags.ofRFLAGS test.after.RFLAGS).ZF = ((test.before.regValue .rax &&& test.before.regValue .rax) == 0) at testFlags
  have same : s.RFLAGS = sign.after.RFLAGS := congrArg ThreadContext.RFLAGS ctx
  have sameT : sign.before.RFLAGS = test.after.RFLAGS := congrArg ThreadContext.RFLAGS ctxT
  rw [same, keep, sameT, testFlags, BitVec.and_self]
  exact beq_eq_false_iff_ne.mpr (fork_test_rax priorT srcT activeT testPC)

/-- PID 1 cannot issue the child-status write. -/
theorem not_child_status {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) : s.RIP.toNat ≠ 0x405dcd := by
  intro ip
  have here := here_capture sel
  have on : ∃ p ∈ childArm.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x405da9, 0x405dd6, []⟩, by simp [childArm], by change _ ≤ s.RIP.toNat; rw [ip]; decide,
      by change s.RIP.toNat ≤ _; rw [ip]; decide, List.nil_prefix⟩
  obtain ⟨pre, e, v, tail, i, split, prior, dec, active, anch, _, _, stay, _⟩ :=
    Row.holds_regs_src childArm childArm_closed (by simp [childArm]) rfl
      (by simp [childArm]) inv src _ here on
  rcases anch with ⟨_, p, pm, lo, hi, _⟩ | ⟨p, pm, _⟩
  · cases List.mem_singleton.mp pm
    have branch : e.before.RIP = 0x4037b3 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have step := step_at inv split
    rw [dec] at step
    obtain ⟨ext, dest⟩ := Cleanup.fork_zero_run prior active branch step
    rw [fork_branch_flag_of_source prior (src.earlier split) active branch] at dest
    simp only [Bool.false_eq_true, ↓reduceIte] at dest
    have activeU : Control.selected e.after := by simpa only [Control.selected, ext] using active
    obtain ⟨g, p, pm, pon⟩ := Sub.Kept.after_anchor_on inv here on split stay activeU
      (by rw [dest]; decide +kernel)
    exact Sub.Kept.not_on_of_all
      (L := childArm.live ++ childArm.anchors) (pc := 0x4037b9) (by decide)
      (show (ThreadContext.capture e.after).RIP.toNat = 0x4037b9 from congrArg BitVec.toNat dest) ⟨p, pm, pon⟩
  · simp [childArm] at pm

end ProvableZdr.Gate.Proof.Pid1Entries.ModelFile
