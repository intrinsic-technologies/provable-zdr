import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Census.Prov.FixedTable
import ProvableZdr.Gate.Proof.Sub.Kept.ChildArmDefs
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteChild

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census.Prov

open Sub.Kept Sub.Pid1FdSources

private def callers : List Nat :=
  [0x404467, 0x40448a, 0x4044ad, 0x4044cd, 0x4044ed, 0x404520, 0x404553,
   0x404586, 0x4045bb, 0x4045f0, 0x4046ae, 0x405de0, 0x405df0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem entriesFromCallers : ∀ pc ∈ childWrapperEntries, incomingOnly pc callers = true := by
  decide +kernel

/-- The exit-group loop follows the successful child-status write. Its wrapper
returns to the same loop if a SYSCALL completion resumes the child. -/
private def childWithExit : Row :=
  { childArm with live := childArm.live ++ [⟨0x405dd8, 0x405de5, []⟩, ⟨0x400350, 0x400369, [0x405de0]⟩] }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem childWithExit_closed : childWithExit.closed = true := by
  refine Row.closed_of_live (by decide +kernel) (by decide +kernel) ?_
  conv => lhs; arg 1; simp only [childWithExit, childArm, List.cons_append, List.nil_append]
  kept_spans

private theorem childCallerImpossible {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (member : s.RIP.toNat ∈ callers) : False := by
  have points : ∀ pc ∈ callers, ∃ p ∈ childWithExit.live, p.lo ≤ pc ∧ pc ≤ p.hi ∧ p.chain = [] := by
    decide +kernel
  obtain ⟨p, listed, lo, hi, empty⟩ := points _ member
  have on : ∃ p ∈ childWithExit.live, onSpan h (ThreadContext.capture s) p :=
    ⟨p, listed, lo, hi, empty ▸ List.nil_prefix⟩
  have here := here_capture sel
  obtain ⟨pre, e, v, tail, i, split, prior, dec, active, anch, _, _, stay, _⟩ :=
    Row.holds_regs_src childWithExit childWithExit_closed (by simp [childWithExit, childArm]) rfl
      (by simp [childWithExit, childArm]) inv src _ here on
  rcases anch with ⟨_, a, am, lo, hi, _⟩ | ⟨a, am, _⟩
  · cases List.mem_singleton.mp am
    have branch : e.before.RIP = 0x4037b3 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have step := step_at inv split
    rw [dec] at step
    obtain ⟨ext, dest⟩ := Cleanup.fork_zero_run prior active branch step
    rw [Pid1Entries.ModelFile.fork_branch_flag_of_source prior (src.earlier split) active branch] at dest
    simp only [Bool.false_eq_true, ↓reduceIte] at dest
    have activeU : Control.selected e.after := by simpa only [Control.selected, ext] using active
    obtain ⟨_, a, am, inside⟩ := after_anchor_on inv here on split stay activeU (by rw [dest]; decide +kernel)
    exact not_on_of_all (L := childWithExit.live ++ childWithExit.anchors) (pc := 0x4037b9) (by decide)
      (show (ThreadContext.capture e.after).RIP.toNat = 0x4037b9 from congrArg BitVec.toNat dest) ⟨a, am, inside⟩
  · simp [childWithExit, childArm] at am

theorem childWrapperExclusion_of_source {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : ChildWrapperExclusion s := by
  intro i u es active ordinary step entry
  cases Census.strict_run_census_at inv active step (src.extra.stack.toSS.switch.bound active) with
  | syscall _ _ _ _ issued => exact ordinary issued.site
  | ordinary row _ =>
    have selected : Control.selected u := ⟨row.current.trans active.1, row.task ▸ active.2⟩
    have shown := Control.activeContext selected.1 selected.2
    exact childCallerImpossible inv src active (own_from inv (Sub.Pid1FdSources.parts_of_src src) active step shown
      (entriesFromCallers _ entry))

end ProvableZdr.Gate.Proof.Pid1Prov
