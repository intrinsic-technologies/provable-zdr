import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadBootRetry
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntryDefs
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Census.Rows.F400510
import ProvableZdr.Gate.Census.Rows.F400980P0

namespace ProvableZdr.Gate.Proof.KfSigkill.ReadBootRbx
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge X86Proofs CallSetup Census Sub.Kept SessionRbxParts

private def Saves (row : GateEffectSite) : Prop :=
  ∀ {s u : KernelState} {i : StepInputs}, (row.effect (attemptState s i.bits)).Holds s u →
    memLoad u.external (s.regValue .rsp - 8) 64 = s.regValue .rbx

private def Restores (row : GateEffectSite) : Prop :=
  ∀ {s u : KernelState} {i : StepInputs}, (row.effect (attemptState s i.bits)).Holds s u →
    u.regValue .rbx = memLoad s.external (s.regValue .rsp) 64

private structure Access (action : GateEffectSite → Prop) where
  site : GateEffectSite
  checked : action site

private noncomputable def pushes : List (Access Saves) := [
  ⟨F400510.row400511, fun step => step.writes.2⟩,
  ⟨F400560.row400562, fun step => step.writes.2⟩]

private noncomputable def pops : List (Access Restores) := [
  ⟨F400510.row400559, fun step => step.writes.1⟩,
  ⟨F400560.row4005d8, fun step => step.writes.1⟩,
  ⟨F400560.row4005e2, fun step => step.writes.1⟩]

set_option maxRecDepth 65536

/-- The fixed stack bounds place each access at its saved word. -/
private theorem push_rsp : ∀ op ∈ pushes,
    Sub.Pid1Stack.rspIn op.site.pc.toNat = (0x44bf88 + 8, 0x44bf88 + 8) := by decide +kernel

private theorem pop_rsp : ∀ op ∈ pops,
    Sub.Pid1Stack.rspIn op.site.pc.toNat = (0x44bf88, 0x44bf88) := by decide +kernel

private theorem stack_eq {h s n} (parts : Parts h s) (sel : Control.selected s)
    (fixed : Sub.Pid1Stack.rspIn s.RIP.toNat = (n, n)) : s.regValue .rsp = BitVec.ofNat 64 n := by
  have bounds := rsp_in parts.frames.2.1 sel
  rw [fixed] at bounds
  have eq : (s.regValue .rsp).toNat = n := Nat.le_antisymm bounds.2 bounds.1
  simp [← eq]

private abbrev Within (p q : Span) := q.lo ≤ p.lo ∧ p.hi ≤ q.hi ∧ q.chain = p.chain

private theorem Within.on {p q : Span} (inside : Within p q) {h ctx} (on : onSpan h ctx p) :
    onSpan h ctx q :=
  ⟨Nat.le_trans inside.1 on.1, Nat.le_trans on.2.1 inside.2.1, by rw [inside.2.2]; exact on.2.2⟩

private theorem ip_at {h s p pc} (on : onSpan h (ctxOf s) p)
    (point : p.lo = p.hi) (addr : p.lo = (pc : BitVec 64).toNat) : s.RIP = pc := by
  apply BitVec.eq_of_toNat_eq
  have hi := on.2.1
  rw [← point] at hi
  exact (Nat.le_antisymm hi on.1).trans addr

/-- The word row starts at a push within a live RBX span with the same call chain. -/
private theorem push_anchor : ∀ p ∈ savedRow.anchors, p.lo = p.hi ∧
    ∃ op ∈ pushes, p.lo = op.site.pc.toNat ∧ ∃ q ∈ registerRow.live, Within p q := by
  decide +kernel

/-- Each pop anchor is within its word's live span on that call chain. -/
private theorem rbx_anchor : ∀ p ∈ registerRow.anchors, p.lo = p.hi ∧
    (p.lo = 0x400a32 ∨ ∃ op ∈ pops, p.lo = op.site.pc.toNat ∧ ∃ q ∈ savedRow.live, Within p q) := by
  decide +kernel

/-- The bytes at a pop still hold the RBX value at the earlier push. -/
private theorem saved_value {h s w} (inv : Invariant installed h s w)
    (parts : Parts h s) (past : Past h) (sel : Control.selected s)
    (live : ∃ q ∈ savedRow.live, onSpan h (ctxOf s) q) :
    ∃ pre e tail v, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧
      Control.selected e.before ∧ (∃ q ∈ registerRow.live, onSpan pre (ctxOf e.before) q) ∧
      memLoad s.external (BitVec.ofNat 64 0x44bf88) 64 = e.before.regValue .rbx := by
  obtain ⟨pre, e, v, tail, i, cut, inv0, dec, sel0, anchor, _, bytes, _⟩ :=
    Row.holds_of_partsP savedRow saved_closed (by simp [savedRow]) saved_calls (by simp [savedRow]) inv parts past _ (here_of sel) live
  rcases anchor with ⟨_, p, mem, on⟩ | ⟨p, mem, _⟩
  · obtain ⟨point, op, listed, addr, q, qmem, within⟩ := push_anchor p mem
    have ip := ip_at on point addr
    have step := anchor_step inv cut dec
    have fixed := push_rsp op listed
    rw [← ip] at fixed
    have push := op.checked (i := i) (effectAt op.site inv0 sel0 step ip)
    rw [stack_eq (past cut) sel0 fixed,
      show BitVec.ofNat 64 (0x44bf88 + 8) - 8 = BitVec.ofNat 64 0x44bf88 by decide] at push
    obtain ⟨v', inv'⟩ := after_inv inv cut
    refine ⟨pre, e, tail, v, cut, inv0, sel0, ⟨q, qmem, within.on on⟩, Eq.trans ?_ push⟩
    apply Receive.memLoad_of_gateByte_eq inv'.endpoint.refined.machine
      (selected_after op.site inv0 sel0 step ip) inv.endpoint.refined.machine sel
    · decide
    · decide
    · decide
    · intro j lt
      have small : (BitVec.ofNat 64 0x44bf88).toNat = 0x44bf88 := by decide
      apply bytes
      rw [small]
      refine ⟨(0x44bf88, 0x44bf88 + 8), ?_, ?_, ?_⟩
      · decide
      · exact Nat.le_add_right _ _
      · exact Nat.add_lt_add_left lt _
  · have empty : savedRow.returns = [] := by rfl
    rw [empty] at mem
    contradiction

private theorem rbx_live {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : Past h) (sel : Control.selected s) (live : ∃ p ∈ registerRow.live, onSpan h (ctxOf s) p) :
    s.regValue .rbx = 0x44bfa8 := by
  obtain ⟨pre, e, v, tail, i, cut, inv0, dec, sel0, anchor, regs, _⟩ :=
    Row.holds_of_regs registerRow register_closed (by simp [registerRow]) rfl (by simp [registerRow])
      inv parts past _ (here_of sel) live
  change (ctxOf s).get .rbx = _
  rw [regs .rbx (by simp [registerRow])]
  have step := anchor_step inv cut dec
  rcases anchor with ⟨_, p, mem, on⟩ | ⟨p, mem, _⟩
  · obtain ⟨point, mov | ⟨op, listed, addr, q, qmem, within⟩⟩ := rbx_anchor p mem
    · have ip : e.before.RIP = 0x400a32 := ip_at on point mov
      have write : e.after.regValue .rbx = e.before.regValue .rsp + 8 :=
        (effectAt F400980P0.row400a32 inv0 sel0 step ip).writes
      rw [write, ConfigFd.Issue.fixedRsp (past cut) sel0 (congrArg BitVec.toNat ip)
        (value := 0x44bfa0) (by decide +kernel)]
      rfl
    · have ip := ip_at on point addr
      have fixed := pop_rsp op listed
      rw [← ip] at fixed
      have pop := op.checked (i := i) (effectAt op.site inv0 sel0 step ip)
      rw [stack_eq (past cut) sel0 fixed] at pop
      have earlier : Past pre := past_prefix past cut
      obtain ⟨pre', e', tail', v', cut', inv', sel', live', word⟩ :=
        saved_value inv0 (past cut) earlier sel0 ⟨q, qmem, within.on on⟩
      exact pop.trans (word.trans (rbx_live inv' (earlier cut') (past_prefix earlier cut') sel' live'))
  · simp [registerRow] at mem
termination_by h.length
decreasing_by simp [cut, cut']

theorem bootRbx : BootRbx := by
  intro h s w inv src past sel ip
  have value := rbx_live inv src.parts (fun cut => (past cut).parts) sel
    ⟨⟨0x400a37,0x400b56,[]⟩, by decide, ConfigFd.Issue.onPlain ip (by decide)⟩
  exact congrArg BitVec.toNat value

end ProvableZdr.Gate.Proof.KfSigkill.ReadBootRbx
