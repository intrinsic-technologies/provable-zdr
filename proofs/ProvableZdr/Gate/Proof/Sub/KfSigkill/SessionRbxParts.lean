import ProvableZdr.Gate.Proof.Sub.KfSigkill.SessionRbxPartsRows
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Census.Rows.F406060
import ProvableZdr.Gate.Census.Rows.F4062b0
import ProvableZdr.Gate.Census.Rows.F406310
import ProvableZdr.Gate.Census.Rows.F4063b0
import ProvableZdr.Gate.Census.Rows.F406520
import ProvableZdr.Gate.Census.Rows.F406720

/-! # The session pointer at the three crypto argument computations

At the first anchor `mov %rdi,%rbx` copies the phase argument. At every other anchor,
a pop restores the word written by an earlier push at another live position of the
same RBX row. Both rows read their history from the supplied parts. -/

namespace ProvableZdr.Gate.Proof.KfSigkill.SessionRbxParts
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge X86Proofs CallSetup Census Sub.Kept Session

private def Saves (row : GateEffectSite) : Prop :=
  ∀ {s u : KernelState} {i : StepInputs}, (row.effect (attemptState s i.bits)).Holds s u →
    memLoad u.external (s.regValue .rsp - 8) 64 = s.regValue .rbx

private def Restores (row : GateEffectSite) : Prop :=
  ∀ {s u : KernelState} {i : StepInputs}, (row.effect (attemptState s i.bits)).Holds s u →
    u.regValue .rbx = memLoad s.external (s.regValue .rsp) 64

private structure Access (action : GateEffectSite → Prop) where
  site : GateEffectSite
  word : SavedWord
  checked : action site

private noncomputable def pushes : List (Access Saves) := [
  ⟨F406060.row406063, .b0, fun step => step.writes.2⟩,
  ⟨F4062b0.row4062b0, .c0, fun step => step.writes.2⟩,
  ⟨F406310.row406312, .b8, fun step => step.writes.2⟩,
  ⟨F4063b0.row4063b6, .a8, fun step => step.writes.2⟩,
  ⟨F406520.row406526, .a8, fun step => step.writes.2⟩,
  ⟨F406720.row40672a, .a0, fun step => step.writes.2⟩]

private noncomputable def pops : List (Access Restores) := [
  ⟨F406060.row4060b9, .b0, fun step => step.writes.1⟩,
  ⟨F4062b0.row4062f5, .c0, fun step => step.writes.1⟩,
  ⟨F4062b0.row406303, .c0, fun step => step.writes.1⟩,
  ⟨F406310.row40635c, .b8, fun step => step.writes.1⟩,
  ⟨F406310.row406398, .b8, fun step => step.writes.1⟩,
  ⟨F4063b0.row406400, .a8, fun step => step.writes.1⟩,
  ⟨F406520.row406570, .a8, fun step => step.writes.1⟩,
  ⟨F406720.row4067e7, .a0, fun step => step.writes.1⟩]

set_option maxRecDepth 65536

/-- The fixed stack bounds place each access at its saved word. -/
private theorem push_rsp : ∀ op ∈ pushes,
    Sub.Pid1Stack.rspIn op.site.pc.toNat = (op.word.addr + 8, op.word.addr + 8) := by decide +kernel

private theorem pop_rsp : ∀ op ∈ pops,
    Sub.Pid1Stack.rspIn op.site.pc.toNat = (op.word.addr, op.word.addr) := by decide +kernel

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
private theorem push_anchor (word : SavedWord) : ∀ p ∈ word.row.anchors, p.lo = p.hi ∧
    ∃ op ∈ pushes, op.word = word ∧ p.lo = op.site.pc.toNat ∧ ∃ q ∈ rbxRow.live, Within p q := by
  cases word <;> decide +kernel

/-- Each pop anchor is within its word's live span on that call chain. -/
private theorem rbx_anchor : ∀ p ∈ rbxRow.anchors, p.lo = p.hi ∧
    (p.lo = 0x4011b1 ∨ ∃ op ∈ pops, p.lo = op.site.pc.toNat ∧ ∃ q ∈ op.word.row.live, Within p q) := by
  decide +kernel

/-- The bytes at a pop still hold the RBX value at the earlier push. -/
private theorem saved_value (word : SavedWord) {h s w} (inv : Invariant installed h s w)
    (parts : Parts h s) (past : Past h) (sel : Control.selected s)
    (live : ∃ q ∈ word.row.live, onSpan h (ctxOf s) q) :
    ∃ pre e tail v, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧
      Control.selected e.before ∧ (∃ q ∈ rbxRow.live, onSpan pre (ctxOf e.before) q) ∧
      memLoad s.external (BitVec.ofNat 64 word.addr) 64 = e.before.regValue .rbx := by
  obtain ⟨pre, e, v, tail, i, cut, inv0, dec, sel0, anchor, _, bytes, _⟩ :=
    word.holds inv parts past _ (here_of sel) live
  rcases anchor with ⟨_, p, mem, on⟩ | ⟨p, mem, _⟩
  · obtain ⟨point, op, listed, same, addr, q, qmem, within⟩ := push_anchor word p mem
    have ip := ip_at on point addr
    have step := anchor_step inv cut dec
    have fixed := push_rsp op listed
    rw [same, ← ip] at fixed
    have push := op.checked (i := i) (effectAt op.site inv0 sel0 step ip)
    rw [stack_eq (past cut) sel0 fixed,
      show BitVec.ofNat 64 (word.addr + 8) - 8 = BitVec.ofNat 64 word.addr by cases word <;> decide] at push
    obtain ⟨v', inv'⟩ := after_inv inv cut
    refine ⟨pre, e, tail, v, cut, inv0, sel0, ⟨q, qmem, within.on on⟩, Eq.trans ?_ push⟩
    apply Receive.memLoad_of_gateByte_eq inv'.endpoint.refined.machine
      (selected_after op.site inv0 sel0 step ip) inv.endpoint.refined.machine sel
    · cases word <;> decide
    · cases word <;> decide
    · decide
    · intro j lt
      have small : (BitVec.ofNat 64 word.addr).toNat = word.addr := by cases word <;> decide
      apply bytes
      rw [small]
      refine ⟨(word.addr, word.addr + 8), ?_, ?_, ?_⟩
      · cases word <;> decide
      · exact Nat.le_add_right _ _
      · exact Nat.add_lt_add_left lt _
  · have empty : word.row.returns = [] := by cases word <;> rfl
    rw [empty] at mem
    contradiction

private theorem rbx_live {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : Past h) (sel : Control.selected s) (live : ∃ p ∈ rbxRow.live, onSpan h (ctxOf s) p) :
    s.regValue .rbx = 0x44e040 := by
  obtain ⟨pre, e, v, tail, i, cut, inv0, dec, sel0, anchor, regs, _⟩ :=
    Row.holds_of_regs rbxRow rbx_closed (by simp [rbxRow]) rfl (by simp [rbxRow])
      inv parts past _ (here_of sel) live
  change (ctxOf s).get .rbx = _
  rw [regs .rbx (by simp [rbxRow])]
  have step := anchor_step inv cut dec
  rcases anchor with ⟨_, p, mem, on⟩ | ⟨p, mem, _⟩
  · obtain ⟨point, mov | ⟨op, listed, addr, q, qmem, within⟩⟩ := rbx_anchor p mem
    · have ip : e.before.RIP = 0x4011b1 := ip_at on point mov
      have write : e.after.regValue .rbx = e.before.regValue .rdi :=
        (effectAt F4011a0P00.row4011b1 inv0 sel0 step ip).writes
      exact write.trans (rdi_at_entry_mov inv0 (past cut) (past_prefix past cut) sel0 ip)
    · have ip := ip_at on point addr
      have fixed := pop_rsp op listed
      rw [← ip] at fixed
      have pop := op.checked (i := i) (effectAt op.site inv0 sel0 step ip)
      rw [stack_eq (past cut) sel0 fixed] at pop
      have earlier : Past pre := past_prefix past cut
      obtain ⟨pre', e', tail', v', cut', inv', sel', live', word⟩ :=
        saved_value op.word inv0 (past cut) earlier sel0 ⟨q, qmem, within.on on⟩
      exact pop.trans (word.trans (rbx_live inv' (earlier cut') (past_prefix earlier cut') sel' live'))
  · simp [rbxRow] at mem
termination_by h.length
decreasing_by simp [cut, cut']

/-- The session pointer at the three LEAs that form the crypto arguments. -/
theorem rbx_at {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (sel : Control.selected s) (pc : s.RIP = 0x40122f ∨ s.RIP = 0x40136d ∨ s.RIP = 0x4012e0) :
    s.regValue .rbx = 0x44e040 := by
  apply rbx_live inv parts past sel
  rcases pc with pc | pc | pc
  · exact ⟨⟨0x4011b4, 0x40122f, []⟩, by decide, by show _ ≤ s.RIP.toNat; rw [pc]; decide,
      by show s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
  · exact ⟨⟨0x40133a, 0x4013a2, []⟩, by decide, by show _ ≤ s.RIP.toNat; rw [pc]; decide,
      by show s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
  · exact ⟨⟨0x4012ad, 0x4012e7, []⟩, by decide, by show _ ≤ s.RIP.toNat; rw [pc]; decide,
      by show s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩

end ProvableZdr.Gate.Proof.KfSigkill.SessionRbxParts
