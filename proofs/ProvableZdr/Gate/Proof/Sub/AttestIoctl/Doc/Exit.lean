import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.ExitHolds
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Carry
import ProvableZdr.Gate.Contracts.Receive.LoadSym

/-! # The document exit

`docExitAt`: at `gate_main`'s `0x400d4d` with a non-negative `rax`, the record body at `0x5510e9`
is a document `doc` the session still sends (`Carry`) and `rax` is its size. Backwards along the rows:
`retRow` (anchor `0x400043`, `rax = r11`), `r11Row` (anchor `0x40002a`, `r11 = rax`), `exitRow`
(anchor `0x4030d8`, `rax = r14`, or `0x4057dd`, `rax = -1`, excluded by the sign), `docRow`
(anchor memcpy's RET), then `MemcpyDocLeg` back to the CALL and `DocCall` there. Between rows the
anchor instruction keeps the body (`own_bytes` of the row live there). Each row's anchor step and
stay are quiet (`row_quiet'`), and so is the memcpy body (PID 1 shown, `quiet_of_selected`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser LinuxUser.Machine Sub.Kept Pid1Entries.Phase

/-- At the memcpy CALL the copy is a document the session sends (`Carry`), from `0x44e040 + start`,
with `r14 = rdx = size`. -/
def DocCall : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP.toNat = 0x40309a →
    ch <+: Sub.Kept.callSites h →
    ∃ doc start, Carry h doc ∧ start + doc.size ≤ 0x3000 ∧
      s.regValue .rsi = BitVec.ofNat 64 (0x44e040 + start) ∧ s.regValue .rdi = 0x5510e9 ∧
      s.regValue .rdx = BitVec.ofNat 64 doc.size ∧ s.regValue .r14 = BitVec.ofNat 64 doc.size ∧
      bytesAt s (0x44e040 + start) doc

/-- At `0x400d4d` with a non-negative `rax`: the body is a document the session sends. -/
def DocExitAt : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP.toNat = 0x400d4d →
    (s.regValue .rax).msb = false →
    ∃ doc, Carry h doc ∧ doc.size ≤ 12288 ∧ bytesAt s 0x5510e9 doc ∧
      s.regValue .rax = BitVec.ofNat 64 doc.size

theorem anchored_at {r : Row} (ret : r.returns = []) {h0 : List Edge} {e0 : Edge}
    (anch : r.Anchored h0 e0) : ∃ p ∈ r.anchors, onSpan h0 (ThreadContext.capture e0.before) p := by
  rcases anch with ⟨_, p, mem, on⟩ | ⟨p, mem, _⟩
  · exact ⟨p, mem, on⟩
  · rw [ret] at mem
    cases mem

theorem body_q {r : Row} (bytes : r.bytes = [(0x5510e9, 0x554723)]) {a : Nat}
    (lo : 0x5510e9 ≤ a) (hi : a < 0x554723) : r.Q a :=
  ⟨_, by rw [bytes]; exact List.mem_singleton_self _, lo, hi⟩

theorem docExitAt (memcpy : MemcpyDocLeg) (call : DocCall) (never : ArmExitsNever) :
    DocExitAt := by
  intro h s w inv sel pc pos
  -- `retRow` at `0x400d4d`
  obtain ⟨h0, e0, w0, rest0, i0, eq0, inv0, dec0, sel0, anch0, regs0, bytes0, stay0, _⟩ :=
    ret_holds inv (ctxOf s) (here_of sel) ⟨⟨0x400d4d, 0x400d4d, []⟩, by simp [retRow],
      by show 0x400d4d ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x400d4d; omega,
      List.nil_prefix⟩
  obtain ⟨p0, pm0, on0⟩ := anchored_at rfl anch0
  simp only [retRow, List.mem_singleton] at pm0
  subst pm0
  have ip0 : e0.before.RIP = 0x400043 := pc_of_at rfl rfl on0.1 on0.2.1
  have st0 := anchor_step inv eq0 dec0
  have w0' := (Census.F400014.row400043.step inv0.endpoint.refined.machine sel0 ip0 st0).1.writes
  change e0.after.regValue .rax = e0.before.regValue .r11 at w0'
  have rax0 : s.regValue .rax = e0.before.regValue .r11 := by
    have r := regs0 .rax (by simp [retRow])
    change s.regValue .rax = _ at r
    rw [r, w0']
  have on0' : ∃ p ∈ r11Row.live, onSpan h0 (ThreadContext.capture e0.before) p :=
    ⟨⟨0x40002d, 0x400043, [0x400d48]⟩, by simp [r11Row],
      by show 0x40002d ≤ e0.before.RIP.toNat; rw [ip0]; decide,
      by show e0.before.RIP.toNat ≤ 0x400043; rw [ip0]; decide, on0.2.2⟩
  have keep0 : ∀ a, r11Row.Q a → Control.gateByte e0.after a = Control.gateByte e0.before a := by
    obtain ⟨p, pm, on⟩ := on0'
    exact own_bytes r11_closed (fun _ m => by simp [r11Row] at m) inv0 (parts_of_inv inv0)
      (past_of_inv inv0) sel0 (by rw [ip0]; decide +kernel) pm on st0
  -- `r11Row` at `0x400043`
  obtain ⟨h1, e1, w1, rest1, i1, eq1, inv1, dec1, sel1, anch1, regs1, bytes1, stay1, _⟩ :=
    r11_holds inv0 (ctxOf e0.before) (here_of sel0) on0'
  obtain ⟨p1, pm1, on1⟩ := anchored_at rfl anch1
  simp only [r11Row, List.mem_singleton] at pm1
  subst pm1
  have ip1 : e1.before.RIP = 0x40002a := pc_of_at rfl rfl on1.1 on1.2.1
  have st1 := anchor_step inv0 eq1 dec1
  have w1' := (Census.F400014.row40002a.step inv1.endpoint.refined.machine sel1 ip1 st1).1.writes
  change e1.after.regValue .r11 = e1.before.regValue .rax at w1'
  have r110 : e0.before.regValue .r11 = e1.before.regValue .rax := by
    have r := regs1 .r11 (by simp [r11Row])
    change e0.before.regValue .r11 = _ at r
    rw [r, w1']
  have on1' : ∃ p ∈ exitRow.live, onSpan h1 (ThreadContext.capture e1.before) p :=
    ⟨⟨0x400025, 0x40002a, [0x400d48]⟩, by simp [exitRow],
      by show 0x400025 ≤ e1.before.RIP.toNat; rw [ip1]; decide,
      by show e1.before.RIP.toNat ≤ 0x40002a; rw [ip1]; decide, on1.2.2⟩
  have keep1 : ∀ a, exitRow.Q a → Control.gateByte e1.after a = Control.gateByte e1.before a := by
    obtain ⟨p, pm, on⟩ := on1'
    exact own_bytes exit_closed (fun _ m => by simp [exitRow] at m) inv1 (parts_of_inv inv1)
      (past_of_inv inv1) sel1 (by rw [ip1]; decide +kernel) pm on st1
  -- `exitRow` at `0x40002a`
  obtain ⟨h2, e2, w2, rest2, i2, eq2, inv2, dec2, sel2, anch2, regs2, bytes2, stay2, _⟩ :=
    exit_holds never inv1 (ctxOf e1.before) (here_of sel1) on1'
  obtain ⟨p2, pm2, on2⟩ := anchored_at rfl anch2
  have st2 := anchor_step inv1 eq2 dec2
  have rax1 : e1.before.regValue .rax = e2.after.regValue .rax := by
    have r := regs2 .rax (by simp [exitRow])
    exact r
  simp only [exitRow, List.mem_cons, List.mem_nil_iff, or_false] at pm2
  rcases pm2 with rfl | rfl
  case inr =>
    -- the failure exit: `rax = -1`
    have ip2 : e2.before.RIP = 0x4057dd := pc_of_at rfl rfl on2.1 on2.2.1
    have w2' := (Census.F4011a0P18.row4057dd.step inv2.endpoint.refined.machine sel2 ip2 st2).1.writes
    change e2.after.regValue .rax = _ at w2'
    have neg : s.regValue .rax = e2.after.regValue .rax := by rw [rax0, r110, rax1]
    rw [neg, w2'] at pos
    exact absurd pos (by decide)
  case inl =>
    have ip2 : e2.before.RIP = 0x4030d8 := pc_of_at rfl rfl on2.1 on2.2.1
    have w2' := (Census.F4011a0P07.row4030d8.step inv2.endpoint.refined.machine sel2 ip2 st2).1.writes
    change e2.after.regValue .rax = e2.before.regValue .r14 at w2'
    have on2' : ∃ p ∈ docRow.live, onSpan h2 (ThreadContext.capture e2.before) p :=
      ⟨⟨0x4030a0, 0x4030d8, ch⟩, by simp [docRow],
        by show 0x4030a0 ≤ e2.before.RIP.toNat; rw [ip2]; decide,
        by show e2.before.RIP.toNat ≤ 0x4030d8; rw [ip2]; decide, on2.2.2⟩
    have keep2 : ∀ a, docRow.Q a → Control.gateByte e2.after a = Control.gateByte e2.before a := by
      obtain ⟨p, pm, on⟩ := on2'
      exact own_bytes doc_closed doc_hand inv2 (parts_of_inv inv2)
        (past_of_inv inv2) sel2 (by rw [ip2]; decide +kernel) pm on st2
    -- `docRow` at `0x4030d8`
    obtain ⟨h3, e3, w3, rest3, i3, eq3, inv3, dec3, sel3, anch3, regs3, bytes3, stay3, _⟩ :=
      doc_holds inv2 (ctxOf e2.before) (here_of sel2) on2'
    obtain ⟨p3, pm3, on3⟩ := anchored_at rfl anch3
    simp only [docRow, List.mem_singleton] at pm3
    subst pm3
    have st3 := anchor_step inv2 eq3 dec3
    have r142 : e2.before.regValue .r14 = e3.after.regValue .r14 := regs3 .r14 (by simp [docRow])
    -- memcpy, back to its CALL
    have chain3 : [0x40309a] <+: Sub.Kept.callSites h3 :=
      List.IsPrefix.trans ⟨ch, rfl⟩ on3.2.2
    obtain ⟨pre, cl, body, c, eqC, sites, invC, selC, pcC, _, rel, bodySel⟩ :=
      memcpy inv3 sel3 (by rw [pc_of_at (s := e3.before) rfl rfl on3.1 on3.2.1]; simp)
        dec3 st3 (List.mem_singleton_self _) chain3
    have chC : ch <+: Sub.Kept.callSites pre := by
      have p3 := on3.2.2
      rw [sites] at p3
      exact (List.cons_prefix_cons.mp p3).2
    obtain ⟨doc, start, carry, bound, rsi, rdi, rdx, r14, bytesC⟩ := call invC selC pcC chC
    have sp : cl.before.regValue .rsp = 0x4479d0 := by
      apply BitVec.toNat_inj.mp
      apply invC.endpoint.refined.machine.dispatcher.stack _
        (Control.activeContext selC.1 selC.2)
      left
      change 0x4011b1 ≤ cl.before.RIP.toNat ∧ cl.before.RIP.toNat ≤ 0x4057e4
      rw [pcC]
      decide
    obtain ⟨r14k, _, copy, _⟩ := rel (0x44e040 + start) 0x5510e9 doc.size rsi (by rw [rdi]; rfl)
      rdx (by omega) (by omega) (by omega) (by omega)
      (by right; rw [sp]; show 0x4479d0 ≤ 0x44e040 + start; omega)
      (fun j lt => by rw [Receive.gateByte_of_bytesAt bytesC j lt]; rfl)
    -- the size
    have rax : s.regValue .rax = BitVec.ofNat 64 doc.size := by
      rw [rax0, r110, rax1, w2', r142, r14k, r14]
    -- the body
    have byte : ∀ j < doc.size, Control.gateByte s (0x5510e9 + j) =
        Control.gateByte cl.before (0x44e040 + start + j) := by
      intro j lt
      have q : ∀ {r : Row}, r.bytes = [(0x5510e9, 0x554723)] → r.Q (0x5510e9 + j) :=
        fun b => body_q b (by omega) (by omega)
      rw [bytes0 _ (q rfl), keep0 _ (q rfl), bytes1 _ (q rfl), keep1 _ (q rfl), bytes2 _ (q rfl),
        keep2 _ (q rfl), bytes3 _ (q rfl), copy j lt]
    -- quiet since the CALL
    have q0 := row_quiet' (r := retRow) (by decide +kernel) (by rw [← eq0]; exact inv) sel0 stay0
    have q1 := row_quiet' (r := r11Row) (by decide +kernel) (by rw [← eq1]; exact inv0) sel1 stay1
    have q2 := row_quiet' (r := exitRow) (by decide +kernel) (by rw [← eq2]; exact inv1) sel2 stay2
    have q3 := row_quiet' (r := docRow) (by decide +kernel) (by rw [← eq3]; exact inv2) sel3 stay3
    have qAll : ∀ y ∈ (cl :: body) ++ ((e3 :: rest3) ++ ((e2 :: rest2) ++ ((e1 :: rest1) ++
        (e0 :: rest0)))), Sub.SealSite.QuietEdge y :=
      List.forall_mem_append.mpr ⟨fun y m => quiet_of_selected (bodySel y m),
        List.forall_mem_append.mpr ⟨q3, List.forall_mem_append.mpr ⟨q2,
          List.forall_mem_append.mpr ⟨q1, q0⟩⟩⟩⟩
    refine ⟨doc, (carry.extend qAll).of_eq ?_, by omega, ?_, rax⟩
    · rw [eq0, eq1, eq2, eq3, eqC]
      simp
    · apply Receive.bytesAt_of_gateBytes inv.endpoint.refined.machine sel
      intro k
      rw [byte k.val k.isLt]
      exact Receive.gateByte_of_bytesAt bytesC k.val k.isLt

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
