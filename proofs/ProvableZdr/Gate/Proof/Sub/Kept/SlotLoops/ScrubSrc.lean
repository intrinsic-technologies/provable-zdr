import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubCore

/-! # The byte and word loops of the four request-body scrubs

The source archive supplies the length bound at the loop entry and the register clauses
at earlier iterations. Each backward jump reaches a strictly shorter history. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup
open X86.Syntax (Reg)

theorem prev_step_with_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s)
    {prev cur : Nat} (ip : s.RIP.toNat = cur) (ok : PrevOK (prev, cur) = true)
    {E : KernelState → KernelState → Prop} (stepE : OwnStep prev E) :
    ∃ pre e0 post w0, h = pre ++ e0 :: post ∧ Control.selected e0.before ∧
      e0.before.RIP.toNat = prev ∧ Invariant installed pre e0.before w0 ∧ SourceFacts pre e0.before ∧ E e0.before e0.after ∧
      Machine.ThreadContext.capture s = Machine.ThreadContext.capture e0.after := by
  obtain ⟨pre, e, rest, w0, eq, sel, rip, prior, op, cap⟩ := prev_step_src inv src active ip ok stepE
  exact ⟨pre, e, rest, w0, eq, sel, rip, prior, src_prefix src eq, op, cap⟩

variable {b : Nat} {rP rC : Reg}

/-! ## Chains of previous instructions -/

/-- At the `je` (`b+14`): `rP = 0x4510c0`, `rC = r14 & 7`, ZF of `rC`, and the length bound. -/
theorem entryS (F : ScrubS b rP rC) {h t w} (inv : Invariant installed h t w) (sf : SourceFacts h t)
    (sel : Control.selected t) (ip : t.RIP.toNat = b + 14) :
    t.regValue rP = 0x4510c0 ∧ t.regValue rC = t.regValue .r14 &&& 7 ∧
      (StatusFlags.ofRFLAGS t.RFLAGS).ZF = (t.regValue .r14 &&& 7 == 0) ∧
      (t.regValue .r14).toNat ≤ 0x100010 := by
  obtain ⟨_, e1, _, _, _, sel1, ip1, inv1, sf1, ⟨⟨c1, z1⟩, k1⟩, cap1⟩ := prev_step_with_src inv sf sel ip F.p14 F.s10
  obtain ⟨_, e2, _, _, _, sel2, ip2, inv2, sf2, ⟨p2, k2⟩, cap2⟩ := prev_step_with_src inv1 sf1 sel1 ip1 F.p10 F.s3
  obtain ⟨_, e3, _, _, _, sel3, ip3, inv3, sf3, ⟨c3, k3⟩, cap3⟩ := prev_step_with_src inv2 sf2 sel2 ip2 F.p3 F.s0
  have bnd := F.bound inv3 sf3 sel3 ip3
  have r14 : t.regValue .r14 = e3.before.regValue .r14 := by
    rw [reg_of_cap cap1 .r14, k1 .r14 (by simp), reg_of_cap cap2 .r14, k2 .r14 (by simp),
      reg_of_cap cap3 .r14, k3 .r14 (by simp)]
  have cE : e1.before.regValue rC = e3.before.regValue .r14 := by
    rw [reg_of_cap cap2 rC, k2 rC (by simp), reg_of_cap cap3 rC, c3]
  refine ⟨?_, ?_, ?_, by rw [r14]; exact bnd⟩
  · rw [reg_of_cap cap1 rP, k1 rP (by simp), reg_of_cap cap2 rP, p2]
  · rw [reg_of_cap cap1 rC, c1, cE, r14]
  · rw [flags_of_cap cap1, z1, cE, r14]

/-- At the byte loop's `jne` (`b+25`): one iteration from a strictly earlier store. -/
theorem backS (F : ScrubS b rP rC) {h t w} (inv : Invariant installed h t w) (sf : SourceFacts h t)
    (sel : Control.selected t) (ip : t.RIP.toNat = b + 25) :
    ∃ (pre : List Edge) (x : Edge) (w3 : Cursor), pre.length < h.length ∧
      Invariant installed pre x.before w3 ∧ SourceFacts pre x.before ∧
      Control.selected x.before ∧ x.before.RIP.toNat = b + 16 ∧
      t.regValue rP = x.before.regValue rP + 1 ∧ t.regValue rC = x.before.regValue rC - 1 ∧
      t.regValue .r14 = x.before.regValue .r14 ∧
      (StatusFlags.ofRFLAGS t.RFLAGS).ZF = (x.before.regValue rC - 1 == 0) := by
  obtain ⟨pre1, e1, post1, _, hEq1, sel1, ip1, inv1, sf1, ⟨⟨c1, z1⟩, k1⟩, cap1⟩ :=
    prev_step_with_src inv sf sel ip F.p25 F.s22
  obtain ⟨pre2, e2, post2, _, hEq2, sel2, ip2, inv2, sf2, ⟨p2, k2⟩, cap2⟩ :=
    prev_step_with_src inv1 sf1 sel1 ip1 F.p22 F.s19
  obtain ⟨pre3, e3, post3, w3, hEq3, sel3, ip3, inv3, sf3, ⟨_, k3⟩, cap3⟩ :=
    prev_step_with_src inv2 sf2 sel2 ip2 F.p19 F.s16
  have cE : e1.before.regValue rC = e3.before.regValue rC := by
    rw [reg_of_cap cap2 rC, k2 rC (by simp), reg_of_cap cap3 rC, k3 rC (by simp)]
  refine ⟨pre3, e3, w3, ?_, inv3, sf3, sel3, ip3, ?_, ?_, ?_, ?_⟩
  · subst hEq1 hEq2 hEq3
    simp
  · rw [reg_of_cap cap1 rP, k1 rP (by simp), reg_of_cap cap2 rP, p2, reg_of_cap cap3 rP,
      k3 rP (by simp)]
  · rw [reg_of_cap cap1 rC, c1, cE]
  · rw [reg_of_cap cap1 .r14, k1 .r14 (by simp), reg_of_cap cap2 .r14, k2 .r14 (by simp),
      reg_of_cap cap3 .r14, k3 .r14 (by simp)]
  · rw [flags_of_cap cap1, z1, cE]

/-- At the unrolled loop's `jne` (`b+78`): one iteration from a strictly earlier last store. -/
theorem loopS (F : ScrubS b rP rC) {h t w} (inv : Invariant installed h t w) (sf : SourceFacts h t)
    (sel : Control.selected t) (ip : t.RIP.toNat = b + 78) :
    ∃ (pre : List Edge) (x : Edge) (w3 : Cursor), pre.length < h.length ∧
      Invariant installed pre x.before w3 ∧ SourceFacts pre x.before ∧
      Control.selected x.before ∧ x.before.RIP.toNat = b + 67 ∧
      t.regValue rP = x.before.regValue rP + 8 ∧ t.regValue rC = x.before.regValue rC ∧
      (StatusFlags.ofRFLAGS t.RFLAGS).ZF =
        (x.before.regValue rP + 8 - x.before.regValue rC == 0) := by
  obtain ⟨pre1, e1, post1, _, hEq1, sel1, ip1, inv1, sf1, ⟨z1, k1⟩, cap1⟩ :=
    prev_step_with_src inv sf sel ip F.p78 F.s75
  obtain ⟨pre2, e2, post2, _, hEq2, sel2, ip2, inv2, sf2, ⟨p2, k2⟩, cap2⟩ :=
    prev_step_with_src inv1 sf1 sel1 ip1 F.p75 F.s71
  obtain ⟨pre3, e3, post3, w3, hEq3, sel3, ip3, inv3, sf3, ⟨_, k3⟩, cap3⟩ :=
    prev_step_with_src inv2 sf2 sel2 ip2 F.p71 F.s67
  have pE : e1.before.regValue rP = e3.before.regValue rP + 8 := by
    rw [reg_of_cap cap2 rP, p2, reg_of_cap cap3 rP, k3 rP (by simp)]
  have cE : e1.before.regValue rC = e3.before.regValue rC := by
    rw [reg_of_cap cap2 rC, k2 rC (by simp), reg_of_cap cap3 rC, k3 rC (by simp)]
  refine ⟨pre3, e3, w3, ?_, inv3, sf3, sel3, ip3, ?_, ?_, ?_⟩
  · subst hEq1 hEq2 hEq3
    simp
  · rw [reg_of_cap cap1 rP, k1 rP (by simp), pE]
  · rw [reg_of_cap cap1 rC, k1 rC (by simp), cE]
  · rw [flags_of_cap cap1, z1, pE, cE]

/-! ## The invariants -/

theorem a_indS (F : ScrubS b rP rC) : ∀ n {h s w}, h.length ≤ n → Invariant installed h s w → SourceFacts h s →
    Control.selected s → s.RIP.toNat = b + 16 → IA rP rC s.regValue := by
  intro n
  induction n with
  | zero =>
    intro h s w len inv sf sel ip
    obtain ⟨h0, e0, _, rest, _, hEq, _⟩ :=
      holds_of_src F.closedA rfl rfl inv sf _ (here_capture sel) (onA b rP rC ip)
    rw [hEq] at len
    simp at len
  | succ n ih =>
    intro h s w len inv sf sel ip
    have on := onA b rP rC (h := h) ip
    obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, regs, _, stay, _⟩ :=
      holds_of_src F.closedA rfl rfl inv sf _ (here_capture sel) on
    have st := (after_edge (hEq ▸ inv.reached)).1
    rw [dec] at st
    have len0 : h0.length + 1 ≤ n + 1 := by rw [hEq] at len; simp at len; omega
    have eP : s.regValue rP = e0.after.regValue rP := regs rP (by simp [rowA])
    have eC : s.regValue rC = e0.after.regValue rC := regs rC (by simp [rowA])
    have eR : s.regValue .r14 = e0.after.regValue .r14 := regs .r14 (by simp [rowA])
    show (s.regValue .r14).toNat ≤ 0x100010 ∧ _
    rw [eP, eC, eR]
    rcases anch with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · simp only [rowA, List.mem_cons, List.mem_nil_iff, or_false] at pm
      rcases pm with rfl | rfl
      · -- `je` at `b+14`, falling through
        obtain ⟨ipN, _⟩ := rip_of_on pon
        obtain ⟨selU, keep, dir, _, fall⟩ := F.j14.step inv0 sel0 ipN st
        have fz : e0.after.RIP.toNat = b + 16 := by
          rcases dir with d | d
          · exfalso
            obtain ⟨g, onU⟩ := after_anchor_on inv (here_capture sel) on hEq stay selU
              (by rw [d]; exact F.r27)
            refine off_spans d (fun p m => ?_) onU
            simp only [rowA, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
              or_false] at m
            rcases m with rfl | rfl | rfl <;> simp <;> omega
          · exact d
        have z := fall fz
        obtain ⟨tP, tC, tZ, tB⟩ := entryS F inv0 (src_prefix sf hEq) sel0 ipN
        rw [condHolds_4, tZ] at z
        rw [keep rP, keep rC, keep .r14, tP, tC]
        exact ia_entry tB z
      · -- `jne` at `b+25`, taken
        obtain ⟨ipN, _⟩ := rip_of_on pon
        obtain ⟨selU, keep, dir, taken, _⟩ := F.j25.step inv0 sel0 ipN st
        have tk : e0.after.RIP.toNat = b + 16 := by
          rcases dir with d | d
          · exact d
          · exfalso
            obtain ⟨g, onU⟩ := after_anchor_on inv (here_capture sel) on hEq stay selU
              (by rw [d]; exact F.r27)
            refine off_spans d (fun p m => ?_) onU
            simp only [rowA, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
              or_false] at m
            rcases m with rfl | rfl | rfl <;> simp <;> omega
        have z := taken tk
        obtain ⟨pre, x, w3, lt, inv3, sf3, sel3, ip3, tP, tC, tR, tZ⟩ := backS F inv0 (src_prefix sf hEq) sel0 ipN
        rw [condHolds_5, tZ, Bool.not_eq_true'] at z
        have ia := ih (h := pre) (by omega) inv3 sf3 sel3 ip3
        rw [keep rP, keep rC, keep .r14, tP, tC, tR]
        exact ia_back ia z
    · simp [rowA] at pm

theorem a_atS (F : ScrubS b rP rC) {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (sel : Control.selected s)
    (ip : s.RIP.toNat = b + 16) : IA rP rC s.regValue :=
  a_indS F _ (Nat.le_refl _) inv sf sel ip

theorem b_atS (F : ScrubS b rP rC) {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (sel : Control.selected s)
    (lo : b + 27 ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ b + 31) : IB rP s.regValue := by
  have on : ∃ p ∈ (rowB b rP).live, onSpan h (Machine.ThreadContext.capture s) p :=
    ⟨_, by simp [rowB], on_in lo hi⟩
  obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, regs, _, stay, _⟩ :=
    holds_of_src F.closedB rfl rfl inv sf _ (here_capture sel) on
  have st := (after_edge (hEq ▸ inv.reached)).1
  rw [dec] at st
  have eP : s.regValue rP = e0.after.regValue rP := regs rP (by simp [rowB])
  have eR : s.regValue .r14 = e0.after.regValue .r14 := regs .r14 (by simp [rowB])
  show (s.regValue .r14).toNat ≤ 0x100010 ∧ _
  rw [eP, eR]
  rcases anch with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
  · simp only [rowB, List.mem_cons, List.mem_nil_iff, or_false] at pm
    rcases pm with rfl | rfl
    · -- `je` at `b+14`, taken
      obtain ⟨ipN, _⟩ := rip_of_on pon
      obtain ⟨selU, keep, dir, taken, _⟩ := F.j14.step inv0 sel0 ipN st
      have tk : e0.after.RIP.toNat = b + 27 := by
        rcases dir with d | d
        · exact d
        · exfalso
          obtain ⟨g, onU⟩ := after_anchor_on inv (here_capture sel) on hEq stay selU
            (by rw [d]; exact F.r16)
          refine off_spans d (fun p m => ?_) onU
          simp only [rowB, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
            or_false] at m
          rcases m with rfl | rfl | rfl <;> simp <;> omega
      have z := taken tk
      obtain ⟨tP, _, tZ, tB⟩ := entryS F inv0 (src_prefix sf hEq) sel0 ipN
      rw [condHolds_4, tZ] at z
      rw [keep rP, keep .r14, tP]
      exact ib_entry tB z
    · -- `jne` at `b+25`, falling through
      obtain ⟨ipN, _⟩ := rip_of_on pon
      obtain ⟨selU, keep, dir, _, fall⟩ := F.j25.step inv0 sel0 ipN st
      have fz : e0.after.RIP.toNat = b + 27 := by
        rcases dir with d | d
        · exfalso
          obtain ⟨g, onU⟩ := after_anchor_on inv (here_capture sel) on hEq stay selU
            (by rw [d]; exact F.r16)
          refine off_spans d (fun p m => ?_) onU
          simp only [rowB, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
            or_false] at m
          rcases m with rfl | rfl | rfl <;> simp <;> omega
        · exact d
      have z := fall fz
      obtain ⟨pre, x, w3, _, inv3, sf3, sel3, ip3, tP, tC, tR, tZ⟩ := backS F inv0 (src_prefix sf hEq) sel0 ipN
      rw [condHolds_5, tZ, Bool.not_eq_false'] at z
      have ia := a_atS F inv3 sf3 sel3 ip3
      rw [keep rP, keep .r14, tP, tR]
      exact ib_back ia z
  · simp [rowB] at pm

/-- The word loop carries its end pointer from the initial length calculation. -/
theorem c_end_indS (F : ScrubS b rP rC) : ∀ n {h s w}, h.length ≤ n → Invariant installed h s w → SourceFacts h s →
    Control.selected s → b + 40 ≤ s.RIP.toNat → s.RIP.toNat ≤ b + 67 → IC rP rC s.regValue ∧ (s.regValue rC).toNat ≤ 0x5510d0 := by
  intro n
  induction n with
  | zero =>
    intro h s w len inv sf sel lo hi
    obtain ⟨h0, e0, _, rest, _, hEq, _⟩ :=
      holds_of_src F.closedC rfl rfl inv sf _ (here_capture sel) (onC b rP rC lo hi)
    rw [hEq] at len
    simp at len
  | succ n ih =>
    intro h s w len inv sf sel lo hi
    have on := onC b rP rC (h := h) lo hi
    obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, regs, _, stay, _⟩ :=
      holds_of_src F.closedC rfl rfl inv sf _ (here_capture sel) on
    have st := (after_edge (hEq ▸ inv.reached)).1
    rw [dec] at st
    have len0 : h0.length + 1 ≤ n + 1 := by rw [hEq] at len; simp at len; omega
    have eP : s.regValue rP = e0.after.regValue rP := regs rP (by simp [rowC])
    have eC : s.regValue rC = e0.after.regValue rC := regs rC (by simp [rowC])
    simp only [IC]
    rw [eP, eC]
    rcases anch with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · simp only [rowC, List.mem_cons, List.mem_nil_iff, or_false] at pm
      rcases pm with rfl | rfl
      · -- `lea` at `b+33`, after the `jb` fell through
        obtain ⟨ipN, _⟩ := rip_of_on pon
        obtain ⟨_, cL, kL⟩ := F.s33.step inv0 sel0 ipN st
        obtain ⟨_, e1, _, _, _, sel1, ip1, inv1, sf1, ⟨k1, _, _, fall1⟩, cap1⟩ :=
          prev_step_with_src inv0 (src_prefix sf hEq) sel0 ipN F.p33 F.j31
        have fz : e1.after.RIP.toNat = b + 33 := by rw [← rip_of_cap cap1]; exact ipN
        have cf := fall1 fz
        rw [condHolds_2] at cf
        have ib := b_atS F inv1 sf1 sel1 (by omega) (by omega)
        obtain ⟨_, e2, _, _, _, _, _, _, _, ⟨c2, k2⟩, cap2⟩ := prev_step_with_src inv1 sf1 sel1 ip1 F.p31 F.s27
        rw [flags_of_cap cap2, c2] at cf
        have r1 : e1.before.regValue .r14 = e2.before.regValue .r14 := by
          rw [reg_of_cap cap2 .r14, k2 .r14 (by simp)]
        have r0 : e0.before.regValue .r14 = e1.before.regValue .r14 := by
          rw [reg_of_cap cap1 .r14, k1 .r14]
        have p0 : e0.before.regValue rP = e1.before.regValue rP := by
          rw [reg_of_cap cap1 rP, k1 rP]
        rw [kL rP (by simp), cL, p0, r0]
        rw [← r1] at cf
        refine ⟨ic_lea ib.1 ib.2 cf, ?_⟩
        have bound := ib.1
        rw [BitVec.toNat_add]
        change ((e1.before.regValue .r14).toNat + 0x4510c0) % 2^64 ≤ 0x5510d0
        omega
      · -- `jne` at `b+78`, taken
        obtain ⟨ipN, _⟩ := rip_of_on pon
        obtain ⟨selU, keep, dir, taken, _⟩ := F.j78.step inv0 sel0 ipN st
        have tk : e0.after.RIP.toNat = b + 40 := by
          rcases dir with d | d
          · exact d
          · exfalso
            obtain ⟨g, onU⟩ := after_anchor_on inv (here_capture sel) on hEq stay selU
              (by rw [d]; exact F.r80)
            refine off_spans d (fun p m => ?_) onU
            simp only [rowC, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
              or_false] at m
            rcases m with rfl | rfl | rfl <;> simp <;> omega
        have z := taken tk
        obtain ⟨pre, x, w3, lt, inv3, sf3, sel3, ip3, tP, tC, tZ⟩ := loopS F inv0 (src_prefix sf hEq) sel0 ipN
        rw [condHolds_5, tZ, Bool.not_eq_true'] at z
        have ic := ih (h := pre) (by omega) inv3 sf3 sel3 (by omega) (by omega)
        rw [keep rP, keep rC, tP, tC]
        exact ⟨ic_loop ic.1 z, ic.2⟩
    · simp [rowC] at pm

theorem c_indS (F : ScrubS b rP rC) : ∀ n {h s w}, h.length ≤ n → Invariant installed h s w → SourceFacts h s →
    Control.selected s → b + 40 ≤ s.RIP.toNat → s.RIP.toNat ≤ b + 67 → IC rP rC s.regValue :=
  fun n {_ _ _} len inv sf sel lo hi => (c_end_indS F n len inv sf sel lo hi).1

theorem c_atS (F : ScrubS b rP rC) {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (sel : Control.selected s)
    (lo : b + 40 ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ b + 67) : IC rP rC s.regValue :=
  c_indS F _ (Nat.le_refl _) inv sf sel lo hi

/-! ## The stores -/

theorem storeCS (F : ScrubS b rP rC) {pc k : Nat} (hk : k < 8) (lo : b + 40 ≤ pc) (hi : pc ≤ b + 67)
    (spec : WriteCensus.WriteSpec (BitVec.ofNat 64 pc) (.regDisp rP.fin (BitVec.ofNat 64 k) 1))
    {h s w i u es} (inv : Invariant installed h s w) (sf : SourceFacts h s) (sel : Control.selected s)
    (ip : s.RIP.toNat = pc) (step : Engine.step P s (.run i) = .next u es) :
    ∀ a, Sub.MTruncate.ChildSlotAddress a → Control.gateByte u a = Control.gateByte s a := by
  have ic := c_atS F inv sf sel (by omega) (by omega)
  obtain ⟨c1, c2, _⟩ := ic
  have cl := (s.regValue rC).isLt
  have kk : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine keep_of_regDisp spec inv sel (ripOf ip (by have := F.small; omega)) step ?_ ?_
  · rw [gpr_eq, kk]; omega
  · intro j hj
    rw [gpr_eq, kk]
    unfold Sub.MTruncate.ChildSlotAddress
    omega

theorem scrub_keepS (F : ScrubS b rP rC) : ∀ pc ∈ scrubPCs b, ∀ {h s w i u es},
    Invariant installed h s w → SourceFacts h s → Control.selected s → s.RIP.toNat = pc →
    Engine.step P s (.run i) = .next u es →
    ∀ a, Sub.MTruncate.ChildSlotAddress a → Control.gateByte u a = Control.gateByte s a := by
  intro pc mem h s w i u es inv sf sel ip step
  simp only [scrubPCs, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨_, a2, a3, a4⟩ := a_atS F inv sf sel ip
    have kk : (BitVec.ofNat 64 0).toNat = 0 := rfl
    refine keep_of_regDisp F.w16 inv sel (ripOf ip (by have := F.small; omega)) step ?_ ?_
    · rw [gpr_eq, kk]; omega
    · intro j hj
      rw [gpr_eq, kk]
      unfold Sub.MTruncate.ChildSlotAddress
      omega
  · exact storeCS F (k := 0) (by omega) (by omega) (by omega) F.w40 inv sf sel ip step
  · exact storeCS F (k := 1) (by omega) (by omega) (by omega) F.w43 inv sf sel ip step
  · exact storeCS F (k := 2) (by omega) (by omega) (by omega) F.w47 inv sf sel ip step
  · exact storeCS F (k := 3) (by omega) (by omega) (by omega) F.w51 inv sf sel ip step
  · exact storeCS F (k := 4) (by omega) (by omega) (by omega) F.w55 inv sf sel ip step
  · exact storeCS F (k := 5) (by omega) (by omega) (by omega) F.w59 inv sf sel ip step
  · exact storeCS F (k := 6) (by omega) (by omega) (by omega) F.w63 inv sf sel ip step
  · exact storeCS F (k := 7) (by omega) (by omega) (by omega) F.w67 inv sf sel ip step

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
