import ProvableZdr.Gate.Proof.Sub.KfSigkill.CryptoRows
import ProvableZdr.Gate.Proof.Sub.KfSigkill.CryptoSteps

/-! # The crypto CALL output registers from the rows

`Sub.Pid1Stack.cryptoOutputRegisters` asks for the pointer and length registers at each crypto
CALL. This file proves them CALL by CALL (`regs_<pc>`), from the rows of `CryptoRows.lean`:
* each row holds at the source of every edge using `Row.holds_of_regs` with current and
  earlier parts;
* `v_<row>` reads the row's register off its anchor step (`CryptoSteps.val_<pc>`): `%rsp` is
  `phaseSP` on `gate_phase`'s own frame (`DispatcherFrame.stack`), a copy `mov` reads the row it
  copies at the anchor, a `jae` row gets its bound from the `cmp` before it (`ctx_of_pred`);
* `regs_<pc>` takes the last step by hand: PID 1's context at the CALL is the one its step at the
  CALL's only predecessor produced (`ctx_of_pred`), and that step writes or keeps each register.

Explicit premises:
* `RbxAnchorsFor`: `rbx = 0x44e040` at the three session-pointer `lea`s `0x40122f`, `0x40136d`,
  `0x4012e0` (`Kept.Session.rbxRow`, in source form);
* `SealR8For`: `r8 = 0x5510f1` at `gcm_seal`'s CALL `0x40659f` (the r15 row through
  `cleanup`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill.CryptoRegs
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86Proofs CallSetup Census Sub.Kept CryptoRows CryptoSteps

variable {F : List Edge → KernelState → Prop} [CryptoHistory F]

/-! ## Premises -/

/-- `rbx` holds the session pointer at the three session-pointer `lea`s of the decrypt and seal
arms (`rbxRow` is live there: spans `⟨0x4011b4,0x40122f⟩`, `⟨0x4012ad,0x4012e7⟩`,
`⟨0x40133a,0x4013a2⟩`). -/
def RbxAnchorsFor (F : List Edge → KernelState → Prop) : Prop :=
  ∀ {h s w}, Invariant installed h s w → F h s → Control.selected s →
    (s.RIP = 0x40122f ∨ s.RIP = 0x40136d ∨ s.RIP = 0x4012e0) → s.regValue .rbx = 0x44e040

/-- `r8` holds the reply buffer pointer at `gcm_seal`'s CALL. -/
def SealR8For (F : List Edge → KernelState → Prop) : Prop :=
  ∀ {h s w}, Invariant installed h s w → F h s → Control.selected s →
    s.RIP = 0x40659f → (s.regValue .r8).toNat = 0x5510f1

/-! ## Small facts (copied from `Kept.BodyLength`) -/

theorem rip_of_on {h : List Edge} {ctx : ThreadContext} {pc : Nat} {chain : List Nat}
    (on : onSpan h ctx ⟨pc, pc, chain⟩) : ctx.RIP.toNat = pc ∧ chain <+: callSites h := by
  obtain ⟨lo, hi, ch⟩ := on
  exact ⟨by dsimp only at lo hi; omega, ch⟩

theorem not_on_of_all {L : List Span} {pc : Nat}
    (ok : L.all (fun p => !(decide (p.lo ≤ pc) && decide (pc ≤ p.hi))) = true)
    {h : List Edge} {ctx : ThreadContext} (ip : ctx.RIP.toNat = pc) :
    ¬ ∃ p ∈ L, onSpan h ctx p := by
  rintro ⟨p, mem, lo, hi, _⟩
  have := List.all_eq_true.mp ok p mem
  rw [ip] at lo hi
  simp [lo, hi] at this

theorem after_edge {h0 rest : List Edge} {e0 : Edge} {s : KernelState}
    (reach : Reached installed (h0 ++ e0 :: rest) s) :
    Engine.step P e0.before e0.decision = .next e0.after e0.events ∧
    ((rest = [] ∧ s = e0.after) ∨ ∃ x post, rest = x :: post ∧ x.before = e0.after) := by
  obtain ⟨st, path⟩ := last_segment reach
  refine ⟨st, ?_⟩
  cases rest with
  | nil => cases path; exact .inl ⟨rfl, rfl⟩
  | cons x post => cases path; exact .inr ⟨_, _, rfl, rfl⟩

theorem after_anchor_on {r : Row} {h : List Edge} {s : KernelState} {w : Cursor}
    {ctx : ThreadContext} (inv : Invariant installed h s w) (here : Here s ctx)
    (on : ∃ p ∈ r.live, onSpan h ctx p) {h0 rest : List Edge} {e0 : Edge}
    (hEq : h = h0 ++ e0 :: rest)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p)
    (selU : Control.selected e0.after) (reachedU : ReleasePC.reached e0.after.RIP.toNat = true) :
    ∃ g, ∃ p ∈ r.live ++ r.anchors, onSpan g (ThreadContext.capture e0.after) p := by
  have reach : Reached installed (h0 ++ e0 :: rest) s := hEq ▸ inv.reached
  rcases (after_edge reach).2 with ⟨rfl, rfl⟩ | ⟨x, post, rfl, xb⟩
  · obtain ⟨p, mem, onp⟩ := on
    rw [here_selected selU here] at onp
    exact ⟨h, p, List.mem_append_left _ mem, onp⟩
  · have hx : Here x.before (ThreadContext.capture x.before) := here_capture (xb ▸ selU)
    obtain ⟨p, mem, onp⟩ := stay [] x post rfl _ hx (by rw [xb]; exact reachedU)
    rw [xb] at onp
    exact ⟨_, p, mem, onp⟩

/-- PID 1 selected at `pc` is on a span `⟨lo, hi, []⟩` around `pc`. -/
theorem on_of_ip {h : List Edge} {s : KernelState} {L : List Span} {lo hi : Nat} {pc : BitVec 64}
    (mem : (⟨lo, hi, []⟩ : Span) ∈ L) (ip : s.RIP = pc) (l : lo ≤ pc.toNat) (r : pc.toNat ≤ hi) :
    ∃ p ∈ L, onSpan h (ThreadContext.capture s) p :=
  ⟨_, mem, show lo ≤ s.RIP.toNat by rw [ip]; exact l, show s.RIP.toNat ≤ hi by rw [ip]; exact r,
    List.nil_prefix⟩

/-! ## Register values at an anchor -/

/-- `%rsp` on `gate_phase`'s own frame. -/
theorem rsp_phase {h s} (m : Control.MachineControl h s) (sel : Control.selected s)
    (lo : 0x4011b1 ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x4057e4) : s.regValue .rsp = 0x4479d0 :=
  BitVec.eq_of_toNat_eq (m.dispatcher.stack _ (Control.activeContext sel.1 sel.2) (.inl ⟨lo, hi⟩))

/-- A one-anchor register row at a live position of PID 1: the anchor step, its source facts, and
the register's value at its end. -/
theorem since_anchor (r : Row) (a : Nat) (reg : X86.Syntax.Reg) (closed : r.closed = true)
    (noBytes : r.bytes = []) (hand0 : r.byHand = []) (dead0 : r.dead = []) (ret0 : r.returns = [])
    (anch : r.anchors = [Span.at a]) (mem : reg ∈ r.regs)
    {h s w} (inv : Invariant installed h s w) (src : F h s) (sel : Control.selected s)
    (on : ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p) :
    ∃ h0 e0 rest c i, h = h0 ++ e0 :: rest ∧ Invariant installed h0 e0.before c ∧
      F h0 e0.before ∧ Engine.step P e0.before (.run i) = .next e0.after e0.events ∧
      Control.selected e0.before ∧ e0.before.RIP.toNat = a ∧
      s.regValue reg = e0.after.regValue reg ∧
      (∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
        ReleasePC.reached ctx'.RIP.toNat = true →
        ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) := by
  have holds := Row.holds_of_regs r closed (by simp [hand0]) noBytes (by simp [dead0]) inv
    (CryptoHistory.parts src) (CryptoHistory.past src)
  obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anchd, regs, _, stay, _⟩ :=
    holds _ (here_capture sel) on
  have st := (after_edge (hEq ▸ inv.reached)).1
  rw [dec] at st
  rcases anchd with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
  · rw [anch, List.mem_singleton] at pm
    subst pm
    exact ⟨h0, e0, rest, w0, i, hEq, inv0, CryptoHistory.earlier src hEq, st, sel0,
      (rip_of_on pon).1, regs reg mem, stay⟩
  · rw [ret0] at pm
    simp at pm

/-! ### The `jae` rows and the clock row -/

theorem reached_405713 : ReleasePC.reached 0x405713 = true := by decide +kernel

theorem off_r15_401256_405713 : (r15_401256.live ++ r15_401256.anchors).all
    (fun p => !(decide (p.lo ≤ 0x405713) && decide (0x405713 ≤ p.hi))) = true := by decide +kernel

/-- The `jae` row: the fall-through of `cmp r15, 0x100009; jae` bounds `r15`. -/
theorem v_r15_401256 {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r15_401256.live, onSpan h (ThreadContext.capture s) p) :
    (s.regValue .r15).toNat < 0x100009 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, stay⟩ :=
    since_anchor r15_401256 0x401219 .r15 r15_401256_closed rfl rfl rfl rfl rfl (by simp [r15_401256]) inv src sel on
  have ip0 : e0.before.RIP = 0x401219 := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  obtain ⟨selU, keep, dir, cf⟩ := jae_401219 m0 sel0 ip0 st
  have fall : e0.after.RIP = 0x40121f := by
    rcases dir with d | d
    · exfalso
      obtain ⟨g, onU⟩ := after_anchor_on inv (here_capture sel) on hEq stay selU
        (by rw [d]; exact reached_405713)
      exact not_on_of_all off_r15_401256_405713 (by show e0.after.RIP.toNat = _; rw [d]; rfl) onU
    · exact d
  have c0 := cf fall
  obtain ⟨h1, e1, mid, c1, i1, hEq1, inv1, src1, dec1, st1, sel1, ip1, cap⟩ :=
    ctx_of_pred inv0 src0 sel0 ip0 path_401219 (by decide +kernel) (by decide)
  have m1 := inv1.endpoint.refined.machine
  have capE := cap (sel_401212 m1 sel1 ip1 st1)
  have hfl : e0.before.RFLAGS = e1.after.RFLAGS := congrArg ThreadContext.RFLAGS capE
  have hreg : e0.before.regValue .r15 = e1.after.regValue .r15 := congrArg (fun c => c.get .r15) capE
  obtain ⟨keepC, cfC⟩ := cmp_401212 m1 sel1 ip1 st1
  rw [hfl, cfC, cmp64_cf, decide_eq_true_eq, ← keepC, ← hreg] at c0
  rw [hv, keep .r15]
  exact c0

theorem reached_405725 : ReleasePC.reached 0x405725 = true := by decide +kernel

theorem off_rcx_401398_405725 : (rcx_401398.live ++ rcx_401398.anchors).all
    (fun p => !(decide (p.lo ≤ 0x405725) && decide (0x405725 ≤ p.hi))) = true := by decide +kernel

/-- The `jae` row: the fall-through of `cmp rcx, 0x100011; jae` bounds `rcx`. -/
theorem v_rcx_401398 {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ rcx_401398.live, onSpan h (ThreadContext.capture s) p) :
    (s.regValue .rcx).toNat < 0x100011 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, stay⟩ :=
    since_anchor rcx_401398 0x401341 .rcx rcx_401398_closed rfl rfl rfl rfl rfl (by simp [rcx_401398]) inv src sel on
  have ip0 : e0.before.RIP = 0x401341 := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  obtain ⟨selU, keep, dir, cf⟩ := jae_401341 m0 sel0 ip0 st
  have fall : e0.after.RIP = 0x401347 := by
    rcases dir with d | d
    · exfalso
      obtain ⟨g, onU⟩ := after_anchor_on inv (here_capture sel) on hEq stay selU
        (by rw [d]; exact reached_405725)
      exact not_on_of_all off_rcx_401398_405725 (by show e0.after.RIP.toNat = _; rw [d]; rfl) onU
    · exact d
  have c0 := cf fall
  obtain ⟨h1, e1, mid, c1, i1, hEq1, inv1, src1, dec1, st1, sel1, ip1, cap⟩ :=
    ctx_of_pred inv0 src0 sel0 ip0 path_401341 (by decide +kernel) (by decide)
  have m1 := inv1.endpoint.refined.machine
  have capE := cap (sel_40133a m1 sel1 ip1 st1)
  have hfl : e0.before.RFLAGS = e1.after.RFLAGS := congrArg ThreadContext.RFLAGS capE
  have hreg : e0.before.regValue .rcx = e1.after.regValue .rcx := congrArg (fun c => c.get .rcx) capE
  obtain ⟨keepC, cfC⟩ := cmp_40133a m1 sel1 ip1 st1
  rw [hfl, cfC, cmp64_cf, decide_eq_true_eq, ← keepC, ← hreg] at c0
  rw [hv, keep .rcx]
  exact c0

/-! ### Anchor rows -/

theorem v_r14_401256 (rbx : RbxAnchorsFor F) {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r14_401256.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r14 = 0x4510c8 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r14_401256 0x40122f .r14 r14_401256_closed rfl rfl rfl rfl rfl (by simp [r14_401256]) inv src sel on
  have ip0 : e0.before.RIP = 0x40122f := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_40122f m0 sel0 ip0 st, rbx inv0 src0 sel0 (Or.inl ip0)]
  decide

theorem v_r8_401256 (rbx : RbxAnchorsFor F) {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r8_401256.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r8 = 0x4510c8 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r8_401256 0x401250 .r8 r8_401256_closed rfl rfl rfl rfl rfl (by simp [r8_401256]) inv src sel on
  have ip0 : e0.before.RIP = 0x401250 := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_401250 m0 sel0 ip0 st]
  exact v_r14_401256 rbx inv0 src0 sel0 (on_of_ip (lo := 0x401236) (hi := 0x401250) (by simp [r14_401256]) ip0 (by decide) (by decide))

theorem v_r14_401398 (rbx : RbxAnchorsFor F) {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r14_401398.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r14 = 0x4510c0 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r14_401398 0x40136d .r14 r14_401398_closed rfl rfl rfl rfl rfl (by simp [r14_401398]) inv src sel on
  have ip0 : e0.before.RIP = 0x40136d := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_40136d m0 sel0 ip0 st, rbx inv0 src0 sel0 (Or.inr (Or.inl ip0))]
  decide

theorem v_r8_401398 (rbx : RbxAnchorsFor F) {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r8_401398.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r8 = 0x4510c0 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r8_401398 0x401392 .r8 r8_401398_closed rfl rfl rfl rfl rfl (by simp [r8_401398]) inv src sel on
  have ip0 : e0.before.RIP = 0x401392 := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_401392 m0 sel0 ip0 st]
  exact v_r14_401398 rbx inv0 src0 sel0 (on_of_ip (lo := 0x401374) (hi := 0x401392) (by simp [r14_401398]) ip0 (by decide) (by decide))

theorem v_r9_401398 {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r9_401398.live, onSpan h (ThreadContext.capture s) p) :
    (s.regValue .r9).toNat < 0x100011 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r9_401398 0x401383 .r9 r9_401398_closed rfl rfl rfl rfl rfl (by simp [r9_401398]) inv src sel on
  have ip0 : e0.before.RIP = 0x401383 := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_401383 m0 sel0 ip0 st]
  exact v_rcx_401398 inv0 src0 sel0 (on_of_ip (lo := 0x401347) (hi := 0x401383) (by simp [rcx_401398]) ip0 (by decide) (by decide))

theorem v_r8_401319 (rbx : RbxAnchorsFor F) {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r8_401319.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r8 = 0x5510e9 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r8_401319 0x4012e0 .r8 r8_401319_closed rfl rfl rfl rfl rfl (by simp [r8_401319]) inv src sel on
  have ip0 : e0.before.RIP = 0x4012e0 := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_4012e0 m0 sel0 ip0 st, rbx inv0 src0 sel0 (Or.inr (Or.inr ip0))]
  decide

theorem v_r8_404d4c {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r8_404d4c.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r8 = 0x447b30 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r8_404d4c 0x404d37 .r8 r8_404d4c_closed rfl rfl rfl rfl rfl (by simp [r8_404d4c]) inv src sel on
  have ip0 : e0.before.RIP = 0x404d37 := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_404d37 m0 sel0 ip0 st,
    rsp_phase m0 sel0 (by rw [ip0]; decide) (by rw [ip0]; decide)]
  decide

theorem v_r9_404d4c {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r9_404d4c.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r9 = 0x20 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r9_404d4c 0x404d44 .r9 r9_404d4c_closed rfl rfl rfl rfl rfl (by simp [r9_404d4c]) inv src sel on
  have ip0 : e0.before.RIP = 0x404d44 := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_404d44 m0 sel0 ip0 st]

theorem v_rcx_40191a {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ rcx_40191a.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .rcx = 0x447bb0 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor rcx_40191a 0x40190b .rcx rcx_40191a_closed rfl rfl rfl rfl rfl (by simp [rcx_40191a]) inv src sel on
  have ip0 : e0.before.RIP = 0x40190b := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_40190b m0 sel0 ip0 st,
    rsp_phase m0 sel0 (by rw [ip0]; decide) (by rw [ip0]; decide)]
  decide

theorem v_r8_40191a {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r8_40191a.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r8 = 0x49 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r8_40191a 0x4018f5 .r8 r8_40191a_closed rfl rfl rfl rfl rfl (by simp [r8_40191a]) inv src sel on
  have ip0 : e0.before.RIP = 0x4018f5 := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_4018f5 m0 sel0 ip0 st]

theorem v_rcx_401efb {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ rcx_401efb.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .rcx = 0x447bb0 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor rcx_401efb 0x401ee1 .rcx rcx_401efb_closed rfl rfl rfl rfl rfl (by simp [rcx_401efb]) inv src sel on
  have ip0 : e0.before.RIP = 0x401ee1 := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_401ee1 m0 sel0 ip0 st,
    rsp_phase m0 sel0 (by rw [ip0]; decide) (by rw [ip0]; decide)]
  decide

theorem v_r8_401efb {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r8_401efb.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r8 = 0x49 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r8_401efb 0x401eee .r8 r8_401efb_closed rfl rfl rfl rfl rfl (by simp [r8_401efb]) inv src sel on
  have ip0 : e0.before.RIP = 0x401eee := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_401eee m0 sel0 ip0 st]

theorem v_rcx_402288 {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ rcx_402288.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .rcx = 0x447bb0 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor rcx_402288 0x40226e .rcx rcx_402288_closed rfl rfl rfl rfl rfl (by simp [rcx_402288]) inv src sel on
  have ip0 : e0.before.RIP = 0x40226e := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_40226e m0 sel0 ip0 st,
    rsp_phase m0 sel0 (by rw [ip0]; decide) (by rw [ip0]; decide)]
  decide

theorem v_r8_402288 {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r8_402288.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r8 = 0x49 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r8_402288 0x40227b .r8 r8_402288_closed rfl rfl rfl rfl rfl (by simp [r8_402288]) inv src sel on
  have ip0 : e0.before.RIP = 0x40227b := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_40227b m0 sel0 ip0 st]

theorem v_r15_402647 {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r15_402647.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r15 = 0x447bb0 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r15_402647 0x40262a .r15 r15_402647_closed rfl rfl rfl rfl rfl (by simp [r15_402647]) inv src sel on
  have ip0 : e0.before.RIP = 0x40262a := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_40262a m0 sel0 ip0 st,
    rsp_phase m0 sel0 (by rw [ip0]; decide) (by rw [ip0]; decide)]
  decide

theorem v_rcx_402647 {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ rcx_402647.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .rcx = 0x447bb0 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor rcx_402647 0x40263d .rcx rcx_402647_closed rfl rfl rfl rfl rfl (by simp [rcx_402647]) inv src sel on
  have ip0 : e0.before.RIP = 0x40263d := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_40263d m0 sel0 ip0 st]
  exact v_r15_402647 inv0 src0 sel0 (on_of_ip (lo := 0x402632) (hi := 0x40263d) (by simp [r15_402647]) ip0 (by decide) (by decide))

theorem v_r8_402647 {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r8_402647.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r8 = 0x49 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r8_402647 0x402637 .r8 r8_402647_closed rfl rfl rfl rfl rfl (by simp [r8_402647]) inv src sel on
  have ip0 : e0.before.RIP = 0x402637 := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_402637 m0 sel0 ip0 st]

theorem v_r14_4034ee {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r14_4034ee.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r14 = 0x447b10 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r14_4034ee 0x4034d9 .r14 r14_4034ee_closed rfl rfl rfl rfl rfl (by simp [r14_4034ee]) inv src sel on
  have ip0 : e0.before.RIP = 0x4034d9 := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_4034d9 m0 sel0 ip0 st,
    rsp_phase m0 sel0 (by rw [ip0]; decide) (by rw [ip0]; decide)]
  decide

theorem v_r9_403fac {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r9_403fac.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r9 = 0x447b10 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r9_403fac 0x403f9a .r9 r9_403fac_closed rfl rfl rfl rfl rfl (by simp [r9_403fac]) inv src sel on
  have ip0 : e0.before.RIP = 0x403f9a := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_403f9a m0 sel0 ip0 st,
    rsp_phase m0 sel0 (by rw [ip0]; decide) (by rw [ip0]; decide)]
  decide

theorem v_r9_40413d {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r9_40413d.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r9 = 0x447b10 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r9_40413d 0x40412b .r9 r9_40413d_closed rfl rfl rfl rfl rfl (by simp [r9_40413d]) inv src sel on
  have ip0 : e0.before.RIP = 0x40412b := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_40412b m0 sel0 ip0 st,
    rsp_phase m0 sel0 (by rw [ip0]; decide) (by rw [ip0]; decide)]
  decide

theorem v_r14_4042d7 {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r14_4042d7.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r14 = 0x447b10 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r14_4042d7 0x4042c1 .r14 r14_4042d7_closed rfl rfl rfl rfl rfl (by simp [r14_4042d7]) inv src sel on
  have ip0 : e0.before.RIP = 0x4042c1 := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_4042c1 m0 sel0 ip0 st,
    rsp_phase m0 sel0 (by rw [ip0]; decide) (by rw [ip0]; decide)]
  decide

theorem v_r8_4035f6 {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r8_4035f6.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r8 = 0x4479f0 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r8_4035f6 0x4035e1 .r8 r8_4035f6_closed rfl rfl rfl rfl rfl (by simp [r8_4035f6]) inv src sel on
  have ip0 : e0.before.RIP = 0x4035e1 := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_4035e1 m0 sel0 ip0 st,
    rsp_phase m0 sel0 (by rw [ip0]; decide) (by rw [ip0]; decide)]
  decide

theorem v_r8_40484b {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r8_40484b.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r8 = 0x4479f0 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r8_40484b 0x404836 .r8 r8_40484b_closed rfl rfl rfl rfl rfl (by simp [r8_40484b]) inv src sel on
  have ip0 : e0.before.RIP = 0x404836 := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_404836 m0 sel0 ip0 st,
    rsp_phase m0 sel0 (by rw [ip0]; decide) (by rw [ip0]; decide)]
  decide

theorem v_r8_404a15 {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r8_404a15.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r8 = 0x4479f0 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r8_404a15 0x404a00 .r8 r8_404a15_closed rfl rfl rfl rfl rfl (by simp [r8_404a15]) inv src sel on
  have ip0 : e0.before.RIP = 0x404a00 := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_404a00 m0 sel0 ip0 st,
    rsp_phase m0 sel0 (by rw [ip0]; decide) (by rw [ip0]; decide)]
  decide

theorem v_r14_4043d8 {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r14_4043d8.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r14 = 0x4479f0 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r14_4043d8 0x4043c0 .r14 r14_4043d8_closed rfl rfl rfl rfl rfl (by simp [r14_4043d8]) inv src sel on
  have ip0 : e0.before.RIP = 0x4043c0 := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_4043c0 m0 sel0 ip0 st,
    rsp_phase m0 sel0 (by rw [ip0]; decide) (by rw [ip0]; decide)]
  decide

theorem v_r9_4043d8 {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r9_4043d8.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r9 = 0x10 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r9_4043d8 0x4043cf .r9 r9_4043d8_closed rfl rfl rfl rfl rfl (by simp [r9_4043d8]) inv src sel on
  have ip0 : e0.before.RIP = 0x4043cf := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_4043cf m0 sel0 ip0 st]

theorem v_r8_404f19 {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r8_404f19.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r8 = 0x447ac8 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r8_404f19 0x404f01 .r8 r8_404f19_closed rfl rfl rfl rfl rfl (by simp [r8_404f19]) inv src sel on
  have ip0 : e0.before.RIP = 0x404f01 := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_404f01 m0 sel0 ip0 st,
    rsp_phase m0 sel0 (by rw [ip0]; decide) (by rw [ip0]; decide)]
  decide

theorem v_r8_4051b9 {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (on : ∃ p ∈ r8_4051b9.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r8 = 0x447ac8 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r8_4051b9 0x4051a1 .r8 r8_4051b9_closed rfl rfl rfl rfl rfl (by simp [r8_4051b9]) inv src sel on
  have ip0 : e0.before.RIP = 0x4051a1 := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_4051a1 m0 sel0 ip0 st,
    rsp_phase m0 sel0 (by rw [ip0]; decide) (by rw [ip0]; decide)]
  decide

/-! ## The registers at each crypto CALL -/

theorem regs_401256 (rbx : RbxAnchorsFor F) {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (ip : s.RIP = 0x401256) :
    (s.regValue .r8).toNat = 0x4510c8 ∧ (s.regValue .r9).toNat ≤ 0x100008 := by
  obtain ⟨h1, e1, mid, c1, i1, hEq1, inv1, src1, dec1, st1, sel1, ip1, cap⟩ :=
    ctx_of_pred inv src sel ip path_401256 (by decide +kernel) (by decide)
  have m1 := inv1.endpoint.refined.machine
  have capE := cap (sel_401253 m1 sel1 ip1 st1)
  have e_r8 : s.regValue .r8 = e1.after.regValue .r8 := congrArg (fun c => c.get .r8) capE
  rw [keep_401253_r8 m1 sel1 ip1 st1] at e_r8
  have f_r8 := v_r8_401256 rbx inv1 src1 sel1 (on_of_ip (lo := 0x401253) (hi := 0x401253) (by simp [r8_401256]) ip1 (by decide) (by decide))
  have e_r9 : s.regValue .r9 = e1.after.regValue .r9 := congrArg (fun c => c.get .r9) capE
  rw [val_401253 m1 sel1 ip1 st1] at e_r9
  have f_r9 := v_r15_401256 inv1 src1 sel1 (on_of_ip (lo := 0x40121f) (hi := 0x401253) (by simp [r15_401256]) ip1 (by decide) (by decide))
  exact ⟨(by rw [e_r8, f_r8]; rfl), (by rw [e_r9]; omega)⟩

theorem regs_401398 (rbx : RbxAnchorsFor F) {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (ip : s.RIP = 0x401398) :
    (s.regValue .r8).toNat = 0x4510c0 ∧ (s.regValue .r9).toNat ≤ 0x100010 := by
  obtain ⟨h1, e1, mid, c1, i1, hEq1, inv1, src1, dec1, st1, sel1, ip1, cap⟩ :=
    ctx_of_pred inv src sel ip path_401398 (by decide +kernel) (by decide)
  have m1 := inv1.endpoint.refined.machine
  have capE := cap (sel_401395 m1 sel1 ip1 st1)
  have e_r8 : s.regValue .r8 = e1.after.regValue .r8 := congrArg (fun c => c.get .r8) capE
  rw [keep_401395_r8 m1 sel1 ip1 st1] at e_r8
  have f_r8 := v_r8_401398 rbx inv1 src1 sel1 (on_of_ip (lo := 0x401395) (hi := 0x401395) (by simp [r8_401398]) ip1 (by decide) (by decide))
  have e_r9 : s.regValue .r9 = e1.after.regValue .r9 := congrArg (fun c => c.get .r9) capE
  rw [keep_401395_r9 m1 sel1 ip1 st1] at e_r9
  have f_r9 := v_r9_401398 inv1 src1 sel1 (on_of_ip (lo := 0x401386) (hi := 0x401395) (by simp [r9_401398]) ip1 (by decide) (by decide))
  exact ⟨(by rw [e_r8, f_r8]; rfl), (by rw [e_r9]; omega)⟩

theorem regs_404d4c {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (ip : s.RIP = 0x404d4c) :
    (s.regValue .r8).toNat = 0x447b30 ∧ (s.regValue .r9).toNat ≤ 32 := by
  obtain ⟨h1, e1, mid, c1, i1, hEq1, inv1, src1, dec1, st1, sel1, ip1, cap⟩ :=
    ctx_of_pred inv src sel ip path_404d4c (by decide +kernel) (by decide)
  have m1 := inv1.endpoint.refined.machine
  have capE := cap (sel_404d4a m1 sel1 ip1 st1)
  have e_r8 : s.regValue .r8 = e1.after.regValue .r8 := congrArg (fun c => c.get .r8) capE
  rw [keep_404d4a_r8 m1 sel1 ip1 st1] at e_r8
  have f_r8 := v_r8_404d4c inv1 src1 sel1 (on_of_ip (lo := 0x404d3f) (hi := 0x404d4a) (by simp [r8_404d4c]) ip1 (by decide) (by decide))
  have e_r9 : s.regValue .r9 = e1.after.regValue .r9 := congrArg (fun c => c.get .r9) capE
  rw [keep_404d4a_r9 m1 sel1 ip1 st1] at e_r9
  have f_r9 := v_r9_404d4c inv1 src1 sel1 (on_of_ip (lo := 0x404d4a) (hi := 0x404d4a) (by simp [r9_404d4c]) ip1 (by decide) (by decide))
  exact ⟨(by rw [e_r8, f_r8]; rfl), (by rw [e_r9, f_r9]; decide)⟩

theorem regs_40191a {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (ip : s.RIP = 0x40191a) :
    (s.regValue .rcx).toNat = 0x447bb0 ∧ (s.regValue .r8).toNat ≤ 73 := by
  obtain ⟨h1, e1, mid, c1, i1, hEq1, inv1, src1, dec1, st1, sel1, ip1, cap⟩ :=
    ctx_of_pred inv src sel ip path_40191a (by decide +kernel) (by decide)
  have m1 := inv1.endpoint.refined.machine
  have capE := cap (sel_401913 m1 sel1 ip1 st1)
  have e_rcx : s.regValue .rcx = e1.after.regValue .rcx := congrArg (fun c => c.get .rcx) capE
  rw [keep_401913_rcx m1 sel1 ip1 st1] at e_rcx
  have f_rcx := v_rcx_40191a inv1 src1 sel1 (on_of_ip (lo := 0x401913) (hi := 0x401913) (by simp [rcx_40191a]) ip1 (by decide) (by decide))
  have e_r8 : s.regValue .r8 = e1.after.regValue .r8 := congrArg (fun c => c.get .r8) capE
  rw [keep_401913_r8 m1 sel1 ip1 st1] at e_r8
  have f_r8 := v_r8_40191a inv1 src1 sel1 (on_of_ip (lo := 0x4018fb) (hi := 0x401913) (by simp [r8_40191a]) ip1 (by decide) (by decide))
  exact ⟨(by rw [e_rcx, f_rcx]; rfl), (by rw [e_r8, f_r8]; decide)⟩

theorem regs_401efb {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (ip : s.RIP = 0x401efb) :
    (s.regValue .rcx).toNat = 0x447bb0 ∧ (s.regValue .r8).toNat ≤ 73 := by
  obtain ⟨h1, e1, mid, c1, i1, hEq1, inv1, src1, dec1, st1, sel1, ip1, cap⟩ :=
    ctx_of_pred inv src sel ip path_401efb (by decide +kernel) (by decide)
  have m1 := inv1.endpoint.refined.machine
  have capE := cap (sel_401ef4 m1 sel1 ip1 st1)
  have e_rcx : s.regValue .rcx = e1.after.regValue .rcx := congrArg (fun c => c.get .rcx) capE
  rw [keep_401ef4_rcx m1 sel1 ip1 st1] at e_rcx
  have f_rcx := v_rcx_401efb inv1 src1 sel1 (on_of_ip (lo := 0x401ee9) (hi := 0x401ef4) (by simp [rcx_401efb]) ip1 (by decide) (by decide))
  have e_r8 : s.regValue .r8 = e1.after.regValue .r8 := congrArg (fun c => c.get .r8) capE
  rw [keep_401ef4_r8 m1 sel1 ip1 st1] at e_r8
  have f_r8 := v_r8_401efb inv1 src1 sel1 (on_of_ip (lo := 0x401ef4) (hi := 0x401ef4) (by simp [r8_401efb]) ip1 (by decide) (by decide))
  exact ⟨(by rw [e_rcx, f_rcx]; rfl), (by rw [e_r8, f_r8]; decide)⟩

theorem regs_402288 {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (ip : s.RIP = 0x402288) :
    (s.regValue .rcx).toNat = 0x447bb0 ∧ (s.regValue .r8).toNat ≤ 73 := by
  obtain ⟨h1, e1, mid, c1, i1, hEq1, inv1, src1, dec1, st1, sel1, ip1, cap⟩ :=
    ctx_of_pred inv src sel ip path_402288 (by decide +kernel) (by decide)
  have m1 := inv1.endpoint.refined.machine
  have capE := cap (sel_402281 m1 sel1 ip1 st1)
  have e_rcx : s.regValue .rcx = e1.after.regValue .rcx := congrArg (fun c => c.get .rcx) capE
  rw [keep_402281_rcx m1 sel1 ip1 st1] at e_rcx
  have f_rcx := v_rcx_402288 inv1 src1 sel1 (on_of_ip (lo := 0x402276) (hi := 0x402281) (by simp [rcx_402288]) ip1 (by decide) (by decide))
  have e_r8 : s.regValue .r8 = e1.after.regValue .r8 := congrArg (fun c => c.get .r8) capE
  rw [keep_402281_r8 m1 sel1 ip1 st1] at e_r8
  have f_r8 := v_r8_402288 inv1 src1 sel1 (on_of_ip (lo := 0x402281) (hi := 0x402281) (by simp [r8_402288]) ip1 (by decide) (by decide))
  exact ⟨(by rw [e_rcx, f_rcx]; rfl), (by rw [e_r8, f_r8]; decide)⟩

theorem regs_402647 {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (ip : s.RIP = 0x402647) :
    (s.regValue .rcx).toNat = 0x447bb0 ∧ (s.regValue .r8).toNat ≤ 73 := by
  obtain ⟨h1, e1, mid, c1, i1, hEq1, inv1, src1, dec1, st1, sel1, ip1, cap⟩ :=
    ctx_of_pred inv src sel ip path_402647 (by decide +kernel) (by decide)
  have m1 := inv1.endpoint.refined.machine
  have capE := cap (sel_402640 m1 sel1 ip1 st1)
  have e_rcx : s.regValue .rcx = e1.after.regValue .rcx := congrArg (fun c => c.get .rcx) capE
  rw [keep_402640_rcx m1 sel1 ip1 st1] at e_rcx
  have f_rcx := v_rcx_402647 inv1 src1 sel1 (on_of_ip (lo := 0x402640) (hi := 0x402640) (by simp [rcx_402647]) ip1 (by decide) (by decide))
  have e_r8 : s.regValue .r8 = e1.after.regValue .r8 := congrArg (fun c => c.get .r8) capE
  rw [keep_402640_r8 m1 sel1 ip1 st1] at e_r8
  have f_r8 := v_r8_402647 inv1 src1 sel1 (on_of_ip (lo := 0x40263d) (hi := 0x402640) (by simp [r8_402647]) ip1 (by decide) (by decide))
  exact ⟨(by rw [e_rcx, f_rcx]; rfl), (by rw [e_r8, f_r8]; decide)⟩

theorem regs_4034ee {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (ip : s.RIP = 0x4034ee) :
    (s.regValue .r9).toNat = 0x447b10 := by
  obtain ⟨h1, e1, mid, c1, i1, hEq1, inv1, src1, dec1, st1, sel1, ip1, cap⟩ :=
    ctx_of_pred inv src sel ip path_4034ee (by decide +kernel) (by decide)
  have m1 := inv1.endpoint.refined.machine
  have capE := cap (sel_4034eb m1 sel1 ip1 st1)
  have e_r9 : s.regValue .r9 = e1.after.regValue .r9 := congrArg (fun c => c.get .r9) capE
  rw [val_4034eb m1 sel1 ip1 st1] at e_r9
  have f_r9 := v_r14_4034ee inv1 src1 sel1 (on_of_ip (lo := 0x4034e1) (hi := 0x4034eb) (by simp [r14_4034ee]) ip1 (by decide) (by decide))
  exact (by rw [e_r9, f_r9]; rfl)

theorem regs_403fac {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (ip : s.RIP = 0x403fac) :
    (s.regValue .r9).toNat = 0x447b10 := by
  obtain ⟨h1, e1, mid, c1, i1, hEq1, inv1, src1, dec1, st1, sel1, ip1, cap⟩ :=
    ctx_of_pred inv src sel ip path_403fac (by decide +kernel) (by decide)
  have m1 := inv1.endpoint.refined.machine
  have capE := cap (sel_403fa9 m1 sel1 ip1 st1)
  have e_r9 : s.regValue .r9 = e1.after.regValue .r9 := congrArg (fun c => c.get .r9) capE
  rw [keep_403fa9_r9 m1 sel1 ip1 st1] at e_r9
  have f_r9 := v_r9_403fac inv1 src1 sel1 (on_of_ip (lo := 0x403fa2) (hi := 0x403fa9) (by simp [r9_403fac]) ip1 (by decide) (by decide))
  exact (by rw [e_r9, f_r9]; rfl)

theorem regs_40413d {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (ip : s.RIP = 0x40413d) :
    (s.regValue .r9).toNat = 0x447b10 := by
  obtain ⟨h1, e1, mid, c1, i1, hEq1, inv1, src1, dec1, st1, sel1, ip1, cap⟩ :=
    ctx_of_pred inv src sel ip path_40413d (by decide +kernel) (by decide)
  have m1 := inv1.endpoint.refined.machine
  have capE := cap (sel_40413a m1 sel1 ip1 st1)
  have e_r9 : s.regValue .r9 = e1.after.regValue .r9 := congrArg (fun c => c.get .r9) capE
  rw [keep_40413a_r9 m1 sel1 ip1 st1] at e_r9
  have f_r9 := v_r9_40413d inv1 src1 sel1 (on_of_ip (lo := 0x404133) (hi := 0x40413a) (by simp [r9_40413d]) ip1 (by decide) (by decide))
  exact (by rw [e_r9, f_r9]; rfl)

theorem regs_4042d7 {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (ip : s.RIP = 0x4042d7) :
    (s.regValue .r9).toNat = 0x447b10 := by
  obtain ⟨h1, e1, mid, c1, i1, hEq1, inv1, src1, dec1, st1, sel1, ip1, cap⟩ :=
    ctx_of_pred inv src sel ip path_4042d7 (by decide +kernel) (by decide)
  have m1 := inv1.endpoint.refined.machine
  have capE := cap (sel_4042d4 m1 sel1 ip1 st1)
  have e_r9 : s.regValue .r9 = e1.after.regValue .r9 := congrArg (fun c => c.get .r9) capE
  rw [val_4042d4 m1 sel1 ip1 st1] at e_r9
  have f_r9 := v_r14_4042d7 inv1 src1 sel1 (on_of_ip (lo := 0x4042c9) (hi := 0x4042d4) (by simp [r14_4042d7]) ip1 (by decide) (by decide))
  exact (by rw [e_r9, f_r9]; rfl)

theorem regs_4035f6 {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (ip : s.RIP = 0x4035f6) :
    (s.regValue .r8).toNat = 0x4479f0 ∧ (s.regValue .r9).toNat ≤ 32 := by
  obtain ⟨h1, e1, mid, c1, i1, hEq1, inv1, src1, dec1, st1, sel1, ip1, cap⟩ :=
    ctx_of_pred inv src sel ip path_4035f6 (by decide +kernel) (by decide)
  have m1 := inv1.endpoint.refined.machine
  have capE := cap (sel_4035f0 m1 sel1 ip1 st1)
  have e_r8 : s.regValue .r8 = e1.after.regValue .r8 := congrArg (fun c => c.get .r8) capE
  rw [keep_4035f0_r8 m1 sel1 ip1 st1] at e_r8
  have f_r8 := v_r8_4035f6 inv1 src1 sel1 (on_of_ip (lo := 0x4035e6) (hi := 0x4035f0) (by simp [r8_4035f6]) ip1 (by decide) (by decide))
  have e_r9 : s.regValue .r9 = e1.after.regValue .r9 := congrArg (fun c => c.get .r9) capE
  rw [val_4035f0 m1 sel1 ip1 st1] at e_r9
  exact ⟨(by rw [e_r8, f_r8]; rfl), (by rw [e_r9]; decide)⟩

theorem regs_40484b {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (ip : s.RIP = 0x40484b) :
    (s.regValue .r8).toNat = 0x4479f0 ∧ (s.regValue .r9).toNat ≤ 32 := by
  obtain ⟨h1, e1, mid, c1, i1, hEq1, inv1, src1, dec1, st1, sel1, ip1, cap⟩ :=
    ctx_of_pred inv src sel ip path_40484b (by decide +kernel) (by decide)
  have m1 := inv1.endpoint.refined.machine
  have capE := cap (sel_404845 m1 sel1 ip1 st1)
  have e_r8 : s.regValue .r8 = e1.after.regValue .r8 := congrArg (fun c => c.get .r8) capE
  rw [keep_404845_r8 m1 sel1 ip1 st1] at e_r8
  have f_r8 := v_r8_40484b inv1 src1 sel1 (on_of_ip (lo := 0x40483b) (hi := 0x404845) (by simp [r8_40484b]) ip1 (by decide) (by decide))
  have e_r9 : s.regValue .r9 = e1.after.regValue .r9 := congrArg (fun c => c.get .r9) capE
  rw [val_404845 m1 sel1 ip1 st1] at e_r9
  exact ⟨(by rw [e_r8, f_r8]; rfl), (by rw [e_r9]; decide)⟩

theorem regs_404a15 {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (ip : s.RIP = 0x404a15) :
    (s.regValue .r8).toNat = 0x4479f0 ∧ (s.regValue .r9).toNat ≤ 32 := by
  obtain ⟨h1, e1, mid, c1, i1, hEq1, inv1, src1, dec1, st1, sel1, ip1, cap⟩ :=
    ctx_of_pred inv src sel ip path_404a15 (by decide +kernel) (by decide)
  have m1 := inv1.endpoint.refined.machine
  have capE := cap (sel_404a0f m1 sel1 ip1 st1)
  have e_r8 : s.regValue .r8 = e1.after.regValue .r8 := congrArg (fun c => c.get .r8) capE
  rw [keep_404a0f_r8 m1 sel1 ip1 st1] at e_r8
  have f_r8 := v_r8_404a15 inv1 src1 sel1 (on_of_ip (lo := 0x404a05) (hi := 0x404a0f) (by simp [r8_404a15]) ip1 (by decide) (by decide))
  have e_r9 : s.regValue .r9 = e1.after.regValue .r9 := congrArg (fun c => c.get .r9) capE
  rw [val_404a0f m1 sel1 ip1 st1] at e_r9
  exact ⟨(by rw [e_r8, f_r8]; rfl), (by rw [e_r9]; decide)⟩

theorem regs_4043d8 {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (ip : s.RIP = 0x4043d8) :
    (s.regValue .r8).toNat = 0x4479f0 ∧ (s.regValue .r9).toNat ≤ 32 := by
  obtain ⟨h1, e1, mid, c1, i1, hEq1, inv1, src1, dec1, st1, sel1, ip1, cap⟩ :=
    ctx_of_pred inv src sel ip path_4043d8 (by decide +kernel) (by decide)
  have m1 := inv1.endpoint.refined.machine
  have capE := cap (sel_4043d5 m1 sel1 ip1 st1)
  have e_r8 : s.regValue .r8 = e1.after.regValue .r8 := congrArg (fun c => c.get .r8) capE
  rw [val_4043d5 m1 sel1 ip1 st1] at e_r8
  have f_r8 := v_r14_4043d8 inv1 src1 sel1 (on_of_ip (lo := 0x4043c5) (hi := 0x4043d5) (by simp [r14_4043d8]) ip1 (by decide) (by decide))
  have e_r9 : s.regValue .r9 = e1.after.regValue .r9 := congrArg (fun c => c.get .r9) capE
  rw [keep_4043d5_r9 m1 sel1 ip1 st1] at e_r9
  have f_r9 := v_r9_4043d8 inv1 src1 sel1 (on_of_ip (lo := 0x4043d5) (hi := 0x4043d5) (by simp [r9_4043d8]) ip1 (by decide) (by decide))
  exact ⟨(by rw [e_r8, f_r8]; rfl), (by rw [e_r9, f_r9]; decide)⟩

theorem regs_404f19 {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (ip : s.RIP = 0x404f19) :
    (s.regValue .r8).toNat = 0x447ac8 ∧ (s.regValue .r9).toNat ≤ 16 := by
  obtain ⟨h1, e1, mid, c1, i1, hEq1, inv1, src1, dec1, st1, sel1, ip1, cap⟩ :=
    ctx_of_pred inv src sel ip path_404f19 (by decide +kernel) (by decide)
  have m1 := inv1.endpoint.refined.machine
  have capE := cap (sel_404f13 m1 sel1 ip1 st1)
  have e_r8 : s.regValue .r8 = e1.after.regValue .r8 := congrArg (fun c => c.get .r8) capE
  rw [keep_404f13_r8 m1 sel1 ip1 st1] at e_r8
  have f_r8 := v_r8_404f19 inv1 src1 sel1 (on_of_ip (lo := 0x404f09) (hi := 0x404f13) (by simp [r8_404f19]) ip1 (by decide) (by decide))
  have e_r9 : s.regValue .r9 = e1.after.regValue .r9 := congrArg (fun c => c.get .r9) capE
  rw [val_404f13 m1 sel1 ip1 st1] at e_r9
  exact ⟨(by rw [e_r8, f_r8]; rfl), (by rw [e_r9]; decide)⟩

theorem regs_4051b9 {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (ip : s.RIP = 0x4051b9) :
    (s.regValue .r8).toNat = 0x447ac8 ∧ (s.regValue .r9).toNat ≤ 16 := by
  obtain ⟨h1, e1, mid, c1, i1, hEq1, inv1, src1, dec1, st1, sel1, ip1, cap⟩ :=
    ctx_of_pred inv src sel ip path_4051b9 (by decide +kernel) (by decide)
  have m1 := inv1.endpoint.refined.machine
  have capE := cap (sel_4051b3 m1 sel1 ip1 st1)
  have e_r8 : s.regValue .r8 = e1.after.regValue .r8 := congrArg (fun c => c.get .r8) capE
  rw [keep_4051b3_r8 m1 sel1 ip1 st1] at e_r8
  have f_r8 := v_r8_4051b9 inv1 src1 sel1 (on_of_ip (lo := 0x4051a9) (hi := 0x4051b3) (by simp [r8_4051b9]) ip1 (by decide) (by decide))
  have e_r9 : s.regValue .r9 = e1.after.regValue .r9 := congrArg (fun c => c.get .r9) capE
  rw [val_4051b3 m1 sel1 ip1 st1] at e_r9
  exact ⟨(by rw [e_r8, f_r8]; rfl), (by rw [e_r9]; decide)⟩

theorem regs_401319 (rbx : RbxAnchorsFor F) {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (ip : s.RIP = 0x401319) :
    (s.regValue .r8).toNat = 0x5510e9 ∧ (s.regValue .r9).toNat ≤ 5 := by
  obtain ⟨h1, e1, mid, c1, i1, hEq1, inv1, src1, dec1, st1, sel1, ip1, cap⟩ :=
    ctx_of_pred inv src sel ip path_401319 (by decide +kernel) (by decide)
  have m1 := inv1.endpoint.refined.machine
  have capE := cap (sel_401312 m1 sel1 ip1 st1)
  have e_r8 : s.regValue .r8 = e1.after.regValue .r8 := congrArg (fun c => c.get .r8) capE
  rw [keep_401312_r8 m1 sel1 ip1 st1] at e_r8
  have f_r8 := v_r8_401319 rbx inv1 src1 sel1 (on_of_ip (lo := 0x4012e7) (hi := 0x401312) (by simp [r8_401319]) ip1 (by decide) (by decide))
  have r9 := ((inv.endpoint.refined.machine).dispatcher.readySeal _
    (Control.activeContext sel.1 sel.2) ip).2
  change s.regValue .r9 = 5 at r9
  exact ⟨(by rw [e_r8, f_r8]; rfl), (by rw [r9]; decide)⟩

omit [CryptoHistory F] in
/-- `gcm_seal`'s CALL: `r9` from `DispatcherFrame.replySeal`, `r8` from `SealR8For`. -/
theorem regs_40659f (sealR8 : SealR8For F) {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (ip : s.RIP = 0x40659f) :
    (s.regValue .r8).toNat = 0x5510f1 ∧ (s.regValue .r9).toNat ≤ 13857 := by
  have r9 := ((inv.endpoint.refined.machine).dispatcher.replySeal _
    (Control.activeContext sel.1 sel.2) ip).2.2.2.1
  change s.regValue .r9 = 13857 at r9
  exact ⟨sealR8 inv src sel ip, by rw [r9]; decide⟩

end ProvableZdr.Gate.Proof.KfSigkill.CryptoRegs
