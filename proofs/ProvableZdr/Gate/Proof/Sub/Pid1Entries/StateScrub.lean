import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateLoose

/-! # `gate_main`'s body scrubs keep the state byte

The scrub invariants (`Sub/Kept/SlotLoops/Scrub.lean`) bound the stores of the four
`%r14`-byte scrubs from below (`0x4510c0 ≤ rP`), which is what the child slot needs. The state
byte `0x5510e0` lies above the request body, so the unrolled loop also needs the end bound
`rC ≤ 0x5510d0`: `rC` is set once by `lea 0x4510c0(%r14),rC` with `r14 ≤ 0x100010` (`IB`) and
kept by the loop. `ct_ind` is `SlotLoops.c_ind` with that conjunct added (`ICT`); the byte loop's
store at `b+16` writes below `0x4510c8` (`IA`). With the session wipe and the pipe-array store
(`StateLoose.lean`), every store of `SlotLoops.mainLoopPCs` keeps the state byte
(`mainLoops_state`). -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.Pid1State
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup
open X86.Syntax (Reg)
open Pid1Entries.State (StateKeeps keep_regDisp)

variable {b : Nat} {rP rC : Reg}

/-- `IC` with the end bound of the unrolled loop. -/
def ICT (rP rC : Reg) (v : Reg → BitVec 64) : Prop := IC rP rC v ∧ (v rC).toNat ≤ 0x5510d0

theorem ict_lea {p r : BitVec 64} (bnd : r.toNat ≤ 0x100010)
    (p0 : p.toNat = 0x4510c0 + r.toNat % 8) (cf : decide ((r.setWidth 32).toNat < 8) = false) :
    (0x4510c0 ≤ p.toNat ∧ p.toNat + 8 ≤ (r + 0x4510c0).toNat ∧
      ((r + 0x4510c0).toNat - p.toNat) % 8 = 0) ∧ (r + 0x4510c0).toNat ≤ 0x5510d0 := by
  refine ⟨ic_lea bnd p0 cf, ?_⟩
  have e : (r + 0x4510c0).toNat = r.toNat + 0x4510c0 := by bv_omega
  rw [e]
  omega

theorem ict_loop {p c : BitVec 64}
    (ic : (0x4510c0 ≤ p.toNat ∧ p.toNat + 8 ≤ c.toNat ∧ (c.toNat - p.toNat) % 8 = 0) ∧
      c.toNat ≤ 0x5510d0)
    (z : (p + 8 - c == 0) = false) :
    (0x4510c0 ≤ (p + 8).toNat ∧ (p + 8).toNat + 8 ≤ c.toNat ∧ (c.toNat - (p + 8).toNat) % 8 = 0) ∧
      c.toNat ≤ 0x5510d0 :=
  ⟨ic_loop ic.1 z, ic.2⟩

/-- Copy of `SlotLoops.c_ind` with the end bound (`ICT`). -/
theorem ct_ind (F : Scrub b rP rC) : ∀ n {h s w}, h.length ≤ n → Invariant installed h s w →
    Control.selected s → b + 40 ≤ s.RIP.toNat → s.RIP.toNat ≤ b + 67 → ICT rP rC s.regValue := by
  intro n
  induction n with
  | zero =>
    intro h s w len inv sel lo hi
    obtain ⟨h0, e0, _, rest, _, hEq, _⟩ :=
      holds_of F.closedC rfl rfl inv _ (here_capture sel) (onC b rP rC lo hi)
    rw [hEq] at len
    simp at len
  | succ n ih =>
    intro h s w len inv sel lo hi
    have on := onC b rP rC (h := h) lo hi
    obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, regs, _, stay, _⟩ :=
      holds_of F.closedC rfl rfl inv _ (here_capture sel) on
    have st := (after_edge (hEq ▸ inv.reached)).1
    rw [dec] at st
    have len0 : h0.length + 1 ≤ n + 1 := by rw [hEq] at len; simp at len; omega
    have eP : s.regValue rP = e0.after.regValue rP := regs rP (by simp [rowC])
    have eC : s.regValue rC = e0.after.regValue rC := regs rC (by simp [rowC])
    show (0x4510c0 ≤ (s.regValue rP).toNat ∧ _) ∧ (s.regValue rC).toNat ≤ 0x5510d0
    rw [eP, eC]
    rcases anch with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · simp only [rowC, List.mem_cons, List.mem_nil_iff, or_false] at pm
      rcases pm with rfl | rfl
      · -- `lea` at `b+33`, after the `jb` fell through
        obtain ⟨ipN, _⟩ := rip_of_on pon
        obtain ⟨_, cL, kL⟩ := F.s33.step inv0 sel0 ipN st
        obtain ⟨_, e1, _, _, _, sel1, ip1, inv1, ⟨k1, _, _, fall1⟩, cap1⟩ :=
          prev_step inv0 sel0 ipN F.p33 F.j31
        have fz : e1.after.RIP.toNat = b + 33 := by rw [← rip_of_cap cap1]; exact ipN
        have cf := fall1 fz
        rw [condHolds_2] at cf
        have ib := b_at F inv1 sel1 (by omega) (by omega)
        obtain ⟨_, e2, _, _, _, _, _, _, ⟨c2, k2⟩, cap2⟩ := prev_step inv1 sel1 ip1 F.p31 F.s27
        rw [flags_of_cap cap2, c2] at cf
        have r1 : e1.before.regValue .r14 = e2.before.regValue .r14 := by
          rw [reg_of_cap cap2 .r14, k2 .r14 (by simp)]
        have r0 : e0.before.regValue .r14 = e1.before.regValue .r14 := by
          rw [reg_of_cap cap1 .r14, k1 .r14]
        have p0 : e0.before.regValue rP = e1.before.regValue rP := by
          rw [reg_of_cap cap1 rP, k1 rP]
        rw [kL rP (by simp), cL, p0, r0]
        rw [← r1] at cf
        exact ict_lea ib.1 ib.2 cf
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
        obtain ⟨pre, x, w3, lt, inv3, sel3, ip3, tP, tC, tZ⟩ := loop F inv0 sel0 ipN
        rw [condHolds_5, tZ, Bool.not_eq_true'] at z
        have ic := ih (h := pre) (by omega) inv3 sel3 (by omega) (by omega)
        rw [keep rP, keep rC, tP, tC]
        exact ict_loop ic z
    · simp [rowC] at pm

theorem ct_at (F : Scrub b rP rC) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (lo : b + 40 ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ b + 67) :
    ICT rP rC s.regValue :=
  ct_ind F _ (Nat.le_refl _) inv sel lo hi

/-! ## The stores -/

theorem storeCT (F : Scrub b rP rC) {pc k : Nat} (hk : k < 8) (lo : b + 40 ≤ pc) (hi : pc ≤ b + 67)
    (spec : WriteCensus.WriteSpec (BitVec.ofNat 64 pc) (.regDisp rP.fin (BitVec.ofNat 64 k) 1)) :
    StateKeeps pc := by
  intro h s w i u es inv _ _ sel ip step
  obtain ⟨⟨c1, c2, _⟩, c4⟩ := ct_at F inv sel (by omega) (by omega)
  have kk : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine keep_regDisp spec inv sel (ripOf ip (by have := F.small; omega)) step ?_ ?_
  · rw [gpr_eq, kk]; omega
  · rw [gpr_eq, kk]; omega

theorem storeA (F : Scrub b rP rC) : StateKeeps (b + 16) := by
  intro h s w i u es inv _ _ sel ip step
  obtain ⟨_, a2, a3, a4⟩ := a_at F inv sel ip
  have kk : (BitVec.ofNat 64 0).toNat = 0 := rfl
  have ml := Nat.mod_lt (s.regValue .r14).toNat (by decide : 8 > 0)
  refine keep_regDisp F.w16 inv sel (ripOf ip (by have := F.small; omega)) step ?_ ?_
  · rw [gpr_eq, kk]; omega
  · rw [gpr_eq, kk]; omega

/-- Every store of one scrub keeps the state byte. -/
theorem scrub_state (F : Scrub b rP rC) : ∀ pc ∈ scrubPCs b, StateKeeps pc := by
  intro pc mem
  simp only [scrubPCs, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact storeA F
  · exact @storeCT b rP rC F _ 0 (by omega) (by omega) (by omega) F.w40
  · exact @storeCT b rP rC F _ 1 (by omega) (by omega) (by omega) F.w43
  · exact @storeCT b rP rC F _ 2 (by omega) (by omega) (by omega) F.w47
  · exact @storeCT b rP rC F _ 3 (by omega) (by omega) (by omega) F.w51
  · exact @storeCT b rP rC F _ 4 (by omega) (by omega) (by omega) F.w55
  · exact @storeCT b rP rC F _ 5 (by omega) (by omega) (by omega) F.w59
  · exact @storeCT b rP rC F _ 6 (by omega) (by omega) (by omega) F.w63
  · exact @storeCT b rP rC F _ 7 (by omega) (by omega) (by omega) F.w67

/-- Every store of `gate_main`'s body scrubs, its session wipe and its pipe-array loop keeps the
state byte. -/
theorem mainLoops_state (apart : PhaseSaveApart) : ∀ pc ∈ mainLoopPCs, StateKeeps pc := by
  intro pc mem
  rcases mainLoopPCs_cases pc mem with m | m | m | m | m | rfl
  · exact scrub_state (scrub_400dca apart) pc m
  · exact scrub_state (scrub_400edf apart) pc m
  · exact scrub_state (scrub_40100c apart) pc m
  · exact scrub_state (scrub_4010ef apart) pc m
  · exact Pid1Entries.State.const_keep apart pc m
  · exact Pid1Entries.State.pipe_keep

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.Pid1State
