import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubSrc
import ProvableZdr.Gate.Proof.Machine.ForkHistoryDefs

/-! # The four request-body scrubs preserve the descriptor bytes

The upper bound on the end pointer follows the source history back to the loop entry.
Together with the byte- and word-loop bounds it separates every store from the descriptor bytes. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup
open X86.Syntax (Reg)

/-- `keep_of_regDisp` for the BSS descriptor bytes. -/
theorem keepFd_of_regDisp {pc : BitVec 64} {reg : Fin 16} {disp : BitVec 64} {wd : Nat}
    (spec : WriteCensus.WriteSpec pc (.regDisp reg disp wd))
    {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = pc)
    (step : Engine.step P s (.run i) = .next u es)
    (nowrap : (WriteCensus.gpr64 s reg).toNat + disp.toNat + wd < 2 ^ 64)
    (miss : ∀ j < wd, ¬ BssFdAddress ((WriteCensus.gpr64 s reg).toNat + disp.toNat + j)) :
    ∀ a, BssFdAddress a → Control.gateByte u a = Control.gateByte s a := by
  intro a addr
  apply (spec inv sel ip step).1 a
  rintro ⟨j, hj, rfl⟩
  have one : (WriteCensus.gpr64 s reg + disp).toNat =
      (WriteCensus.gpr64 s reg).toNat + disp.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [add_toNat_of_lt (by rw [one]; omega), one] at addr
  exact miss j hj addr

/-! ## The scrubs -/

variable {b : Nat} {rP rC : Reg}

theorem lea_le {r : BitVec 64} (bnd : r.toNat ≤ 0x100010) : (r + 0x4510c0).toNat ≤ 0x5510d0 := by
  bv_omega

/-- The end pointer of the unrolled loop: at most `0x4510c0 + 0x100010`. -/
theorem cb_indS (F : ScrubS b rP rC) : ∀ n {h s w}, h.length ≤ n → Invariant installed h s w → SourceFacts h s →
    Control.selected s → b + 40 ≤ s.RIP.toNat → s.RIP.toNat ≤ b + 67 →
    (s.regValue rC).toNat ≤ 0x5510d0 := by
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
    have eC : s.regValue rC = e0.after.regValue rC := regs rC (by simp [rowC])
    rw [eC]
    rcases anch with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · simp only [rowC, List.mem_cons, List.mem_nil_iff, or_false] at pm
      rcases pm with rfl | rfl
      · -- `lea 0x4510c0(%r14),rC` at `b+33`
        obtain ⟨ipN, _⟩ := rip_of_on pon
        obtain ⟨_, cL, _⟩ := F.s33.step inv0 sel0 ipN st
        obtain ⟨_, e1, _, _, _, sel1, ip1, inv1, sf1, ⟨k1, _⟩, cap1⟩ :=
          prev_step_with_src inv0 (src_prefix sf hEq) sel0 ipN F.p33 F.j31
        have ib := b_atS F inv1 sf1 sel1 (by omega) (by omega)
        have r0 : e0.before.regValue .r14 = e1.before.regValue .r14 := by
          rw [reg_of_cap cap1 .r14, k1 .r14]
        rw [cL, r0]
        exact lea_le ib.1
      · -- `jne` at `b+78`: `rC` is the one at the last store
        obtain ⟨ipN, _⟩ := rip_of_on pon
        obtain ⟨_, keep, _⟩ := F.j78.step inv0 sel0 ipN st
        obtain ⟨pre, x, w3, lt, inv3, sf3, sel3, ip3, _, tC, _⟩ := loopS F inv0 (src_prefix sf hEq) sel0 ipN
        rw [keep rC, tC]
        exact ih (h := pre) (by omega) inv3 sf3 sel3 (by omega) (by omega)
    · simp [rowC] at pm

theorem cb_atS (F : ScrubS b rP rC) {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (sel : Control.selected s) (lo : b + 40 ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ b + 67) :
    (s.regValue rC).toNat ≤ 0x5510d0 :=
  cb_indS F _ (Nat.le_refl _) inv sf sel lo hi

theorem storeCFdS (F : ScrubS b rP rC) {pc k : Nat} (hk : k < 8) (lo : b + 40 ≤ pc)
    (hi : pc ≤ b + 67)
    (spec : WriteCensus.WriteSpec (BitVec.ofNat 64 pc) (.regDisp rP.fin (BitVec.ofNat 64 k) 1))
    {h s w i u es} (inv : Invariant installed h s w) (sf : SourceFacts h s) (sel : Control.selected s)
    (ip : s.RIP.toNat = pc) (step : Engine.step P s (.run i) = .next u es) :
    ∀ a, BssFdAddress a → Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨c1, c2, _⟩ := c_atS F inv sf sel (by omega) (by omega)
  have cb := cb_atS F inv sf sel (by omega) (by omega)
  have kk : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine keepFd_of_regDisp spec inv sel (ripOf ip (by have := F.small; omega)) step ?_ ?_
  · rw [gpr_eq, kk]; omega
  · intro j hj
    rw [gpr_eq, kk]
    unfold BssFdAddress
    omega

theorem scrubFd_keepS (F : ScrubS b rP rC) : ∀ pc ∈ scrubPCs b, ∀ {h s w i u es},
    Invariant installed h s w → SourceFacts h s → Control.selected s → s.RIP.toNat = pc →
    Engine.step P s (.run i) = .next u es →
    ∀ a, BssFdAddress a → Control.gateByte u a = Control.gateByte s a := by
  intro pc mem h s w i u es inv sf sel ip step
  simp only [scrubPCs, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨_, a2, a3, a4⟩ := a_atS F inv sf sel ip
    have kk : (BitVec.ofNat 64 0).toNat = 0 := rfl
    refine keepFd_of_regDisp F.w16 inv sel (ripOf ip (by have := F.small; omega)) step ?_ ?_
    · rw [gpr_eq, kk]; omega
    · intro j hj
      rw [gpr_eq, kk]
      unfold BssFdAddress
      omega
  · exact storeCFdS F (k := 0) (by omega) (by omega) (by omega) F.w40 inv sf sel ip step
  · exact storeCFdS F (k := 1) (by omega) (by omega) (by omega) F.w43 inv sf sel ip step
  · exact storeCFdS F (k := 2) (by omega) (by omega) (by omega) F.w47 inv sf sel ip step
  · exact storeCFdS F (k := 3) (by omega) (by omega) (by omega) F.w51 inv sf sel ip step
  · exact storeCFdS F (k := 4) (by omega) (by omega) (by omega) F.w55 inv sf sel ip step
  · exact storeCFdS F (k := 5) (by omega) (by omega) (by omega) F.w59 inv sf sel ip step
  · exact storeCFdS F (k := 6) (by omega) (by omega) (by omega) F.w63 inv sf sel ip step
  · exact storeCFdS F (k := 7) (by omega) (by omega) (by omega) F.w67 inv sf sel ip step

/-! ## The session wipe -/

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops
