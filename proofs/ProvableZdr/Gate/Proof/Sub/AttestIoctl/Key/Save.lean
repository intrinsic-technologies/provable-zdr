import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.R12

/-! # The key slot at the intoRecord CALL comes from the save copy

At the intoRecord CALL `0x401bed` the 65 bytes at `0x447ac8` are the ones the save memcpy
(`0x40194a`) copied from `0x447bb8`:
* `passRow` (anchor: `je 0x401c0e` at `0x401b9b`) gives `r14b ≠ 0` on `[0x401b9d, 0x401bed]`: the
  jump fell through, so the `test r14b,r14b` at `0x401b98` saw a nonzero byte;
* `keyRow` keeps `[0x447ac8, 0x447b09)` and `%r14` from memcpy's RET into `0x401950`, across the wipe
  (`rsp+0x1e0..0x228`) and the seed copy, to the intoRecord CALL. The join `0x401950` has one more
  entry, `jne 0x401950` at `0x401938` when `r14b ≠ 1`. There `r14b ∈ {0, 1}` (`sete r14b`;
  `and r14b,al`; `cmp r14b,1` at `0x40192d..0x401934`), so `r14b = 0`, which contradicts `passRow`;
* `saveRdxRow`, `saveRdiRow`, `saveRsiRow` give the save CALL its arguments (`rdi = r12`);
* `memcpy_leg` turns the RET into the copy. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Sub.Kept
open Pid1Entries.Phase
open ProvableZdr.Gate.Contracts.Wire

/-! ### `r14b ∈ {0, 1}` at the save guard `0x401938` -/

/-- Low 8 bits after `mergeGPR 8 b old` (a copy of `Launch.mergeGPR8_extract`). -/
theorem merge8_extract (b : BitVec 8) (old : BitVec 64) :
    (mergeGPR 8 b old).extractLsb' 0 8 = b := by
  have h : mergeGPR 8 b old = X86.Runtime.setSlice old 0 8 b := by
    simp [mergeGPR]
  rw [h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, X86.Runtime.setSlice, show i < 64 by omega]
  rintro (h1 | h2)
  · simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat] at h1
    change (old.toNat >>> 8 <<< 8 % 2^64).testBit i = true at h1
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft] at h1
    simp [show ¬ 8 ≤ i by omega] at h1
  · simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat] at h2
    rw [Nat.mod_one, Nat.zero_mod, Nat.zero_testBit] at h2
    cases h2

/-- `sete r14b` at `0x40192d`: `r14b ∈ {0, 1}`. -/
theorem sete40192d : SlotLoops.OwnStep 0x40192d fun _ u => r14b u = 0 ∨ r14b u = 1 := by
  refine ⟨fun {g t w' i u es} inv sel ip st => ?_⟩
  have at_ : t.RIP = 0x40192d := BitVec.eq_of_toNat_eq (by rw [ip]; rfl)
  obtain ⟨effect, _, _⟩ := Census.F4011a0P01.row40192d.step inv.endpoint.refined.machine sel at_ st
  refine ⟨Receive.selected_of_tables sel (CryptoBridge.kernelTables_of_effect effect), ?_⟩
  have w := effect.writes
  simp only [Census.F4011a0P01.row40192d, Census.FastEffectSite.ofReg, Lift.atFlags, setccR8Effect,
    Write.AllHold] at w
  have low := congrArg (fun v : BitVec 64 => v.extractLsb' 0 8) w
  simp only [merge8_extract] at low
  change r14b u = _ at low
  rw [low]
  split
  · exact .inr rfl
  · exact .inl rfl

/-- `and r14b,al` at `0x401931`. -/
theorem and401931 : SlotLoops.OwnStep 0x401931 fun t u =>
    r14b u = r14b t &&& (t.regValue .rax).extractLsb' 0 8 := by
  refine ⟨fun {g t w' i u es} inv sel ip st => ?_⟩
  have at_ : t.RIP = 0x401931 := BitVec.eq_of_toNat_eq (by rw [ip]; rfl)
  obtain ⟨effect, _, _⟩ := Census.F4011a0P01.row401931.step inv.endpoint.refined.machine sel at_ st
  refine ⟨Receive.selected_of_tables sel (CryptoBridge.kernelTables_of_effect effect), ?_⟩
  have w := effect.writes
  change u.GPR[gprIndex 14] = mergeGPR 8
    ((Operand.reg 14 : Operand 8).read (attemptState t i.bits) &&&
      (Operand.reg 0 : Operand 8).read (attemptState t i.bits))
    ((Operand.reg 14 : Operand 64).read (attemptState t i.bits)) at w
  have low := congrArg (fun v : BitVec 64 => v.extractLsb' 0 8) w
  simp only [merge8_extract] at low
  exact low

/-- `cmp r14b,1` at `0x401934`: ZF is `r14b = 1`, `%r14` kept. -/
theorem cmp401934 : SlotLoops.OwnStep 0x401934 fun t u =>
    ((StatusFlags.ofRFLAGS u.RFLAGS).ZF = true ↔ r14b t = 1) ∧ u.regValue .r14 = t.regValue .r14 := by
  refine ⟨fun {g t w' i u es} inv sel ip st => ?_⟩
  have at_ : t.RIP = 0x401934 := BitVec.eq_of_toNat_eq (by rw [ip]; rfl)
  obtain ⟨effect, _, _⟩ := Census.F4011a0P01.row401934.step inv.endpoint.refined.machine sel at_ st
  refine ⟨Receive.selected_of_tables sel (CryptoBridge.kernelTables_of_effect effect), ?_,
    effect.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl⟩
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (r14b t - 1 == 0) := effect.flags.2.2.2.1
  have key : ∀ x : BitVec 8, (x - 1 == 0) = true ↔ x = 1 := by decide
  rw [zf]
  exact key _

/-- `r14b` at a selected `0x401938`: it is `0` or `1`, and ZF says which. -/
theorem guard_r14 {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x401938) :
    (r14b s = 0 ∨ r14b s = 1) ∧ ((StatusFlags.ofRFLAGS s.RFLAGS).ZF = true ↔ r14b s = 1) := by
  obtain ⟨_, e2, _, _, _, sel2, ip2, inv2, ⟨zf, keep⟩, cap⟩ :=
    SlotLoops.prev_step inv sel (by rw [pc]) (by decide +kernel) cmp401934
  obtain ⟨_, e3, _, _, _, sel3, ip3, inv3, anded, cap3⟩ :=
    SlotLoops.prev_step inv2 sel2 ip2 (by decide +kernel) and401931
  obtain ⟨_, e4, _, _, _, _, _, _, set, cap4⟩ :=
    SlotLoops.prev_step inv3 sel3 ip3 (by decide +kernel) sete40192d
  have r2 : r14b s = r14b e2.before := by
    unfold r14b; rw [SlotLoops.reg_of_cap cap, keep]
  have r3 : r14b e2.before = r14b e3.before &&& (e3.before.regValue .rax).extractLsb' 0 8 := by
    unfold r14b; rw [SlotLoops.reg_of_cap cap3]; exact anded
  have r4 : r14b e3.before = r14b e4.after := by
    unfold r14b; rw [SlotLoops.reg_of_cap cap4]
  have bit : ∀ a b : BitVec 8, (a = 0 ∨ a = 1) → (a &&& b = 0 ∨ a &&& b = 1) := by
    intro a b ha
    rcases ha with rfl | rfl
    · exact .inl (by simp)
    · revert b; decide
  refine ⟨?_, ?_⟩
  · rw [r2, r3]
    exact bit _ _ (r4 ▸ set)
  · rw [SlotLoops.flags_of_cap cap, r2]
    exact zf

/-! ### The seed copy's entry: `r14b ≠ 0` -/

def passRow : Row where
  anchors := [Span.at 0x401b9b]
  live := [⟨0x401b9d, 0x401bed, []⟩]
  regs := [.r14]

set_option maxRecDepth 65536

theorem pass_l0 : liveOK passRow ⟨0x401b9d, 0x401bed, []⟩ = true := by decide +kernel
theorem pass_a0 : anchorOK (Span.at 0x401b9b) = true := by decide +kernel
theorem pass_closed : passRow.closed = true := closed_one rfl rfl (by decide) pass_l0 pass_a0

theorem pass_holds {h s w} (inv : Invariant installed h s w) : passRow.Holds h s :=
  Row.holds_regs passRow pass_closed (fun _ mem => by simp [passRow] at mem) rfl
    (fun _ mem => by simp [passRow] at mem) inv

/-- At a selected PC of `[0x401b9d, 0x401bed]`, `r14b ≠ 0`: PID 1 fell through the `je`. -/
theorem pass_r14 {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (lo : 0x401b9d ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x401bed) : r14b s ≠ 0 := by
  have onS : ∃ p ∈ passRow.live, onSpan h (ctxOf s) p :=
    ⟨_, List.mem_singleton_self _, lo, hi, List.nil_prefix⟩
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _, stay, _⟩ :=
    pass_holds inv (ctxOf s) (here_of sel) onS
  have ip := at_anchor (r := passRow) rfl rfl anch
  obtain ⟨_, ext, gpr, rip⟩ := Receive.jumpForm_step_exact (.jcc8 4 0x71)
    inv0.endpoint.refined.machine sel0 (by rw [ip]; decide) (by rw [ip]; decide)
    (by rw [ip]; decide +kernel) (anchor_step inv eq dec)
  have selA := selected_ext ext sel0
  -- the jump fell through
  have fell : condHolds 4 (StatusFlags.ofRFLAGS e0.before.RFLAGS) = false := by
    cases c : condHolds 4 (StatusFlags.ofRFLAGS e0.before.RFLAGS)
    · rfl
    · simp only [c, ite_true, ip] at rip
      have tk : e0.after.RIP.toNat = 0x401c0e := by rw [rip]; decide
      obtain ⟨p, mem, plo, phi⟩ := after_on inv onS eq stay selA (by rw [tk]; decide +kernel)
      simp only [passRow, Span.at, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> (simp at plo phi; all_goals omega)
  obtain ⟨_, e2, _, _, _, _, _, _, ⟨zf, keep⟩, cap⟩ :=
    SlotLoops.prev_step inv0 sel0 (by rw [ip]) (by decide +kernel) test401b98
  have zf0 : (StatusFlags.ofRFLAGS e0.before.RFLAGS).ZF = false := fell
  rw [SlotLoops.flags_of_cap cap, zf] at zf0
  have r0 : s.regValue .r14 = e2.before.regValue .r14 := by
    have r := regs .r14 (by simp [passRow])
    change s.regValue .r14 = _ at r
    rw [r, reg_gpr gpr, SlotLoops.reg_of_cap cap, keep]
  intro zero
  have : (r14b e2.before == 0) = true := by
    rw [beq_iff_eq]; unfold r14b at zero ⊢; rw [← r0]; exact zero
  rw [this] at zf0
  cases zf0

/-! ### The key slot from the save RET to the intoRecord CALL -/

def keyRow : Row where
  anchors := [Span.at 0x40681e [0x40194a], Span.at 0x401938]
  live := [⟨0x401950, 0x401bed, []⟩]
  regs := [.r14]
  bytes := [(0x447ac8, 0x447b09)]

def saveRdxRow : Row where
  anchors := [Span.at 0x40193a]
  live := [⟨0x40193f, 0x40194a, []⟩]
  regs := [.rdx]

def saveRdiRow : Row where
  anchors := [Span.at 0x40193f]
  live := [⟨0x401942, 0x40194a, []⟩]
  regs := [.rdi]

def saveRsiRow : Row where
  anchors := [Span.at 0x401942]
  live := [⟨0x40194a, 0x40194a, []⟩]
  regs := [.rsi]

theorem key_l0 : liveOK keyRow ⟨0x401950, 0x401bed, []⟩ = true := by decide +kernel
theorem key_a : keyRow.anchors.all anchorOK = true := by decide +kernel
theorem saveRdx_l0 : liveOK saveRdxRow ⟨0x40193f, 0x40194a, []⟩ = true := by decide +kernel
theorem saveRdx_a0 : anchorOK (Span.at 0x40193a) = true := by decide +kernel
theorem saveRdi_l0 : liveOK saveRdiRow ⟨0x401942, 0x40194a, []⟩ = true := by decide +kernel
theorem saveRdi_a0 : anchorOK (Span.at 0x40193f) = true := by decide +kernel
theorem saveRsi_l0 : liveOK saveRsiRow ⟨0x40194a, 0x40194a, []⟩ = true := by decide +kernel
theorem saveRsi_a0 : anchorOK (Span.at 0x401942) = true := by decide +kernel

theorem key_closed : keyRow.closed = true := by
  simp only [Row.closed, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun x mem => ?_, fun p mem => ?_⟩, List.all_eq_true.mp key_a⟩
  · simp only [keyRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
    subst mem
    decide
  · simp only [keyRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
    subst mem
    exact key_l0
theorem saveRdx_closed : saveRdxRow.closed = true := closed_one rfl rfl (by decide) saveRdx_l0 saveRdx_a0
theorem saveRdi_closed : saveRdiRow.closed = true := closed_one rfl rfl (by decide) saveRdi_l0 saveRdi_a0
theorem saveRsi_closed : saveRsiRow.closed = true := closed_one rfl rfl (by decide) saveRsi_l0 saveRsi_a0

theorem key_holds {h s w} (inv : Invariant installed h s w) : keyRow.Holds h s :=
  Row.holds keyRow key_closed (fun _ mem => by simp [keyRow] at mem)
    (fun p mem => by
      simp only [keyRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
      subst mem
      exact calls_quiet (by decide +kernel) (by decide +kernel))
    (fun _ mem => by simp [keyRow] at mem) inv

theorem saveRdx_holds {h s w} (inv : Invariant installed h s w) : saveRdxRow.Holds h s :=
  Row.holds_regs saveRdxRow saveRdx_closed (fun _ mem => by simp [saveRdxRow] at mem) rfl
    (fun _ mem => by simp [saveRdxRow] at mem) inv
theorem saveRdi_holds {h s w} (inv : Invariant installed h s w) : saveRdiRow.Holds h s :=
  Row.holds_regs saveRdiRow saveRdi_closed (fun _ mem => by simp [saveRdiRow] at mem) rfl
    (fun _ mem => by simp [saveRdiRow] at mem) inv
theorem saveRsi_holds {h s w} (inv : Invariant installed h s w) : saveRsiRow.Holds h s :=
  Row.holds_regs saveRsiRow saveRsi_closed (fun _ mem => by simp [saveRsiRow] at mem) rfl
    (fun _ mem => by simp [saveRsiRow] at mem) inv

/-- The save CALL's arguments. -/
theorem save_args {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x40194a) :
    s.regValue .rsi = 0x447bb8 ∧ s.regValue .rdi = 0x447ac8 ∧ s.regValue .rdx = 0x41 := by
  have n : s.RIP.toNat = 0x40194a := by rw [pc]; rfl
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
      saveRsi_holds inv (ctxOf s) (here_of sel) ⟨_, List.mem_singleton_self _,
        by show 0x40194a ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x40194a; omega, List.nil_prefix⟩
    have ip := at_anchor (r := saveRsiRow) rfl rfl anch
    have w := (Census.F4011a0P02.row401942.step inv0.endpoint.refined.machine sel0 ip
      (anchor_step inv eq dec)).1.writes
    have sp := rsp_body inv0 sel0 (by rw [ip]; decide) (by rw [ip]; decide)
    have r := regs .rsi (by simp [saveRsiRow])
    change s.regValue .rsi = _ at r
    rw [r]
    change e0.after.regValue .rsi = e0.before.regValue .rsp + 0x1e8 at w
    rw [w, sp]
    rfl
  · obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
      saveRdi_holds inv (ctxOf s) (here_of sel) ⟨_, List.mem_singleton_self _,
        by show 0x401942 ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x40194a; omega, List.nil_prefix⟩
    have ip := at_anchor (r := saveRdiRow) rfl rfl anch
    have w := (Census.F4011a0P02.row40193f.step inv0.endpoint.refined.machine sel0 ip
      (anchor_step inv eq dec)).1.writes
    have r12 := r12AtCopies inv0 sel0 (.inl ip)
    have r := regs .rdi (by simp [saveRdiRow])
    change s.regValue .rdi = _ at r
    rw [r]
    change e0.after.regValue .rdi = e0.before.regValue .r12 at w
    rw [w, r12]
  · obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
      saveRdx_holds inv (ctxOf s) (here_of sel) ⟨_, List.mem_singleton_self _,
        by show 0x40193f ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x40194a; omega, List.nil_prefix⟩
    have ip := at_anchor (r := saveRdxRow) rfl rfl anch
    have w := (Census.F4011a0P01.row40193a.step inv0.endpoint.refined.machine sel0 ip
      (anchor_step inv eq dec)).1.writes
    have r := regs .rdx (by simp [saveRdxRow])
    change s.regValue .rdx = _ at r
    rw [r]
    exact w

/-- **The save segment.** At a selected intoRecord CALL `0x401bed` the key slot holds what the
save CALL's source held at the CALL. -/
theorem key_at_intoRecord (retAligned : Receive.Pid1RetAlignedOwn)
    (liveFrames : Coverage.Pid1LiveFramesOwn) {h q w} (inv : Invariant installed h q w)
    (sel : Control.selected q) (pc : q.RIP = 0x401bed) :
    ∃ pre call tail c, h = pre ++ call :: tail ∧ Invariant installed pre call.before c ∧
      Control.selected call.before ∧ call.before.RIP = 0x40194a ∧
      ∀ j : Fin 65, ∀ v, Control.gateByte call.before (0x447bb8+j.val) = some v →
        Control.gateByte q (0x447ac8+j.val) = some v := by
  have n : q.RIP.toNat = 0x401bed := by rw [pc]; rfl
  have onS : ∃ p ∈ keyRow.live, onSpan h (ctxOf q) p :=
    ⟨_, List.mem_singleton_self _,
      by show 0x401950 ≤ q.RIP.toNat; omega, by show q.RIP.toNat ≤ 0x401bed; omega, List.nil_prefix⟩
  have ps := pass_r14 inv sel (by omega) (by omega)
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, bytes, stay, _⟩ :=
    key_holds inv (ctxOf q) (here_of sel) onS
  have r14q : q.regValue .r14 = e0.after.regValue .r14 := regs .r14 (by simp [keyRow])
  rcases anch with ⟨_, p, pmem, lo, hi, chain⟩ | ⟨p, pmem, _⟩
  · simp only [keyRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
    rcases pmem with rfl | rfl
    · -- the save RET
      have ip : e0.before.RIP = 0x40681e := pc_of_at rfl rfl lo hi
      obtain ⟨pre, call, body, c, split, invC, selC, callPC, copy⟩ :=
        memcpy_leg retAligned liveFrames .save (.inl rfl) inv0 sel0 ip dec
          (anchor_step inv eq dec) chain
      obtain ⟨si, di, dx⟩ := save_args invC selC callPC
      refine ⟨pre, call, body ++ e0 :: rest, c, by rw [eq, split]; simp, invC, selC, callPC, ?_⟩
      intro j v read
      have moved := copy si di dx j v read
      have kept := bytes (0x447ac8 + j.val) ⟨_, List.mem_singleton_self _, by omega,
        by have := j.isLt; show 0x447ac8 + j.val < 0x447b09; omega⟩
      exact kept.trans moved
    · -- the skip `jne 0x401950` at `0x401938`: `r14b = 0`
      exfalso
      have ip : e0.before.RIP = 0x401938 := pc_of_at rfl rfl lo hi
      obtain ⟨_, ext, gpr, rip⟩ := Receive.jumpForm_step_exact (.jcc8 5 0x16)
        inv0.endpoint.refined.machine sel0 (by rw [ip]; decide) (by rw [ip]; decide)
        (by rw [ip]; decide +kernel) (anchor_step inv eq dec)
      have selA := selected_ext ext sel0
      have taken : condHolds 5 (StatusFlags.ofRFLAGS e0.before.RFLAGS) = true := by
        cases c : condHolds 5 (StatusFlags.ofRFLAGS e0.before.RFLAGS)
        · simp only [c, Bool.false_eq_true, ite_false, ip] at rip
          have fall : e0.after.RIP.toNat = 0x40193a := by rw [rip]; decide
          obtain ⟨p, mem, plo, phi⟩ := after_on inv onS eq stay selA (by rw [fall]; decide +kernel)
          simp only [keyRow, Span.at, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl | rfl <;> (simp at plo phi; all_goals omega)
        · rfl
      have zf0 : (StatusFlags.ofRFLAGS e0.before.RFLAGS).ZF = false := by
        have : (!(StatusFlags.ofRFLAGS e0.before.RFLAGS).ZF) = true := taken
        simpa using this
      obtain ⟨range, which⟩ := guard_r14 inv0 sel0 ip
      have zero : r14b e0.before = 0 := by
        rcases range with z | o
        · exact z
        · rw [which.mpr o] at zf0; cases zf0
      apply ps
      unfold r14b at zero ⊢
      rw [r14q, reg_gpr gpr]
      exact zero
  · simp [keyRow] at pmem

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
