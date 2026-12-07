import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.Reload
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.Steps
import ProvableZdr.Gate.Census.Rows.F4011a0P01
import ProvableZdr.Gate.Census.Rows.F4011a0P02
import ProvableZdr.Gate.Census.Rows.F4011a0P03
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers

/-! # The reload source at `0x402d35` comes from the record copy

At the reload CALL `0x402d35` the 97 bytes at `0x447b30` are the ones the record memcpy
(`0x401c08`) copied from `0x447bb0`:
* `exitRow` (anchor: the success exit `jne 0x402d20` at `0x401db1`) gives `r14b ≠ 0` at the reload
  CALL: the jump was taken, so the `test r14b,r14b` at `0x401dae` saw a nonzero byte;
* `recRow` keeps `[0x447b30, 0x447b91)` and `%r14` from memcpy's RET into `0x401c0e`, across the
  erase stores (`rsp+0x20..0x3f`, `rsp+0x80..0x9f`) and the success exit, to the reload CALL. The
  join `0x401c0e` has two more entries, the failure exits `je` at `0x401b9b` (`r14b = 0`, from the
  `test` at `0x401b98`) and `jmp` at `0x4017e0` (`r14 = 0`, from the `xor` at `0x4017dd`); they keep
  `%r14` to the reload CALL and contradict `exitRow`;
* `recRsiRow`, `recRdiRow`, `recRdxRow` give the record CALL its arguments;
* `memcpy_leg` turns the RET into the copy. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Sub.Kept
open Pid1Entries.Phase
open ProvableZdr.Gate.Contracts.Wire

/-! ### Tools -/

/-- The low byte of `%r14`. -/
abbrev r14b (s : KernelState) : BitVec 8 := (s.regValue .r14).extractLsb' 0 8

theorem selected_ext {s u : KernelState} (ext : u.external = s.external) (on : Control.selected s) :
    Control.selected u := by
  unfold Control.selected; rw [ext]; exact on

theorem reg_gpr {s u : KernelState} (gpr : u.GPR = s.GPR) (r : X86.Syntax.Reg) :
    u.regValue r = s.regValue r := by
  unfold X86.State.regValue; rw [gpr]

/-- After a row's anchor step, PID 1 (still selected, at a reached PC) is on the row. -/
theorem after_on {r : Row} {h s w} (inv : Invariant installed h s w)
    (on : ∃ p ∈ r.live, onSpan h (ctxOf s) p) {h0 e0 rest} (eq : h = h0 ++ e0 :: rest)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p)
    (selA : Control.selected e0.after) (reachA : ReleasePC.reached e0.after.RIP.toNat = true) :
    ∃ p ∈ r.live ++ r.anchors, p.lo ≤ e0.after.RIP.toNat ∧ e0.after.RIP.toNat ≤ p.hi := by
  obtain ⟨last, next, _⟩ := reached_link inv.reached eq
  rcases rest with _ | ⟨x, post⟩
  · obtain ⟨p, mem, lo, hi, _⟩ := on
    have e := last rfl
    subst e
    exact ⟨p, List.mem_append_left _ mem, lo, hi⟩
  · have here : Here x.before (ctxOf e0.after) := by rw [next x post rfl]; exact here_of selA
    obtain ⟨p, mem, lo, hi, _⟩ := stay [] x post rfl (ctxOf e0.after) here reachA
    exact ⟨p, mem, lo, hi⟩

/-- `test r14b,r14b` at `pc` (a census row): ZF is `r14b = 0`, `%r14` kept. -/
theorem test_r14 (row : Census.FastEffectSite) {pc : Nat} (hpc : row.pc.toNat = pc)
    (eff : ∀ st, row.effect st = testR8R8Effect row.pc 3 14 14 st) :
    SlotLoops.OwnStep pc fun t u =>
      (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (r14b t == 0) ∧ u.regValue .r14 = t.regValue .r14 := by
  refine ⟨fun {g t w' i u es} inv sel ip st => ?_⟩
  have at_ : t.RIP = row.pc := BitVec.eq_of_toNat_eq (by rw [ip, hpc])
  obtain ⟨effect, _, ext⟩ := row.step inv.endpoint.refined.machine sel at_ st
  rw [eff] at effect
  have hf : (testFlags (r14b t &&& r14b t)).Allows (StatusFlags.ofRFLAGS u.RFLAGS) := effect.flags
  rw [BitVec.and_self] at hf
  refine ⟨Receive.selected_of_tables sel (CryptoBridge.kernelTables_of_effect effect), hf.2.2.2.1, ?_⟩
  exact effect.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl

theorem test401dae : SlotLoops.OwnStep 0x401dae fun t u =>
    (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (r14b t == 0) ∧ u.regValue .r14 = t.regValue .r14 :=
  test_r14 Census.F4011a0P03.row401dae rfl (fun _ => rfl)

theorem test401b98 : SlotLoops.OwnStep 0x401b98 fun t u =>
    (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (r14b t == 0) ∧ u.regValue .r14 = t.regValue .r14 :=
  test_r14 Census.F4011a0P02.row401b98 rfl (fun _ => rfl)

/-- `xor r14d,r14d` at `0x4017dd`: `%r14 = 0`. -/
theorem xor4017dd : SlotLoops.OwnStep 0x4017dd fun _ u => u.regValue .r14 = 0 := by
  refine ⟨fun {g t w' i u es} inv sel ip st => ?_⟩
  have at_ : t.RIP = 0x4017dd := BitVec.eq_of_toNat_eq (by rw [ip]; rfl)
  obtain ⟨effect, _, ext⟩ := Census.F4011a0P01.row4017dd.step inv.endpoint.refined.machine sel at_ st
  refine ⟨Receive.selected_of_tables sel (CryptoBridge.kernelTables_of_effect effect), ?_⟩
  have w := effect.writes
  change u.GPR[gprIndex 14] = ((Operand.reg 14 : Operand 32).read (attemptState t i.bits) ^^^
    (Operand.reg 14 : Operand 32).read (attemptState t i.bits)).zeroExtend 64 at w
  have z : u.GPR[gprIndex 14] = 0 := by simpa using w
  exact z

/-! ### The success exit -/

def exitRow : Row where
  anchors := [Span.at 0x401db1]
  live := [⟨0x402d20, 0x402d35, []⟩]
  regs := [.r14]

set_option maxRecDepth 65536

theorem exit_l0 : liveOK exitRow ⟨0x402d20, 0x402d35, []⟩ = true := by decide +kernel
theorem exit_a0 : anchorOK (Span.at 0x401db1) = true := by decide +kernel
theorem exit_closed : exitRow.closed = true := closed_one rfl rfl (by decide) exit_l0 exit_a0

theorem exit_holds {h s w} (inv : Invariant installed h s w) : exitRow.Holds h s :=
  Row.holds_regs exitRow exit_closed (fun _ mem => by simp [exitRow] at mem) rfl
    (fun _ mem => by simp [exitRow] at mem) inv

/-- At a selected PC of `[0x402d20, 0x402d35]`, `r14b ≠ 0`: PID 1 took the success exit. -/
theorem exit_r14 {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (lo : 0x402d20 ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x402d35) : r14b s ≠ 0 := by
  have onS : ∃ p ∈ exitRow.live, onSpan h (ctxOf s) p :=
    ⟨_, List.mem_singleton_self _, lo, hi, List.nil_prefix⟩
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _, stay, _⟩ :=
    exit_holds inv (ctxOf s) (here_of sel) onS
  have ip := at_anchor (r := exitRow) rfl rfl anch
  obtain ⟨_, ext, gpr, rip⟩ := Receive.jumpForm_step_exact (.jcc32 5 0xf69)
    inv0.endpoint.refined.machine sel0 (by rw [ip]; decide) (by rw [ip]; decide)
    (by rw [ip]; decide +kernel) (anchor_step inv eq dec)
  have selA := selected_ext ext sel0
  -- the jump was taken
  have taken : condHolds 5 (StatusFlags.ofRFLAGS e0.before.RFLAGS) = true := by
    cases c : condHolds 5 (StatusFlags.ofRFLAGS e0.before.RFLAGS)
    · simp only [c, Bool.false_eq_true, ite_false, ip] at rip
      have fall : e0.after.RIP.toNat = 0x401db7 := by rw [rip]; decide
      obtain ⟨p, mem, plo, phi⟩ := after_on inv onS eq stay selA (by rw [fall]; decide +kernel)
      simp only [exitRow, Span.at, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> (simp at plo phi; all_goals omega)
    · rfl
  obtain ⟨_, e2, _, _, _, _, _, _, ⟨zf, keep⟩, cap⟩ :=
    SlotLoops.prev_step inv0 sel0 (by rw [ip]) (by decide +kernel) test401dae
  have zf0 : (StatusFlags.ofRFLAGS e0.before.RFLAGS).ZF = false := by
    have : (!(StatusFlags.ofRFLAGS e0.before.RFLAGS).ZF) = true := taken
    simpa using this
  rw [SlotLoops.flags_of_cap cap, zf] at zf0
  have r0 : s.regValue .r14 = e2.before.regValue .r14 := by
    have r := regs .r14 (by simp [exitRow])
    change s.regValue .r14 = _ at r
    rw [r, reg_gpr gpr, SlotLoops.reg_of_cap cap, keep]
  intro zero
  have : (r14b e2.before == 0) = true := by
    rw [beq_iff_eq]; unfold r14b at zero ⊢; rw [← r0]; exact zero
  rw [this] at zf0
  cases zf0

/-! ### The record bytes from the record RET to the reload CALL -/

def recRow : Row where
  anchors := [Span.at 0x40681e [0x401c08], Span.at 0x401b9b, Span.at 0x4017e0]
  live := [⟨0x401c0e, 0x401db1, []⟩, ⟨0x402d20, 0x402d35, []⟩]
  regs := [.r14]
  bytes := [(0x447b30, 0x447b91)]

def recRsiRow : Row where
  anchors := [Span.at 0x401c00]
  live := [⟨0x401c08, 0x401c08, []⟩]
  regs := [.rsi]

def recRdiRow : Row where
  anchors := [Span.at 0x401bf8]
  live := [⟨0x401c00, 0x401c08, []⟩]
  regs := [.rdi]

def recRdxRow : Row where
  anchors := [Span.at 0x401bf3]
  live := [⟨0x401bf8, 0x401c08, []⟩]
  regs := [.rdx]

theorem rec_l0 : liveOK recRow ⟨0x401c0e, 0x401db1, []⟩ = true := by decide +kernel
theorem rec_l1 : liveOK recRow ⟨0x402d20, 0x402d35, []⟩ = true := by decide +kernel
theorem rec_a : recRow.anchors.all anchorOK = true := by decide +kernel
theorem recRsi_l0 : liveOK recRsiRow ⟨0x401c08, 0x401c08, []⟩ = true := by decide +kernel
theorem recRsi_a0 : anchorOK (Span.at 0x401c00) = true := by decide +kernel
theorem recRdi_l0 : liveOK recRdiRow ⟨0x401c00, 0x401c08, []⟩ = true := by decide +kernel
theorem recRdi_a0 : anchorOK (Span.at 0x401bf8) = true := by decide +kernel
theorem recRdx_l0 : liveOK recRdxRow ⟨0x401bf8, 0x401c08, []⟩ = true := by decide +kernel
theorem recRdx_a0 : anchorOK (Span.at 0x401bf3) = true := by decide +kernel

theorem rec_closed : recRow.closed = true := by
  simp only [Row.closed, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun x mem => ?_, fun p mem => ?_⟩, List.all_eq_true.mp rec_a⟩
  · simp only [recRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
    subst mem
    decide
  · simp only [recRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl
    · exact rec_l0
    · exact rec_l1
theorem recRsi_closed : recRsiRow.closed = true := closed_one rfl rfl (by decide) recRsi_l0 recRsi_a0
theorem recRdi_closed : recRdiRow.closed = true := closed_one rfl rfl (by decide) recRdi_l0 recRdi_a0
theorem recRdx_closed : recRdxRow.closed = true := closed_one rfl rfl (by decide) recRdx_l0 recRdx_a0

theorem rec_holds {h s w} (inv : Invariant installed h s w) : recRow.Holds h s :=
  Row.holds recRow rec_closed (fun _ mem => by simp [recRow] at mem)
    (fun p mem => by
      simp only [recRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
      rcases mem with rfl | rfl
      · exact calls_quiet (by decide +kernel) (by decide +kernel)
      · exact calls_quiet (by decide +kernel) (by decide +kernel))
    (fun _ mem => by simp [recRow] at mem) inv

theorem recRsi_holds {h s w} (inv : Invariant installed h s w) : recRsiRow.Holds h s :=
  Row.holds_regs recRsiRow recRsi_closed (fun _ mem => by simp [recRsiRow] at mem) rfl
    (fun _ mem => by simp [recRsiRow] at mem) inv
theorem recRdi_holds {h s w} (inv : Invariant installed h s w) : recRdiRow.Holds h s :=
  Row.holds_regs recRdiRow recRdi_closed (fun _ mem => by simp [recRdiRow] at mem) rfl
    (fun _ mem => by simp [recRdiRow] at mem) inv
theorem recRdx_holds {h s w} (inv : Invariant installed h s w) : recRdxRow.Holds h s :=
  Row.holds_regs recRdxRow recRdx_closed (fun _ mem => by simp [recRdxRow] at mem) rfl
    (fun _ mem => by simp [recRdxRow] at mem) inv

/-- The record CALL's arguments. -/
theorem record_args {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x401c08) :
    s.regValue .rsi = 0x447bb0 ∧ s.regValue .rdi = 0x447b30 ∧ s.regValue .rdx = 0x61 := by
  have n : s.RIP.toNat = 0x401c08 := by rw [pc]; rfl
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
      recRsi_holds inv (ctxOf s) (here_of sel) ⟨_, List.mem_singleton_self _,
        by show 0x401c08 ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x401c08; omega, List.nil_prefix⟩
    have ip := at_anchor (r := recRsiRow) rfl rfl anch
    have w := (Census.F4011a0P02.row401c00.step inv0.endpoint.refined.machine sel0 ip
      (anchor_step inv eq dec)).1.writes
    have sp := rsp_body inv0 sel0 (by rw [ip]; decide) (by rw [ip]; decide)
    have r := regs .rsi (by simp [recRsiRow])
    change s.regValue .rsi = _ at r
    rw [r]
    change e0.after.regValue .rsi = e0.before.regValue .rsp + 0x1e0 at w
    rw [w, sp]
    rfl
  · obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
      recRdi_holds inv (ctxOf s) (here_of sel) ⟨_, List.mem_singleton_self _,
        by show 0x401c00 ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x401c08; omega, List.nil_prefix⟩
    have ip := at_anchor (r := recRdiRow) rfl rfl anch
    have w := (Census.F4011a0P02.row401bf8.step inv0.endpoint.refined.machine sel0 ip
      (anchor_step inv eq dec)).1.writes
    have sp := rsp_body inv0 sel0 (by rw [ip]; decide) (by rw [ip]; decide)
    have r := regs .rdi (by simp [recRdiRow])
    change s.regValue .rdi = _ at r
    rw [r]
    change e0.after.regValue .rdi = e0.before.regValue .rsp + 0x160 at w
    rw [w, sp]
    rfl
  · obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
      recRdx_holds inv (ctxOf s) (here_of sel) ⟨_, List.mem_singleton_self _,
        by show 0x401bf8 ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x401c08; omega, List.nil_prefix⟩
    have ip := at_anchor (r := recRdxRow) rfl rfl anch
    have w := (Census.F4011a0P02.row401bf3.step inv0.endpoint.refined.machine sel0 ip
      (anchor_step inv eq dec)).1.writes
    have r := regs .rdx (by simp [recRdxRow])
    change s.regValue .rdx = _ at r
    rw [r]
    exact w

/-- **The record segment.** At a selected reload CALL `0x402d35` the record bytes hold what the
record CALL's source held at the CALL. -/
theorem record_at_reload (retAligned : Receive.Pid1RetAlignedOwn)
    (liveFrames : Coverage.Pid1LiveFramesOwn) {h x w} (inv : Invariant installed h x w)
    (sel : Control.selected x) (pc : x.RIP = 0x402d35) :
    ∃ pre call tail c, h = pre ++ call :: tail ∧ Invariant installed pre call.before c ∧
      Control.selected call.before ∧ call.before.RIP = 0x401c08 ∧
      ∀ j : Fin 97, ∀ v, Control.gateByte call.before (0x447bb0+j.val) = some v →
        Control.gateByte x (0x447b30+j.val) = some v := by
  have n : x.RIP.toNat = 0x402d35 := by rw [pc]; rfl
  have onS : ∃ p ∈ recRow.live, onSpan h (ctxOf x) p :=
    ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
      by show 0x402d20 ≤ x.RIP.toNat; omega, by show x.RIP.toNat ≤ 0x402d35; omega, List.nil_prefix⟩
  have ex := exit_r14 inv sel (by omega) (by omega)
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, bytes, stay, _⟩ :=
    rec_holds inv (ctxOf x) (here_of sel) onS
  have r14x : x.regValue .r14 = e0.after.regValue .r14 := regs .r14 (by simp [recRow])
  rcases anch with ⟨_, p, pmem, lo, hi, chain⟩ | ⟨p, pmem, _⟩
  · simp only [recRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
    rcases pmem with rfl | rfl | rfl
    · -- the record RET
      have ip : e0.before.RIP = 0x40681e := pc_of_at rfl rfl lo hi
      obtain ⟨pre, call, body, c, split, invC, selC, callPC, copy⟩ :=
        memcpy_leg retAligned liveFrames .record (.inr (.inr (.inl rfl))) inv0 sel0 ip dec
          (anchor_step inv eq dec) chain
      obtain ⟨si, di, dx⟩ := record_args invC selC callPC
      refine ⟨pre, call, body ++ e0 :: rest, c, by rw [eq, split]; simp, invC, selC, callPC, ?_⟩
      intro j v read
      have moved := copy si di dx j v read
      have kept := bytes (0x447b30 + j.val) ⟨_, List.mem_singleton_self _, by omega,
        by have := j.isLt; show 0x447b30 + j.val < 0x447b91; omega⟩
      exact kept.trans moved
    · -- the failure exit `je 0x401c0e` at `0x401b9b`: `r14b = 0`
      exfalso
      have ip : e0.before.RIP = 0x401b9b := pc_of_at rfl rfl lo hi
      obtain ⟨_, ext, gpr, rip⟩ := Receive.jumpForm_step_exact (.jcc8 4 0x71)
        inv0.endpoint.refined.machine sel0 (by rw [ip]; decide) (by rw [ip]; decide)
        (by rw [ip]; decide +kernel) (anchor_step inv eq dec)
      have selA := selected_ext ext sel0
      have taken : condHolds 4 (StatusFlags.ofRFLAGS e0.before.RFLAGS) = true := by
        cases c : condHolds 4 (StatusFlags.ofRFLAGS e0.before.RFLAGS)
        · simp only [c, Bool.false_eq_true, ite_false, ip] at rip
          have fall : e0.after.RIP.toNat = 0x401b9d := by rw [rip]; decide
          obtain ⟨p, mem, plo, phi⟩ := after_on inv onS eq stay selA (by rw [fall]; decide +kernel)
          simp only [recRow, Span.at, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl | rfl | rfl | rfl <;> (simp at plo phi; all_goals omega)
        · rfl
      obtain ⟨_, e2, _, _, _, _, _, _, ⟨zf, keep⟩, cap⟩ :=
        SlotLoops.prev_step inv0 sel0 (by rw [ip]) (by decide +kernel) test401b98
      have zf0 : (StatusFlags.ofRFLAGS e0.before.RFLAGS).ZF = true := taken
      rw [SlotLoops.flags_of_cap cap, zf] at zf0
      apply ex
      have r0 : x.regValue .r14 = e2.before.regValue .r14 := by
        rw [r14x, reg_gpr gpr, SlotLoops.reg_of_cap cap, keep]
      unfold r14b
      rw [r0]
      exact beq_iff_eq.mp zf0
    · -- the failure exit `jmp 0x401c0e` at `0x4017e0`: `r14 = 0`
      exfalso
      have ip : e0.before.RIP = 0x4017e0 := pc_of_at rfl rfl lo hi
      obtain ⟨_, _, gpr, _⟩ := Receive.jumpForm_step_exact (.jmp32 0x429)
        inv0.endpoint.refined.machine sel0 (by rw [ip]; decide) (by rw [ip]; decide)
        (by rw [ip]; decide +kernel) (anchor_step inv eq dec)
      obtain ⟨_, e2, _, _, _, _, _, _, zero, cap⟩ :=
        SlotLoops.prev_step inv0 sel0 (by rw [ip]) (by decide +kernel) xor4017dd
      apply ex
      have r0 : x.regValue .r14 = 0 := by
        rw [r14x, reg_gpr gpr, SlotLoops.reg_of_cap cap, zero]
      unfold r14b
      rw [r0]
      rfl
  · simp [recRow] at pmem

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
