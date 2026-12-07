import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.SeedReload
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.Public

/-! # The nonce buffer row

`nonceRow` keeps the receive buffer's first 32 bytes `[0x4510c0, 0x4510e0)` from the ATTEST arm of
`gate_main` (`0x400d32`, after `jne` at `0x400d2c` falls through) through `record_phase`, the
attest arm of `gate_phase` and its tail to the encoder start `0x402d7e`.

* The four memcpy CALLs of the arm (`0x40194a`, `0x401bed`, `0x401c08`, `0x402d35`) are live; their
  RETs (`0x40681e` under the CALL) are anchors, and the keep crosses them by the memcpy leg
  (`Nonce/Keep.lean`).
* The tail stores through `rbx` are bounded by hand (`rbx = 0x44e040`, `rbx_keeps`).
* Calls: the getrandom SYSCALL writes `[0x4479f0, +32)` (`rdi`, `rsi` rows below and the
  measured row's number 318); the P-256 outputs are `rcx`/`r8` (scalar frame, `public_regs`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Nonce
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Sub.Kept
open Pid1Entries.Phase WriteCensus

/-- The CALL sites below `gate_phase`'s attest arm: `record_phase`'s CALL, then `gate_main`'s. -/
def ch : List Nat := [0x400020, 0x400d48]

def nonceRow : Row where
  anchors := [Span.at 0x400d2c, Span.at 0x40681e (0x40194a :: ch), Span.at 0x40681e (0x401bed :: ch),
    Span.at 0x40681e (0x401c08 :: ch), Span.at 0x40681e (0x402d35 :: ch)]
  live := [⟨0x400d32, 0x400d48, []⟩, ⟨0x400014, 0x400020, [0x400d48]⟩, ⟨0x4011a0, 0x4011c0, ch⟩,
    ⟨0x4013fd, 0x401dba, ch⟩, ⟨0x402d20, 0x402d7e, ch⟩, ⟨0x400140, 0x400157, 0x401453 :: ch⟩]
  bytes := [(0x4510c0, 0x4510e0)]
  byHand := [0x402d4b, 0x402d52, 0x402d61, 0x402d70, 0x402d77]

/-! ### Register rows for the call buffers -/

/-- `rbp = rsp + 0x20` from `0x40143a` through the attest arm (the getrandom buffer). -/
def rbpRow : Row where
  anchors := [Span.at 0x40143a]
  live := [⟨0x40143f, 0x401dba, []⟩, ⟨0x400140, 0x400157, [0x401453]⟩,
    ⟨0x4067f0, 0x40681e, [0x40194a]⟩, ⟨0x4067f0, 0x40681e, [0x401bed]⟩,
    ⟨0x4067f0, 0x40681e, [0x401c08]⟩]
  regs := [.rbp]

/-- `rdi = rbp` from `0x401450` to the getrandom SYSCALL. -/
def rdiWRow : Row where
  anchors := [Span.at 0x401450]
  live := [⟨0x401453, 0x401453, []⟩, ⟨0x400140, 0x400155, []⟩]
  regs := [.rdi]

/-- `rsi = 0x20` from the wrapper's first instruction to its SYSCALL. -/
def rsiWRow : Row where
  anchors := [Span.at 0x400140]
  live := [⟨0x400145, 0x400155, []⟩]
  regs := [.rsi]

/-- `r8 = 0x49`, the public-key CALL's output capacity, up to `0x401913`. -/
def r8Row : Row where
  anchors := [Span.at 0x4018f5]
  live := [⟨0x4018fb, 0x401913, []⟩]
  regs := [.r8]

set_option maxRecDepth 65536

theorem nonce_closed : nonceRow.closed = true := by kept_closed nonceRow
theorem rbp_closed : rbpRow.closed = true := by kept_closed rbpRow
theorem rdiW_closed : rdiWRow.closed = true := by kept_closed rdiWRow
theorem rsiW_closed : rsiWRow.closed = true :=
  Key.closed_one rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
theorem r8_closed : r8Row.closed = true :=
  Key.closed_one rfl rfl (by decide) (by decide +kernel) (by decide +kernel)

theorem rbp_holds {h s w} (inv : Invariant installed h s w) : rbpRow.Holds h s :=
  Row.holds_regs rbpRow rbp_closed (fun _ mem => by simp [rbpRow] at mem) rfl
    (fun _ mem => by simp [rbpRow] at mem) inv
theorem rdiW_holds {h s w} (inv : Invariant installed h s w) : rdiWRow.Holds h s :=
  Row.holds_regs rdiWRow rdiW_closed (fun _ mem => by simp [rdiWRow] at mem) rfl
    (fun _ mem => by simp [rdiWRow] at mem) inv
theorem rsiW_holds {h s w} (inv : Invariant installed h s w) : rsiWRow.Holds h s :=
  Row.holds_regs rsiWRow rsiW_closed (fun _ mem => by simp [rsiWRow] at mem) rfl
    (fun _ mem => by simp [rsiWRow] at mem) inv
theorem r8_holds {h s w} (inv : Invariant installed h s w) : r8Row.Holds h s :=
  Row.holds_regs r8Row r8_closed (fun _ mem => by simp [r8Row] at mem) rfl
    (fun _ mem => by simp [r8Row] at mem) inv

/-- `rbp = 0x4479f0` on the attest arm. -/
theorem rbp_at {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (lo : 0x40143f ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x401dba) : s.regValue .rbp = 0x4479f0 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
    rbp_holds inv (ctxOf s) (here_of sel) ⟨⟨0x40143f, 0x401dba, []⟩, by simp [rbpRow],
      by show 0x40143f ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x401dba; omega,
      List.nil_prefix⟩
  have ip := Key.at_anchor (r := rbpRow) rfl rfl anch
  have w := (Census.F4011a0P00.row40143a.step inv0.endpoint.refined.machine sel0 ip
    (anchor_step inv eq dec)).1.writes
  have sp := Key.rsp_body inv0 sel0 (by rw [ip]; decide) (by rw [ip]; decide)
  have r := regs .rbp (by simp [rbpRow])
  change s.regValue .rbp = _ at r
  rw [r]
  change e0.after.regValue .rbp = e0.before.regValue .rsp + 0x20 at w
  rw [w, sp]
  rfl

/-- At PID 1's context at the getrandom SYSCALL (visible or saved), `rdi = 0x4479f0`. -/
theorem rdi_wrapper {h s w} (inv : Invariant installed h s w) (ctx : ThreadContext)
    (here : Here s ctx) (pc : ctx.RIP.toNat = 0x400155) : ctx.get .rdi = 0x4479f0 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
    rdiW_holds inv ctx here ⟨⟨0x400140, 0x400155, []⟩, by simp [rdiWRow],
      by show 0x400140 ≤ ctx.RIP.toNat; omega, by show ctx.RIP.toNat ≤ 0x400155; omega,
      List.nil_prefix⟩
  have ip := Key.at_anchor (r := rdiWRow) rfl rfl anch
  have w := (Census.F4011a0P00.row401450.step inv0.endpoint.refined.machine sel0 ip
    (anchor_step inv eq dec)).1.writes
  have bp := rbp_at inv0 sel0 (by rw [ip]; decide) (by rw [ip]; decide)
  have r := regs .rdi (by simp [rdiWRow])
  rw [r]
  change e0.after.regValue .rdi = e0.before.regValue .rbp at w
  rw [w, bp]

/-- At PID 1's context at the getrandom SYSCALL, `rsi = 0x20`. -/
theorem rsi_wrapper {h s w} (inv : Invariant installed h s w) (ctx : ThreadContext)
    (here : Here s ctx) (pc : ctx.RIP.toNat = 0x400155) : ctx.get .rsi = 0x20 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
    rsiW_holds inv ctx here ⟨⟨0x400145, 0x400155, []⟩, by simp [rsiWRow],
      by show 0x400145 ≤ ctx.RIP.toNat; omega, by show ctx.RIP.toNat ≤ 0x400155; omega,
      List.nil_prefix⟩
  have ip := Key.at_anchor (r := rsiWRow) rfl rfl anch
  have w := (Census.F400140.row400140.step inv0.endpoint.refined.machine sel0 ip
    (anchor_step inv eq dec)).1.writes
  have r := regs .rsi (by simp [rsiWRow])
  rw [r]
  exact w

/-- `mov r9,0x301000` at `0x401913` keeps `r8`. -/
theorem mov401913r8 : SlotLoops.OwnStep 0x401913 fun t u => u.regValue .r8 = t.regValue .r8 := by
  refine ⟨fun {g t w' i u es} inv sel ip st => ?_⟩
  have at_ : t.RIP = 0x401913 := BitVec.eq_of_toNat_eq (by rw [ip]; rfl)
  obtain ⟨effect, _, _⟩ := Census.F4011a0P01.row401913.step inv.endpoint.refined.machine sel at_ st
  exact ⟨Receive.selected_of_tables sel (CryptoBridge.kernelTables_of_effect effect),
    effect.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl⟩

/-- At a selected public-key CALL, `r8 = 0x49`. -/
theorem public_r8 {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x40191a) : s.regValue .r8 = 0x49 := by
  obtain ⟨_, e2, _, _, _, sel2, ip2, inv2, k8, cap⟩ :=
    SlotLoops.prev_step inv sel (by rw [pc]) (by decide +kernel) mov401913r8
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
    r8_holds inv2 (ctxOf e2.before) (here_of sel2) ⟨_, List.mem_singleton_self _,
      by show 0x4018fb ≤ e2.before.RIP.toNat; omega,
      by show e2.before.RIP.toNat ≤ 0x401913; omega, List.nil_prefix⟩
  have ip := Key.at_anchor (r := r8Row) rfl rfl anch
  have w := (Census.F4011a0P01.row4018f5.step inv0.endpoint.refined.machine sel0 ip
    (anchor_step inv2 eq dec)).1.writes
  have r := regs .r8 (by simp [r8Row])
  change e2.before.regValue .r8 = _ at r
  rw [SlotLoops.reg_of_cap cap, k8, r]
  exact w

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Nonce
