import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.MemcpyLeg
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRows
import ProvableZdr.Gate.Census.Rows.F4011a0P06

/-! # The key slot at the encoder start comes from the reload copy

At `0x402d7e` the 65 bytes at `0x447ac8` are the ones the reload memcpy (`0x402d35`) copied from
`0x447b50`:
* `tailRow` keeps `[0x447ac8, 0x447b09)` from memcpy's RET into `0x402d3b` to `0x402d7e` (the stores
  in between go to the session record through `rbx`);
* `rsiRow`, `rdiRow`, `rdxRow` give the CALL its arguments `0x447b50`, `0x447ac8`, `0x41` from the
  three setup instructions `0x402d20`, `0x402d28`, `0x402d30`;
* `memcpy_leg` turns the RET into the copy. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Sub.Kept
open Pid1Entries.Phase
open ProvableZdr.Gate.Contracts.Wire

/-! ### The rows -/

def tailRow : Row where
  anchors := [Span.at 0x40681e [0x402d35]]
  live := [⟨0x402d3b, 0x402d7e, []⟩]
  bytes := [(0x447ac8, 0x447b09)]

def rsiRow : Row where
  anchors := [Span.at 0x402d20]
  live := [⟨0x402d28, 0x402d35, []⟩]
  regs := [.rsi]

def rdiRow : Row where
  anchors := [Span.at 0x402d28]
  live := [⟨0x402d30, 0x402d35, []⟩]
  regs := [.rdi]

def rdxRow : Row where
  anchors := [Span.at 0x402d30]
  live := [⟨0x402d35, 0x402d35, []⟩]
  regs := [.rdx]

set_option maxRecDepth 65536

theorem tail_l0 : liveOK tailRow ⟨0x402d3b, 0x402d7e, []⟩ = true := by decide +kernel
theorem tail_a0 : anchorOK (Span.at 0x40681e [0x402d35]) = true := by decide +kernel
theorem rsi_l0 : liveOK rsiRow ⟨0x402d28, 0x402d35, []⟩ = true := by decide +kernel
theorem rsi_a0 : anchorOK (Span.at 0x402d20) = true := by decide +kernel
theorem rdi_l0 : liveOK rdiRow ⟨0x402d30, 0x402d35, []⟩ = true := by decide +kernel
theorem rdi_a0 : anchorOK (Span.at 0x402d28) = true := by decide +kernel
theorem rdx_l0 : liveOK rdxRow ⟨0x402d35, 0x402d35, []⟩ = true := by decide +kernel
theorem rdx_a0 : anchorOK (Span.at 0x402d30) = true := by decide +kernel

/-- A row with one live span and one anchor is closed by its two checks. -/
theorem closed_one {r : Row} {p a : Span} (live : r.live = [p]) (anchors : r.anchors = [a])
    (inBss : r.bytes.all (fun b => decide (0x408000 ≤ b.1) && decide (b.2 ≤ 0x554728)) = true)
    (lp : liveOK r p = true) (la : anchorOK a = true) : r.closed = true := by
  simp only [Row.closed, Bool.and_eq_true]
  refine ⟨⟨inBss, List.all_eq_true.mpr fun q mem => ?_⟩, List.all_eq_true.mpr fun q mem => ?_⟩
  · rw [live, List.mem_singleton] at mem
    subst mem
    exact lp
  · rw [anchors, List.mem_singleton] at mem
    subst mem
    exact la

theorem tail_closed : tailRow.closed = true := closed_one rfl rfl (by decide) tail_l0 tail_a0
theorem rsi_closed : rsiRow.closed = true := closed_one rfl rfl (by decide) rsi_l0 rsi_a0
theorem rdi_closed : rdiRow.closed = true := closed_one rfl rfl (by decide) rdi_l0 rdi_a0
theorem rdx_closed : rdxRow.closed = true := closed_one rfl rfl (by decide) rdx_l0 rdx_a0

theorem tail_holds {h s w} (inv : Invariant installed h s w) : tailRow.Holds h s :=
  Row.holds tailRow tail_closed (fun _ mem => by simp [tailRow] at mem)
    (fun p mem => by
      simp only [tailRow, List.mem_singleton] at mem
      subst mem
      exact calls_quiet (by decide +kernel) (by decide +kernel))
    (fun _ mem => by simp [tailRow] at mem) inv

theorem rsi_holds {h s w} (inv : Invariant installed h s w) : rsiRow.Holds h s :=
  Row.holds_regs rsiRow rsi_closed (fun _ mem => by simp [rsiRow] at mem) rfl
    (fun _ mem => by simp [rsiRow] at mem) inv
theorem rdi_holds {h s w} (inv : Invariant installed h s w) : rdiRow.Holds h s :=
  Row.holds_regs rdiRow rdi_closed (fun _ mem => by simp [rdiRow] at mem) rfl
    (fun _ mem => by simp [rdiRow] at mem) inv
theorem rdx_holds {h s w} (inv : Invariant installed h s w) : rdxRow.Holds h s :=
  Row.holds_regs rdxRow rdx_closed (fun _ mem => by simp [rdxRow] at mem) rfl
    (fun _ mem => by simp [rdxRow] at mem) inv

/-! ### Values -/

/-- `rsp = 0x4479d0` at a selected PC of `gate_phase`'s body. -/
theorem rsp_body {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (lo : 0x4011b1 ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x4057e4) : s.regValue .rsp = 0x4479d0 :=
  BitVec.toNat_inj.mp (inv.endpoint.refined.machine.dispatcher.stack _
    (Control.activeContext sel.1 sel.2) (.inl ⟨lo, hi⟩))

/-- The anchor edge of a one-anchor row at `pc`, with no `returns`. -/
theorem at_anchor {r : Row} {a : Nat} (anchors : r.anchors = [Span.at a]) (returns : r.returns = [])
    {h0 : List Edge} {e0 : Edge} (anch : r.Anchored h0 e0) (small : a < 2 ^ 64 := by decide) :
    e0.before.RIP = BitVec.ofNat 64 a := by
  rcases anch with ⟨_, p, pmem, lo, hi, _⟩ | ⟨p, pmem, _⟩
  · rw [anchors, List.mem_singleton] at pmem
    subst pmem
    exact pc_of_at rfl rfl lo hi small
  · rw [returns] at pmem
    cases pmem

/-- The reload CALL's arguments. -/
theorem reload_args {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x402d35) :
    s.regValue .rsi = 0x447b50 ∧ s.regValue .rdi = 0x447ac8 ∧ s.regValue .rdx = 0x41 := by
  have n : s.RIP.toNat = 0x402d35 := by rw [pc]; rfl
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
      rsi_holds inv (ctxOf s) (here_of sel) ⟨_, List.mem_singleton_self _,
        by show 0x402d28 ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x402d35; omega, List.nil_prefix⟩
    have ip := at_anchor (r := rsiRow) rfl rfl anch
    have w := (Census.F4011a0P06.row402d20.step inv0.endpoint.refined.machine sel0 ip
      (anchor_step inv eq dec)).1.writes
    have sp := rsp_body inv0 sel0 (by rw [ip]; decide) (by rw [ip]; decide)
    have r := regs .rsi (by simp [rsiRow])
    change s.regValue .rsi = _ at r
    rw [r]
    change e0.after.regValue .rsi = e0.before.regValue .rsp + 0x180 at w
    rw [w, sp]
    rfl
  · obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
      rdi_holds inv (ctxOf s) (here_of sel) ⟨_, List.mem_singleton_self _,
        by show 0x402d30 ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x402d35; omega, List.nil_prefix⟩
    have ip := at_anchor (r := rdiRow) rfl rfl anch
    have w := (Census.F4011a0P06.row402d28.step inv0.endpoint.refined.machine sel0 ip
      (anchor_step inv eq dec)).1.writes
    have sp := rsp_body inv0 sel0 (by rw [ip]; decide) (by rw [ip]; decide)
    have r := regs .rdi (by simp [rdiRow])
    change s.regValue .rdi = _ at r
    rw [r]
    change e0.after.regValue .rdi = e0.before.regValue .rsp + 0xf8 at w
    rw [w, sp]
    rfl
  · obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
      rdx_holds inv (ctxOf s) (here_of sel) ⟨_, List.mem_singleton_self _,
        by show 0x402d35 ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x402d35; omega, List.nil_prefix⟩
    have ip := at_anchor (r := rdxRow) rfl rfl anch
    have w := (Census.F4011a0P06.row402d30.step inv0.endpoint.refined.machine sel0 ip
      (anchor_step inv eq dec)).1.writes
    have r := regs .rdx (by simp [rdxRow])
    change s.regValue .rdx = _ at r
    rw [r]
    exact w

/-- **The reload segment.** At a selected `0x402d7e` the key slot holds what the reload CALL's
source held at the CALL. -/
theorem key_from_reload (retAligned : Receive.Pid1RetAlignedOwn)
    (liveFrames : Coverage.Pid1LiveFramesOwn) {h x w} (inv : Invariant installed h x w)
    (sel : Control.selected x) (pc : x.RIP = 0x402d7e) :
    ∃ pre call tail c, h = pre ++ call :: tail ∧ Invariant installed pre call.before c ∧
      Control.selected call.before ∧ call.before.RIP = 0x402d35 ∧
      ∀ j : Fin 65, ∀ v, Control.gateByte call.before (0x447b50+j.val) = some v →
        Control.gateByte x (0x447ac8+j.val) = some v := by
  have n : x.RIP.toNat = 0x402d7e := by rw [pc]; rfl
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, _, bytes, _⟩ :=
    tail_holds inv (ctxOf x) (here_of sel) ⟨_, List.mem_singleton_self _,
      by show 0x402d3b ≤ x.RIP.toNat; omega, by show x.RIP.toNat ≤ 0x402d7e; omega, List.nil_prefix⟩
  rcases anch with ⟨_, p, pmem, lo, hi, chain⟩ | ⟨p, pmem, _⟩
  · simp only [tailRow, List.mem_singleton] at pmem
    subst pmem
    have ip : e0.before.RIP = 0x40681e := pc_of_at rfl rfl lo hi
    obtain ⟨pre, call, body, c, split, invC, selC, callPC, copy⟩ :=
      memcpy_leg retAligned liveFrames .reload (.inr (.inr (.inr rfl))) inv0 sel0 ip dec
        (anchor_step inv eq dec) chain
    obtain ⟨si, di, dx⟩ := reload_args invC selC callPC
    refine ⟨pre, call, body ++ e0 :: rest, c, by rw [eq, split]; simp, invC, selC, callPC, ?_⟩
    intro j v read
    have moved := copy si di dx j v read
    have kept := bytes (0x447ac8 + j.val) ⟨_, List.mem_singleton_self _, by omega,
      by have := j.isLt; show 0x447ac8 + j.val < 0x447b09; omega⟩
    exact kept.trans moved
  · simp [tailRow] at pmem

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
