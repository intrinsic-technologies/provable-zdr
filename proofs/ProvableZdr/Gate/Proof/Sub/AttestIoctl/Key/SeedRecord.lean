import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.SeedStatements

/-! # `PairAtRecord`: the intoRecord CALL before the record CALL

At the record CALL `0x401c08` the bytes `[0x447bb0, 0x447c11)` are the ones memcpy's RET into
`0x401bf3` left (`intoRetRow`: the three setup instructions `0x401bf3 .. 0x401c00` store nothing).
That RET's top frame comes from the intoRecord CALL `0x401bed`, and `memcpy_leg_origin` gives each
byte of the RET state by its origin at that CALL: the destination `[0x447bd0, 0x447c11)` from the
key slot `[0x447ac8, 0x447b09)`, the seed copy `[0x447bb0, 0x447bd0)` from itself. The CALL's
arguments come from `0x401bdd` (`edx = 0x41`), `0x401be2` (`rdi = rsp+0x200`) and `0x401bea`
(`rsi = r12`, the key slot by `R12AtCopies`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Sub.Kept
open Pid1Entries.Phase
open ProvableZdr.Gate.Contracts.Wire

/-! ### The rows -/

def intoRetRow : Row where
  anchors := [Span.at 0x40681e [0x401bed]]
  live := [⟨0x401bf3, 0x401c08, []⟩]
  bytes := [(0x447bb0, 0x447c11)]

def irRdxRow : Row where
  anchors := [Span.at 0x401bdd]
  live := [⟨0x401be2, 0x401bed, []⟩]
  regs := [.rdx]

def irRdiRow : Row where
  anchors := [Span.at 0x401be2]
  live := [⟨0x401bea, 0x401bed, []⟩]
  regs := [.rdi]

def irRsiRow : Row where
  anchors := [Span.at 0x401bea]
  live := [⟨0x401bed, 0x401bed, []⟩]
  regs := [.rsi]

set_option maxRecDepth 65536

theorem intoRet_l0 : liveOK intoRetRow ⟨0x401bf3, 0x401c08, []⟩ = true := by decide +kernel
theorem intoRet_a0 : anchorOK (Span.at 0x40681e [0x401bed]) = true := by decide +kernel
theorem irRdx_l0 : liveOK irRdxRow ⟨0x401be2, 0x401bed, []⟩ = true := by decide +kernel
theorem irRdx_a0 : anchorOK (Span.at 0x401bdd) = true := by decide +kernel
theorem irRdi_l0 : liveOK irRdiRow ⟨0x401bea, 0x401bed, []⟩ = true := by decide +kernel
theorem irRdi_a0 : anchorOK (Span.at 0x401be2) = true := by decide +kernel
theorem irRsi_l0 : liveOK irRsiRow ⟨0x401bed, 0x401bed, []⟩ = true := by decide +kernel
theorem irRsi_a0 : anchorOK (Span.at 0x401bea) = true := by decide +kernel

theorem intoRet_closed : intoRetRow.closed = true :=
  closed_one rfl rfl (by decide) intoRet_l0 intoRet_a0
theorem irRdx_closed : irRdxRow.closed = true := closed_one rfl rfl (by decide) irRdx_l0 irRdx_a0
theorem irRdi_closed : irRdiRow.closed = true := closed_one rfl rfl (by decide) irRdi_l0 irRdi_a0
theorem irRsi_closed : irRsiRow.closed = true := closed_one rfl rfl (by decide) irRsi_l0 irRsi_a0

theorem intoRet_holds {h s w} (inv : Invariant installed h s w) : intoRetRow.Holds h s :=
  Row.holds intoRetRow intoRet_closed (fun _ mem => by simp [intoRetRow] at mem)
    (fun p mem => by
      simp only [intoRetRow, List.mem_singleton] at mem
      subst mem
      exact calls_quiet (by decide +kernel) (by decide +kernel))
    (fun _ mem => by simp [intoRetRow] at mem) inv

theorem irRdx_holds {h s w} (inv : Invariant installed h s w) : irRdxRow.Holds h s :=
  Row.holds_regs irRdxRow irRdx_closed (fun _ mem => by simp [irRdxRow] at mem) rfl
    (fun _ mem => by simp [irRdxRow] at mem) inv
theorem irRdi_holds {h s w} (inv : Invariant installed h s w) : irRdiRow.Holds h s :=
  Row.holds_regs irRdiRow irRdi_closed (fun _ mem => by simp [irRdiRow] at mem) rfl
    (fun _ mem => by simp [irRdiRow] at mem) inv
theorem irRsi_holds {h s w} (inv : Invariant installed h s w) : irRsiRow.Holds h s :=
  Row.holds_regs irRsiRow irRsi_closed (fun _ mem => by simp [irRsiRow] at mem) rfl
    (fun _ mem => by simp [irRsiRow] at mem) inv

/-! ### The intoRecord CALL's arguments -/

theorem intoRecord_args (r12 : R12AtCopies) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x401bed) :
    s.regValue .rsi = 0x447ac8 ∧ s.regValue .rdi = 0x447bd0 ∧ s.regValue .rdx = 0x41 := by
  have n : s.RIP.toNat = 0x401bed := by rw [pc]; rfl
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
      irRsi_holds inv (ctxOf s) (here_of sel) ⟨_, List.mem_singleton_self _,
        by show 0x401bed ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x401bed; omega, List.nil_prefix⟩
    have ip := at_anchor (r := irRsiRow) rfl rfl anch
    have w := (Census.F4011a0P02.row401bea.step inv0.endpoint.refined.machine sel0 ip
      (anchor_step inv eq dec)).1.writes
    have r := regs .rsi (by simp [irRsiRow])
    change s.regValue .rsi = _ at r
    rw [r]
    change e0.after.regValue .rsi = e0.before.regValue .r12 at w
    rw [w]
    exact r12 inv0 sel0 (.inr ip)
  · obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
      irRdi_holds inv (ctxOf s) (here_of sel) ⟨_, List.mem_singleton_self _,
        by show 0x401bea ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x401bed; omega, List.nil_prefix⟩
    have ip := at_anchor (r := irRdiRow) rfl rfl anch
    have w := (Census.F4011a0P02.row401be2.step inv0.endpoint.refined.machine sel0 ip
      (anchor_step inv eq dec)).1.writes
    have sp := rsp_body inv0 sel0 (by rw [ip]; decide) (by rw [ip]; decide)
    have r := regs .rdi (by simp [irRdiRow])
    change s.regValue .rdi = _ at r
    rw [r]
    change e0.after.regValue .rdi = e0.before.regValue .rsp + 0x200 at w
    rw [w, sp]
    rfl
  · obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
      irRdx_holds inv (ctxOf s) (here_of sel) ⟨_, List.mem_singleton_self _,
        by show 0x401be2 ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x401bed; omega, List.nil_prefix⟩
    have ip := at_anchor (r := irRdxRow) rfl rfl anch
    have w := (Census.F4011a0P02.row401bdd.step inv0.endpoint.refined.machine sel0 ip
      (anchor_step inv eq dec)).1.writes
    have r := regs .rdx (by simp [irRdxRow])
    change s.regValue .rdx = _ at r
    rw [r]
    exact w

/-! ### `PairAtRecord` -/

/-- **`PairAtRecord`.** At a selected record CALL `0x401c08`: the intoRecord CALL before it, whose
key slot became `[0x447bd0, 0x447c11)` and whose seed copy `[0x447bb0, 0x447bd0)` is kept. -/
theorem pairAtRecord (retAligned : Receive.Pid1RetAlignedOwn)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (r12 : R12AtCopies) : PairAtRecord := by
  intro h c w inv sel pc
  have n : c.RIP.toNat = 0x401c08 := by rw [pc]; rfl
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, _, bytes, _⟩ :=
    intoRet_holds inv (ctxOf c) (here_of sel) ⟨_, List.mem_singleton_self _,
      by show 0x401bf3 ≤ c.RIP.toNat; omega, by show c.RIP.toNat ≤ 0x401c08; omega, List.nil_prefix⟩
  rcases anch with ⟨_, p, pmem, lo, hi, chain⟩ | ⟨p, pmem, _⟩
  · simp only [intoRetRow, List.mem_singleton] at pmem
    subst pmem
    have ip : e0.before.RIP = 0x40681e := pc_of_at rfl rfl lo hi
    obtain ⟨pre, call, body, c', split, invC, selC, callPC, copy⟩ :=
      memcpy_leg_origin retAligned liveFrames .intoRecord (.inr (.inl rfl)) inv0 sel0 ip dec
        (anchor_step inv eq dec) chain
    obtain ⟨si, di, dx⟩ := intoRecord_args r12 invC selC callPC
    have moved := copy si di dx
    obtain ⟨o1, -, o3⟩ := seed_origins
    refine ⟨pre, call, body ++ e0 :: rest, c', by rw [eq, split]; simp, invC, selC, callPC, ?_, ?_⟩
    · intro j v read
      have kept := bytes (0x447bd0 + j.val) ⟨_, List.mem_singleton_self _, by omega,
        by have := j.isLt; show 0x447bd0 + j.val < 0x447c11; omega⟩
      rw [kept]
      exact moved _ v (by rw [o3 j]; omega) (by rw [o3 j]; exact read)
    · intro j v read
      have kept := bytes (0x447bb0 + j.val) ⟨_, List.mem_singleton_self _, by omega,
        by have := j.isLt; show 0x447bb0 + j.val < 0x447c11; omega⟩
      rw [kept]
      exact moved _ v (by rw [o1 j]; omega) (by rw [o1 j]; exact read)
  · simp [intoRetRow] at pmem

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
