import ProvableZdr.Gate.Proof.Sub.MTruncate.RbxRows
import ProvableZdr.Gate.Proof.Sub.Kept.Engine
import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Contracts.Cleanup.History
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Census.Rows.F4011a0P18

/-! # `rbx = 0x44bfa8` at the record loop's `jmp 400b5d`

`gate_main` sets `rbx = rsp + 8 = 0x44bfa8` at `0x400a32` and keeps it around its record loop.
At the back-edge `0x401146` it still holds: by induction on the history length over
`rbxBackRow` (`RbxRows.lean`), whose anchors are
* the boot ingress `0x400b56`: the instruction assigns no register, and `rbx = 0x44bfa8` there is
  the premise `boot` (`BootRbx`, owned by the boot ledger);
* `gate_phase`'s `pop %rbx` at `0x4057eb` (`rsp = 0x447fc8`): `phaseRbxSlot` gives the word its
  `push %rbx` at `0x4011a9` saved, and that push is a live position of `rbxBackRow` one push
  earlier.

The rows hold by `Row.holds_of_regs` / `Row.holds_of_partsP` from `Sub.Kept.Parts` at the source and
at every earlier edge. The source bundle is generic (`Src`, with `parts : Src h s → Parts h s`):
`KfSigkill` instantiates it with its `ReadSrc`, so the result is its `RbxAtBack` with `BootRbx` as
`boot`. This module sits below the source record in `Machine/Extra.lean`.

One premise stays explicit, `RbxSlotPremises`: the open obligations of `phaseRbxSlot`.
* `hand`: its 101 by-hand stores keep the saved-`%rbx` word `[0x447fc8, 0x447fd0)`. They are the
  pointer stores whose provenance object is the phase frame with capacity `0x600`
  (`Census/Prov/PointerData.lean`), which reaches the word; with capacity `0x5f8` the closure check
  would cover them.
* `calls`: the kernel writes and crypto outputs of the calls PID 1 makes inside `gate_phase` miss
  the word. `Extra.ProtByte` does not cover it (it covers the return slots and the `%r12` word at
  `0x447fd0`), as for `PhaseSaveApart` of the `%r14` word. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open X86Proofs CallSetup Census WriteCensus Sub.Kept

/-! ### The push, the pop and the boot ingress -/

theorem rbx_phase_push {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP.toNat = 0x4011a9) :
    memLoad u.external (s.regValue .rsp - 8) 64 = s.regValue .rbx ∧ Control.selected u := by
  obtain ⟨effect, backing⟩ := gateStepExactBacking F4011a0P00.row4011a9
    inv.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq pc) step
  exact ⟨effect.writes.2, by exact ⟨by rw [backing]; exact sel.1, by rw [backing]; exact sel.2⟩⟩

theorem rbx_phase_pop {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP.toNat = 0x4057eb) :
    u.regValue .rbx = memLoad s.external (s.regValue .rsp) 64 :=
  (fastStepExactBacking F4011a0P18.row4057eb inv.endpoint.refined.machine sel
    (BitVec.eq_of_toNat_eq pc) step).1.writes.1

private theorem rspAt {h s} (b : Sub.Pid1Stack.Pid1RspBounds h s) (sel : Control.selected s) :
    (Sub.Pid1Stack.rspIn s.RIP.toNat).1 ≤ (s.regValue .rsp).toNat ∧
      (s.regValue .rsp).toNat ≤ (Sub.Pid1Stack.rspIn s.RIP.toNat).2 :=
  Sub.Pid1Stack.rspIn_ctx (b.visible _ (Control.activeContext sel.1 sel.2)).1

private theorem anchorStep {h s w pre e tail i} (inv : Invariant installed h s w)
    (cut : h = pre ++ e :: tail) (dec : e.decision = .run i) :
    Engine.step P e.before (.run i) = .next e.after e.events := by
  have member : e ∈ h := by simp [cut]
  simpa only [dec] using Cleanup.reached_member_step inv.reached member

/-- The boot ingress `0x400b56` (`movb $0x1, ACTIVE`) assigns no register. -/
theorem keeps400b56 : RegSpec 0x400b56 [] := regSpec_of_regsAt (by decide +kernel)

/-! ### The rows hold -/

/-- The open obligations of `phaseRbxSlot` (`RbxRows.lean`): its by-hand stores and its call
obligations. Both say that something inside `gate_phase` misses the saved-`%rbx` word. -/
structure RbxSlotPremises : Prop where
  hand : ∀ pc ∈ phaseRbxSlot.byHand, OwnStepKeeps phaseRbxSlot pc
  calls : ∀ p ∈ phaseRbxSlot.live, CallMissesP phaseRbxSlot p

variable {Src : List Edge → KernelState → Prop}

theorem rbx_holds (parts : ∀ {h s}, Src h s → Parts h s) {h s w}
    (inv : Invariant installed h s w) (src : Src h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Src pre x.before) : rbxBackRow.Holds h s :=
  Row.holds_of_regs rbxBackRow rbxBackRow_closed (fun _ mem => by simp [rbxBackRow] at mem) rfl
    (fun _ mem => by simp [rbxBackRow] at mem) inv (parts src) (fun split => parts (past split))

theorem slot_holds (parts : ∀ {h s}, Src h s → Parts h s) (slot : RbxSlotPremises) {h s w}
    (inv : Invariant installed h s w) (src : Src h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Src pre x.before) : phaseRbxSlot.Holds h s :=
  Row.holds_of_partsP phaseRbxSlot phaseRbxSlot_closed slot.hand slot.calls
    (fun _ mem => by simp [phaseRbxSlot] at mem) inv (parts src) (fun split => parts (past split))

/-- The source bundle at the earlier edges of a prefix. -/
theorem past_prefix {h h0 : List Edge} {e0 : Edge} {rest : List Edge} (eq : h = h0 ++ e0 :: rest)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Src pre x.before) :
    ∀ {pre x tail}, h0 = pre ++ x :: tail → Src pre x.before :=
  fun {pre x tail} split => past (pre := pre) (x := x) (tail := tail ++ e0 :: rest)
    (by rw [eq, split]; simp)

/-! ### The saved word -/

/-- At a live position of `phaseRbxSlot`, the saved word is `rbx` at the push `0x4011a9`, at a
strictly earlier edge, on `rbxBackRow`'s span `[0x4011a0, 0x4011a9]` under `0x400020`. -/
theorem rbx_slot_word (parts : ∀ {h s}, Src h s → Parts h s) (slot : RbxSlotPremises) {h s w}
    (inv : Invariant installed h s w) (src : Src h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Src pre x.before) (sel : Control.selected s)
    (on : ∃ p ∈ phaseRbxSlot.live, onSpan h (ThreadContext.capture s) p) :
    ∃ (h1 : List Edge) (e1 : Edge) (w1 : Cursor) (rest1 : List Edge), h = h1 ++ e1 :: rest1 ∧
      Invariant installed h1 e1.before w1 ∧ Control.selected e1.before ∧
      onSpan h1 (ThreadContext.capture e1.before) ⟨0x4011a0, 0x4011a9, [0x400020]⟩ ∧
      memLoad s.external (BitVec.ofNat 64 0x447fc8) 64 = e1.before.regValue .rbx := by
  obtain ⟨h1, e1, w1, rest1, i1, eq1, inv1, dec1, sel1, anch1, _, bytes1, _⟩ :=
    slot_holds parts slot inv src past _ (here_capture sel) on
  have src1 := past eq1
  have step1 := anchorStep inv eq1 dec1
  rcases anch1 with ⟨_, p1, pmem1, lo1, hi1, chain1⟩ | ⟨p1, pmem1, _⟩
  · simp only [phaseRbxSlot, List.mem_cons, List.mem_nil_iff, or_false] at pmem1
    subst pmem1
    have ripN : e1.before.RIP.toNat = 0x4011a9 := Nat.le_antisymm hi1 lo1
    have r1 := rspAt (parts src1).frames.2.1 sel1
    rw [ripN, show Sub.Pid1Stack.rspIn 0x4011a9 = (0x447fd0, 0x447fd0) by decide +kernel] at r1
    have rsp1 : e1.before.regValue .rsp - 8 = BitVec.ofNat 64 0x447fc8 := by
      apply BitVec.eq_of_toNat_eq
      simp only at r1
      have e8 : (e1.before.regValue .rsp).toNat = 0x447fd0 := by omega
      have k8 : (8 : BitVec 64).toNat = 8 := rfl
      rw [BitVec.toNat_sub_of_le
        (by show (8 : BitVec 64).toNat ≤ (e1.before.regValue .rsp).toNat; rw [k8, e8]; omega),
        e8, k8, BitVec.toNat_ofNat]
    obtain ⟨push, sel1'⟩ := rbx_phase_push inv1 sel1 step1 ripN
    rw [rsp1] at push
    obtain ⟨w1', inv1'⟩ := Cleanup.archived_edge_successor (eq1 ▸ inv)
    have aN : (BitVec.ofNat 64 0x447fc8).toNat = 0x447fc8 := by rw [BitVec.toNat_ofNat]
    have keep : memLoad s.external (BitVec.ofNat 64 0x447fc8) 64 =
        memLoad e1.after.external (BitVec.ofNat 64 0x447fc8) 64 :=
      Receive.memLoad_of_gateByte_eq inv1'.endpoint.refined.machine sel1'
        inv.endpoint.refined.machine sel (by omega) (by omega) (by decide)
        (fun j lt => bytes1 _ ⟨(0x447fc8, 0x447fd0), by simp [phaseRbxSlot],
          by show 0x447fc8 ≤ (BitVec.ofNat 64 0x447fc8).toNat + j; omega,
          by show (BitVec.ofNat 64 0x447fc8).toNat + j < 0x447fd0; simp at lt; omega⟩)
    refine ⟨h1, e1, w1, rest1, eq1, inv1, sel1, ⟨?_, ?_, chain1⟩, by rw [keep, push]⟩
    · show 0x4011a0 ≤ e1.before.RIP.toNat
      omega
    · show e1.before.RIP.toNat ≤ 0x4011a9
      omega
  · simp [phaseRbxSlot] at pmem1

/-! ### `rbx` at the live positions of `rbxBackRow` -/

theorem rbx_at (parts : ∀ {h s}, Src h s → Parts h s)
    (boot : ∀ {h s w}, Invariant installed h s w → Src h s →
      (∀ {pre x tail}, h = pre ++ x :: tail → Src pre x.before) → Control.selected s →
      s.RIP.toNat = 0x400b56 → (s.regValue .rbx).toNat = 0x44bfa8)
    (slot : RbxSlotPremises) :
    ∀ n {h s w}, h.length ≤ n → Invariant installed h s w → Src h s →
      (∀ {pre x tail}, h = pre ++ x :: tail → Src pre x.before) → ∀ ctx, Here s ctx →
      (∃ p ∈ rbxBackRow.live, onSpan h ctx p) → ctx.get .rbx = 0x44bfa8 := by
  intro n
  induction n with
  | zero =>
    intro h s w len inv src past ctx here on
    obtain ⟨h0, e0, w0, rest, i, eq, _⟩ := rbx_holds parts inv src past ctx here on
    subst eq
    simp at len
  | succ n ih =>
    intro h s w len inv src past ctx here on
    obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
      rbx_holds parts inv src past ctx here on
    have src0 := past eq
    have past0 : ∀ {pre x tail}, h0 = pre ++ x :: tail → Src pre x.before := past_prefix eq past
    rw [regs .rbx (by simp [rbxBackRow])]
    have step := anchorStep inv eq dec
    have len0 : h0.length ≤ n := by
      subst eq
      simp at len
      omega
    rcases anch with ⟨_, p, pmem, lo, hi, chain⟩ | ⟨p, pmem, _⟩
    · simp only [rbxBackRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
      rcases pmem with rfl | rfl
      · -- the boot ingress `0x400b56`
        have ripN : e0.before.RIP.toNat = 0x400b56 := Nat.le_antisymm hi lo
        rw [keeps400b56 inv0 sel0 ripN step .rbx (by simp)]
        exact BitVec.eq_of_toNat_eq (boot inv0 src0 past0 sel0 ripN)
      · -- `pop %rbx` at `0x4057eb`
        have ripN : e0.before.RIP.toNat = 0x4057eb := Nat.le_antisymm hi lo
        have r := rspAt (parts src0).frames.2.1 sel0
        rw [ripN, show Sub.Pid1Stack.rspIn 0x4057eb = (0x447fc8, 0x447fc8) by decide +kernel] at r
        have rsp : e0.before.regValue .rsp = BitVec.ofNat 64 0x447fc8 := by
          apply BitVec.eq_of_toNat_eq
          simp only at r
          rw [BitVec.toNat_ofNat]
          omega
        rw [rbx_phase_pop inv0 sel0 step ripN, rsp]
        obtain ⟨h1, e1, w1, rest1, eq1, inv1, sel1, on1, val⟩ :=
          rbx_slot_word parts slot inv0 src0 past0 sel0 ⟨⟨0x405734, 0x4057eb, [0x400020]⟩,
            by simp [phaseRbxSlot], by show 0x405734 ≤ e0.before.RIP.toNat; omega,
            by show e0.before.RIP.toNat ≤ 0x4057eb; omega, chain⟩
        rw [val]
        have len1 : h1.length ≤ n := by
          subst eq1
          simp at len0
          omega
        exact ih len1 inv1 (past0 eq1) (past_prefix eq1 past0) (ThreadContext.capture e1.before) (here_capture sel1)
          ⟨_, by simp [rbxBackRow], on1⟩
    · simp [rbxBackRow] at pmem

/-! ### The back-edge -/

/-- **`RbxAtBack`** (`readFrameEntry_of_source`): at the record loop's
`jmp 400b5d` (`0x401146`), `rbx` holds the header-slot pointer `rsp + 8 = 0x44bfa8`.
Premises: `boot` (the same fact at the boot ingress `0x400b56`, `BootRbx`) and
`slot` (`phaseRbxSlot`'s by-hand stores and call obligations). -/
theorem rbxAtBack_of (parts : ∀ {h s}, Src h s → Parts h s)
    (boot : ∀ {h s w}, Invariant installed h s w → Src h s →
      (∀ {pre x tail}, h = pre ++ x :: tail → Src pre x.before) → Control.selected s →
      s.RIP.toNat = 0x400b56 → (s.regValue .rbx).toNat = 0x44bfa8)
    (slot : RbxSlotPremises) :
    ∀ {h s w}, Invariant installed h s w → Src h s →
      (∀ {pre x tail}, h = pre ++ x :: tail → Src pre x.before) → Control.selected s →
      s.RIP.toNat = 0x401146 → (s.regValue .rbx).toNat = 0x44bfa8 := by
  intro h s w inv src past sel pc
  have v := rbx_at parts boot slot h.length (Nat.le_refl _) inv src past (ThreadContext.capture s) (here_capture sel)
    ⟨⟨0x400e7a, 0x401146, []⟩, by simp [rbxBackRow],
      by show 0x400e7a ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x401146; omega,
      List.nil_prefix⟩
  have g : s.regValue .rbx = (ThreadContext.capture s).get .rbx := rfl
  rw [g, v]
  rfl

end ProvableZdr.Gate.Proof.Sub.MTruncate
