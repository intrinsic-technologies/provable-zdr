import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Contracts

/-! # `MapMaxLeg` with the proposed statement fixes

Local copies of the `Contracts.lean` definitions with the proposed fixes:
* `ArgsF`/`Sep` (exact `o = rdi`, `d = rsi`, `pos ≤ size`; output, `Dec`, reply at or above the
  CALL's `rsp`, inside the BSS, pairwise apart). These are the same as `TstrStatement.lean`'s.
* `FrameK`: the stack window `[rsp - k, rsp)`. Head gets `0x400` (from its CALL `rsp = 0x4479a0`
  that stays inside `map_max`'s `[0x4469d0, 0x4479d0)`), `map_max` gets `0x1000`.
* `LegP`: `Leg` with the CALL's frame on top of the RET's call stack (`LegS`), with `CalleeSaved`
  moved into `R` under the arguments: `map_max` restores `rbx` from its stack slot `0x4479c0`,
  which only `head`'s `Frame` keeps, and that holds only under `head`'s arguments.
* `Leg`'s last conjunct (PID 1 selected on every edge of the body) is kept. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxDraft
open Spec Spec.Gate LinuxUser

set_option quotPrecheck false
local notation "CborHead" => privconst% ProvableZdr.Spec.Gate.Wire ProvableZdr.Spec.Gate.cborHead

/-- `[a, a + m)` and `[c, c + k)` are disjoint. -/
def Apart (a m c k : Nat) : Prop := a + m ≤ c ∨ c + k ≤ a

/-- Separation at a decoder CALL with output `[o, o + n)`. -/
def Sep (s : KernelState) (o n d b : Nat) (raw : ByteArray) : Prop :=
  (s.regValue .rsp).toNat ≤ o ∧ (s.regValue .rsp).toNat ≤ d ∧ (s.regValue .rsp).toNat ≤ b ∧
    o + n ≤ 0x554728 ∧ d + 0x20 ≤ 0x554728 ∧ b + raw.size ≤ 0x554728 ∧
    Apart o n d 0x20 ∧ Apart b raw.size o n ∧ Apart b raw.size d 0x20

/-- The arguments at the CALL, exact. -/
def ArgsF (s : KernelState) (o n d b : Nat) (raw : ByteArray) (pos : Nat) : Prop :=
  (s.regValue .rdi).toNat = o ∧ (s.regValue .rsi).toNat = d ∧ DecAt s d b raw pos ∧
    pos ≤ raw.size ∧ Sep s o n d b raw

/-- `Frame` with the stack window `[rsp - k, rsp)`. -/
def FrameK (s u : KernelState) (o n d k : Nat) : Prop :=
  ∀ a, ¬ (o ≤ a ∧ a < o + n) → ¬ (d + 0x10 ≤ a ∧ a < d + 0x18) →
    ¬ ((s.regValue .rsp).toNat - k ≤ a ∧ a < (s.regValue .rsp).toNat) →
    Control.gateByte u a = Control.gateByte s a

/-- `Leg`, with the CALL's frame on top of the RET's call stack and `CalleeSaved` left to `R`. -/
def LegP (sites rets : List Nat) (R : KernelState → KernelState → Prop) : Prop :=
  ∀ {h0 : List Edge} {e0 : Edge} {w0 : Cursor} {i} {site : Nat},
    Invariant installed h0 e0.before w0 → Control.selected e0.before →
    e0.before.RIP.toNat ∈ rets → e0.decision = .run i →
    Engine.step P e0.before (.run i) = .next e0.after e0.events →
    site ∈ sites → [site] <+: Sub.Kept.callSites h0 →
    ∃ pre call body c, h0 = pre ++ call :: body ∧
      CallSetup.callStack h0 = ⟨call, 5⟩ :: CallSetup.callStack pre ∧
      Sub.Kept.callSites h0 = site :: Sub.Kept.callSites pre ∧
      Invariant installed pre call.before c ∧ Control.selected call.before ∧
      call.before.RIP.toNat = site ∧ R call.before e0.after ∧
      ∀ y ∈ call :: body, Control.selected y.before

/-- `head`'s relation. -/
def HeadR (s u : KernelState) : Prop :=
  ∀ o d b raw pos, ArgsF s o 0x18 d b raw pos →
    CalleeSaved s u ∧ FrameK s u o 0x18 d 0x400 ∧
    ((Control.gateByte u o = some 0 ∧ ∃ m : UInt8, ∃ v p, Control.gateByte u (o + 8) = some m ∧
        wordAt u (o + 0x10) v ∧ DecAt u d b raw p ∧
        (m.toNat = 2 ∨ m.toNat = 3 ∨ m.toNat = 5 → CborHead raw pos m.toNat = some (v, p))) ∨
      Control.gateByte u o = some 1)

/-- `HeadLeg`, fixed. -/
def HeadLegP : Prop := LegP [0x406073, 0x4062bd, 0x406320] [0x405fee] HeadR

/-- `map_max`'s relation. -/
def MapMaxR (s u : KernelState) : Prop :=
  ∀ o d b raw pos, ArgsF s o 0x10 d b raw pos →
    CalleeSaved s u ∧ FrameK s u o 0x10 d 0x1000 ∧
    ((Control.gateByte u o = some 0 ∧ ∃ v p, CborHead raw pos 5 = some (v, p) ∧ v ≤ 1 ∧
        wordAt u (o + 8) v ∧ DecAt u d b raw p) ∨
      Control.gateByte u o = some 1)

/-- `MapMaxLeg`, fixed. -/
def MapMaxLegP : Prop := LegP [0x402f52, 0x402fd3] [0x4062f6, 0x406304] MapMaxR

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxDraft
