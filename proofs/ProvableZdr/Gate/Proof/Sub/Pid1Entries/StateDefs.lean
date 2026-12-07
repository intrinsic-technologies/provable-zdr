import ProvableZdr.Gate.Proof.Sub.Kept.Row

/-! # The state byte `0x5510e0`: the single-step interface

`gate_main` dispatches on the state byte at `0x5510e0` (`SESSION + 0x1030a0`). Four instructions
of PID 1 write it:

* `0x400ff9` `movb $2` (the LOAD arm of `gate_main`);
* `0x402d77` `movb $1, 0x1030a0(%rbx)` (`gate_phase`, attest arm);
* `0x4032bb` `movb $3, 0x1030a0(%rbx)` (`gate_phase`, weights arm);
* `0x4000a7` `rep stosb` (`gate_stop`'s terminal BSS scrub, which zeroes it).

`StateStep` says every other accepted step keeps the byte: PID 1's instructions at other PCs, its
crypto calls, and every step of another task or of the kernel. It is the census fact of the byte,
the same shape as `ChildSlotStep Parts`; its proof is the census of
the store groups. The rows of `ReqState.lean` and `SendState.lean` read it along the edges
after their anchor (`StateSince.lean`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.State
open Spec Spec.Gate LinuxUser

/-- The state byte. -/
abbrev stateAddr : Nat := 0x5510e0

/-- PID 1's four stores to the state byte. -/
def writerPCs : List Nat := [0x400ff9, 0x402d77, 0x4032bb, 0x4000a7]

/-- **StateStep.** Every accepted step other than PID 1's own instruction at a writer keeps the
state byte. -/
def StateStep : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → Sub.Kept.Parts h s →
    (∀ {pre x tail}, h = pre ++ x :: tail → Sub.Kept.Parts pre x.before) →
    Engine.step P s d = .next u es →
    (∀ i, d = .run i → Control.selected s → s.RIP.toNat ∉ writerPCs) →
    Control.gateByte u stateAddr = Control.gateByte s stateAddr

/-- **WriterValues.** `gate_phase`'s two writers store 1 and 3 (`rbx` is the session pointer
there). -/
def WriterValues : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
    Engine.step P s (.run i) = .next u es →
    (s.RIP.toNat = 0x402d77 → Control.gateByte u stateAddr = some 1) ∧
    (s.RIP.toNat = 0x4032bb → Control.gateByte u stateAddr = some 3)

/-- **FailLaneRbx.** At `gate_phase`'s failure-lane clear `movq $0, 0x3058(%rbx)` (`0x4039a1`),
`rbx` is the session pointer. Stated with the engine's parts, so that it can be used inside
`StateStep`'s history induction (`FailLane.lean` proves it, `failLaneRbx_holds`). -/
def FailLaneRbx : Prop :=
  ∀ {h s w}, Invariant installed h s w → Sub.Kept.Parts h s →
    (∀ {pre x tail}, h = pre ++ x :: tail → Sub.Kept.Parts pre x.before) → Control.selected s →
    s.RIP.toNat = 0x4039a1 → s.regValue .rbx = 0x44e040

end ProvableZdr.Gate.Proof.Pid1Entries.State
