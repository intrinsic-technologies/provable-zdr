import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Proof.Invariant

/-! # Shared BSS FD-slot preservation premise for `ForkHistory`

Defines `BssFdAddress`, `bssFdWriterPCs`, and `BssFdSlotsStep`: single-step preservation of the
29 fixed BSS control/descriptor bytes (`ACTIVE` at `0x44e001`, `SESSION.pipes[0..5]` at
`[0x451080, 0x451098)`, and `SESSION.model_fd` at `[0x5510dc, 0x5510e0)`) across every accepted
step that is neither one of the 16 owning gate writer instructions nor a PID-1 `pipe2` (293) reply.

Kept minimal (imports only `Proof.Machine.Defs` and `Proof.Invariant`) so callers can import
and discharge `BssFdSlotsStep` alongside `Coverage.LiveFramesStep` and `Census.PhaseR12SlotStep`
without pulling in `Census`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser

/-- The 29 BSS bytes holding PID 1's `ACTIVE` flag and tracked descriptor words:
`ACTIVE` (`0x44e001`), `SESSION.pipes[0..5]` (`[0x451080, 0x451098)`), and
`SESSION.model_fd` (`[0x5510dc, 0x5510e0)`). -/
def BssFdAddress (a : Nat) : Prop :=
  a = 0x44e001 ∨ (0x451080 ≤ a ∧ a < 0x451098) ∨ (0x5510dc ≤ a ∧ a < 0x5510e0)

/-- The 16 gate instructions that write to `ACTIVE` (`0x44e001`), `SESSION.pipes[0..5]`
(`[0x451080, 0x451098)`), or `SESSION.model_fd` (`[0x5510dc, 0x5510e0)`):
* `0x4000a7`: terminal `gate_stop` BSS scrub (`rep stosb`);
* `0x400487`, `0x403a1a`, `0x400699`, `0x4006e8`: `Request::cleanup`, inlined overflow cleanup,
  and `gate_cleanup` clearing pipe/model slots to `-1`;
* `0x400b20`, `0x400b2a`, `0x400b35`, `0x400b40`, `0x400b56`: `gate_main` boot initialization of
  `model_fd`, `pipes[0..5]` to `-1`, and `ACTIVE` to `1`;
* `0x400ff3`, `0x40329e`: `LOAD` storing `model_fd` and `WEIGHTS` clearing `model_fd` to `-1`;
* `0x4033f6`, `0x4037ca`, `0x4037ee`, `0x403812`: request prep and post-fork parent clears of
  `pipes[1]`, `pipes[0]`, `pipes[3]`, `pipes[5]` to `-1`. -/
def bssFdWriterPCs : List (BitVec 64) :=
  [0x4000a7, 0x400487, 0x400699, 0x4006e8, 0x400b20, 0x400b2a, 0x400b35, 0x400b40,
   0x400b56, 0x400ff3, 0x40329e, 0x4033f6, 0x4037ca, 0x4037ee, 0x403812, 0x403a1a]

/-- Single-step byte preservation for `ACTIVE` and the 7 BSS FD words (`BssFdAddress`), the
fixed-address analogue of `Census.PhaseR12SlotStep`. Every accepted step
that is neither a selected PID-1 instruction in `bssFdWriterPCs` nor a PID-1 `pipe2` (293) reply
preserves every byte of `ACTIVE`, `SESSION.pipes[0..5]`, and `SESSION.model_fd`. -/
def BssFdSlotsStep : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
    Engine.step P s d = .next u es →
    (∀ i, d = .run i → Control.selected s → s.RIP ∉ bssFdWriterPCs) →
    (∀ answers call, d = .reply answers → s.external.pendingSyscall? pid1 = some call →
      Engine.syscallNumber call.entry.context ≠ 293) →
    ∀ a, BssFdAddress a → Control.gateByte u a = Control.gateByte s a

end ProvableZdr.Gate.Proof
