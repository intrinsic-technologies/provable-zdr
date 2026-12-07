import ProvableZdr.Gate.Proof.Machine.Extra.Session
import ProvableZdr.Gate.Proof.Sub.Kept.Row

/-! # `Extra.ReadFrameEntry`: inputs and premises

`Extra.ReadFrameEntry h s` asks, at a selected PID 1 at `0x400b56` (boot ingress) or `0x401146`
(the record loop's `jmp 400b5d`), for: `rbx = rsp + 8`, the low word of `r15` naming a live
`SessionFd`, the empty header cursor at `rsp + 8` and `Extra.SessionConnected h`.

This module stays below `Machine/Extra.lean` (which consumes the result in
`readFrameEntry_of_source`): it imports neither `Machine.Extra` nor `Machine.Invariant`. The
record facts are taken as the bundle `ReadSrc` at the source and at every earlier edge
(`ReadPast`); `Machine/Extra.lean` builds both from `src : SourceFacts h s`.

`RSP` is the fixed word `0x44bfa0` at every PC of `gate_main`'s body (`Sub.Pid1Stack.rspRange`),
so `rbx = rsp + 8` is `rbx = 0x44bfa8`.

Three facts at `0x401146` have no supplier below `Invariant` (each needs the kernel writes and
crypto outputs of the whole record loop, including `gate_phase`, to miss one byte interval, which
only the `CallMisses` providers above `Invariant` give). They are stated as named premises:
* `RbxAtBack`: `rbx` survives `gate_phase` (its `push rbx` slot `[0x447fc8, 0x447fd0)` is not in
  `Extra.ProtByte`);
* `ConfigFdAtBack`: `CONFIG+8` (`0x44e010`) still holds the live session descriptor stored at
  `0x400ae2`;
* `FrameBoundaryAtBack`: the monitor has no pending session bytes when the loop jumps back. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup X86Proofs

/-- The record facts `readFrameEntry` reads at one source. From `src : SourceFacts h s`:
`⟨⟨src.machine, src.extra.prefixData src.machine, src.extra.noKvmDevice, src.extra.liveFrames,
src.extra.stack, src.extra.stop, src.extra.pid1Frames, src.extra.pid1Frames.2.2.2.2⟩,
src.extra.transfers, src.extra.session⟩`. -/
structure ReadSrc (h : List Edge) (s : KernelState) : Prop where
  parts : Sub.Kept.Parts h s
  transfers : PriorTransfers h
  session : Extra.HeaderPrep h s

/-- `ReadSrc` at the source of every earlier edge (from `src.past`). -/
abbrev ReadPast (h : List Edge) : Prop :=
  ∀ {pre x tail}, h = pre ++ x :: tail → ReadSrc pre x.before

/-- A fact at every selected PID-1 state at `pc`, from the invariant and the record bundle. -/
def AtPC (pc : Nat) (goal : List Edge → KernelState → Prop) : Prop :=
  ∀ {h s w}, Invariant installed h s w → ReadSrc h s → ReadPast h →
    Control.selected s → s.RIP.toNat = pc → goal h s

/-! ## Premises at the record loop's jump -/

/-! ## Premises at the boot ingress `0x400b56`

Each premise depends on PID 1's boot sequence (the two `boot::connect` calls and
`boot::heartbeat`, with their kernel walks) and is discharged from the boot ledger
(`Boot.BootLedger`, `Sub/Port/BootLedger/Defs.lean`, an `InvariantExtra` component non-vacuous at
`0x400b56`). -/

/-- Boot-ingress premise: at `0x400b56`, `rbx` holds `rsp + 8 = 0x44bfa8` (set at `0x400a32`,
preserved across `boot::connect` and `boot::heartbeat`). -/
def BootRbx : Prop :=
  AtPC 0x400b56 fun _ s => (s.regValue .rbx).toNat = 0x44bfa8

end ProvableZdr.Gate.Proof.KfSigkill
