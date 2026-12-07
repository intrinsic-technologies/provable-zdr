import ProvableZdr.Gate.Contracts.CallSetup.CallStack
import ProvableZdr.Gate.Proof.Machine.PrefixExitExec
import ProvableZdr.Gate.Proof.Machine.PrefixResume

namespace ProvableZdr.Gate.Proof.Extra
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- `gate_phase`'s frame (continuation `0x400025`) is live in the history's call stack. -/
def PhaseFrameLive (h : List Edge) : Prop :=
  ∃ f ∈ callStack h, f.continuation = 0x400025

/-- The user bytes that the stack component keeps at history `h`: every live return slot and,
while `gate_phase`'s frame is live, its save area `[0x447fc8, 0x447ff8)` contains the six saved registers
`%rbx`, `%r12`, `%r13`, `%r14`, `%r15` and `%rbp`. -/
def ProtByte (h : List Edge) (a : Nat) : Prop :=
  (∃ f ∈ callStack h, ∃ j < 8, a = (f.slot + BitVec.ofNat 64 j).toNat) ∨
    (PhaseFrameLive h ∧ ∃ j < 48, a = 0x447fc8 + j)

/-- The write bounds of one saved PID-1 syscall entry: the user bytes the kernel writes when it
completes this call avoid `Q` (pointer and count read from the saved arguments). -/
def CallWriteBounds (Q : Nat → Prop) (s : KernelState) (entry : SyscallEntry) : Prop :=
  AvoidRel.SyscallWriteDisjoint Q s.external (Engine.syscallNumber entry.context)
    (Engine.syscallArguments entry.context)

/-- PID-1 kernel-write bounds, carried from issue through the saved pending state (selected or
not) and through a blocked wait, up to the reply or wake: every saved PID-1 syscall entry and
every PID-1 wait writes only outside the live slots `ProtByte h`. -/
structure Pid1CallWrites (h : List Edge) (s : KernelState) : Prop where
  pending : ∀ task entry, s.external.task? pid1 = some task → task.phase = .syscall entry →
    CallWriteBounds (ProtByte h) s entry
  blocked : ∀ task entry wait, s.external.task? pid1 = some task →
    task.phase = .blocked entry wait → PrefixResume.WaitWriteDisjoint (ProtByte h) pid1 wait

end ProvableZdr.Gate.Proof.Extra
