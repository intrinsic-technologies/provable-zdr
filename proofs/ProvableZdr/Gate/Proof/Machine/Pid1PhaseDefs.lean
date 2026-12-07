import ProvableZdr.Gate.Proof.Machine.Defs

/-! Dependency-neutral definitions shared by the PID-1 instruction census and phase proofs. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace Pid1Phase

structure Issued (s : KernelState) (entry : SyscallEntry) : Prop where
  site : s.RIP ∈ CallSetup.syscallPCs
  ret : entry.returnPoint.rip = BitVec.add s.RIP 2
  rax : entry.context.get .rax = s.regValue .rax
  arguments : Engine.syscallArguments entry.context =
    Engine.syscallArguments (Machine.ThreadContext.capture s)
  df : ∀ v, (entry.complete v).RFLAGS.DF = s.RFLAGS.DF

def StaticSuccessor (s u : KernelState) : Prop :=
  CallSetup.previousStart u.RIP.toNat = some s.RIP.toNat ∨
  (0x400000 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x407000 ∧
    CallSetup.relativeBranchAt s.RIP.toNat = some u.RIP) ∨
  u.RIP.toNat ∈ ReleasePC.repeatString ∨ u.RIP.toNat ∈ CallSetup.indirectTargets ∨
  CallSetup.savedContinuation u.RIP.toNat = true

def RetSuccessor (s : KernelState) : Prop :=
  0x400000 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x407000 ∧
  Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3

structure RunRow (s u : KernelState) : Prop where
  task : u.external.task? pid1 = s.external.task? pid1
  current : u.external.current = s.external.current
  df : s.RFLAGS.DF = 0 → u.RFLAGS.DF = 0

inductive Pid1Run (h : List Edge) (s u : KernelState) : Prop where
  | ordinary (row : RunRow s u)
      (next : Control.LiveCrypto h s ∨ StaticSuccessor s u ∨ RetSuccessor s)
  | syscall (task : Task) (entry : SyscallEntry) (found : u.external.task? pid1 = some task)
      (phase : task.phase = .syscall entry) (issued : Issued s entry)

def Pid1RunCensus : Prop :=
  ∀ {h : List Edge} {s u : KernelState} {w : Cursor} {es : List Event} {inputs : StepInputs},
    Invariant installed h s w → MachineInv s → Control.selected s →
    Engine.step P s (.run inputs) = .next u es → Pid1Run h s u

end Pid1Phase
end ProvableZdr.Gate.Proof
