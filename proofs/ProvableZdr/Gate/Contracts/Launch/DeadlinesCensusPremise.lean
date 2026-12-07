import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.Contracts.CallSetup.LiveFrames
import ProvableZdr.Gate.Contracts.CallSetup.RetStep
import ProvableZdr.Gate.Contracts.CallSetup.ReverseCensus
import ProvableZdr.Gate.Contracts.CallSetup.MeasuredAdjacency
import ProvableZdr.Gate.Contracts.CallSetup.BlockSites
import ProvableZdr.Gate.Contracts.CallSetup.ContinuationCut
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepRbx

/-! # Upstream PID-1 premises for the `.deadlines` entry invariant

Phrases the `.deadlines` entry proof (`DeadlinesEntry.lean`) against the exact upstream PID-1
statements:

* `Pid1LiveFramesOwn` — verbatim `Coverage.Pid1LiveFramesOwn`
  (`Contracts/Coverage/LiveFramesOwn.lean`)
* `Pid1RetAlignedOwn` — verbatim `Receive.Pid1RetAlignedOwn`
  (`Contracts/Receive/ReqEndPrelude.lean`)
* `Pid1RunCensus` — verbatim `Pid1Phase.Pid1RunCensus` (`Proof/Machine/Pid1Phase.lean`)
* `Pid1ReplyFrame`, `Pid1ResumeFrame` — exact types of `Pid1Phase.reply` / `Pid1Phase.resume`

In addition, `Pid1NoNonRetToPrepCont` isolates the one tiny strengthening beyond `Pid1RunCensus`
that the `.deadlines` forward invariant needs: `Pid1Phase.StaticSuccessor` includes the 5th
disjunct `CallSetup.savedContinuation u.RIP.toNat = true`, which holds at every one of the 7
post-CALL return PCs in `prepContPCs`. Dropping that unused 5th disjunct (`StrictStaticSuccessor`)
immediately implies `Pid1NoNonRetToPrepCont` (`pid1NoNonRetToPrepCont_of_strict`). -/

namespace ProvableZdr.Gate.Proof.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86Proofs CallSetup

/-! ## Verbatim external statements -/

/-- Own-history live return slots (exact `Coverage.Pid1LiveFramesOwn`). -/
def Pid1LiveFramesOwn : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → LiveFrames h s

/-- Own-history gate-RET stack alignment (exact `Receive.Pid1RetAlignedOwn`, from the census). -/
def Pid1RetAlignedOwn : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s →
    0x400000 ≤ s.RIP.toNat → s.RIP.toNat < 0x407000 →
    Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 →
    ∃ f tail, callStack h = f :: tail ∧ stackPtr s = f.slot

/-- Exact type of `Pid1Phase.reply`. -/
def Pid1ReplyFrame : Prop :=
  ∀ {h s w u es answers}, Invariant installed h s w → MachineInv s →
    Engine.step P s (.reply answers) = .next u es → Coverage.CtxFrame s u

/-- Exact type of `Pid1Phase.resume`. -/
def Pid1ResumeFrame : Prop :=
  ∀ {h s w u es tid answers}, Invariant installed h s w → MachineInv s →
    Engine.step P s (.resume tid answers) = .next u es → Coverage.CtxFrame s u

/-- Verbatim `Pid1Phase.StaticSuccessor` (`Proof/Machine/Pid1Phase.lean`, from the census). -/
def StaticSuccessor (s u : KernelState) : Prop :=
  CallSetup.previousStart u.RIP.toNat = some s.RIP.toNat ∨
  (0x400000 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x407000 ∧
    CallSetup.relativeBranchAt s.RIP.toNat = some u.RIP) ∨
  u.RIP.toNat ∈ ReleasePC.repeatString ∨ u.RIP.toNat ∈ CallSetup.indirectTargets ∨
  CallSetup.savedContinuation u.RIP.toNat = true

/-- Verbatim `Pid1Phase.RetSuccessor` (`Proof/Machine/Pid1Phase.lean`, from the census). -/
def RetSuccessor (s : KernelState) : Prop :=
  0x400000 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x407000 ∧
  Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3

/-- Verbatim `Pid1Phase.RunRow` (`Proof/Machine/Pid1Phase.lean`, from the census). -/
structure RunRow (s u : KernelState) : Prop where
  task : u.external.task? pid1 = s.external.task? pid1
  current : u.external.current = s.external.current
  df : s.RFLAGS.DF = 0 → u.RFLAGS.DF = 0

/-- Verbatim `Pid1Phase.Pid1Run` (`Proof/Machine/Pid1Phase.lean`, from the census). -/
inductive Pid1Run (h : List Edge) (s u : KernelState) : Prop where
  | ordinary (row : RunRow s u)
      (next : Control.LiveCrypto h s ∨ StaticSuccessor s u ∨ RetSuccessor s)
  | syscall (task : Task) (entry : SyscallEntry) (found : u.external.task? pid1 = some task)
      (phase : task.phase = .syscall entry) (issued : Pid1Phase.Issued s entry)

/-- Verbatim `Pid1Phase.Pid1RunCensus` (`Proof/Machine/Pid1Phase.lean`, from the census). -/
def Pid1RunCensus : Prop :=
  ∀ {h : List Edge} {s u : KernelState} {w : Cursor} {es : List Event} {inputs : StepInputs},
    Invariant installed h s w → MachineInv s → Control.selected s →
    Engine.step P s (.run inputs) = .next u es → Pid1Run h s u

/-! ## Minimal non-RET continuation exclusion for `prepContPCs` -/

/-- The 7 CALL sites inside `prepPCs` whose return addresses are `prepContPCs`. -/
def prepCallPCs : List Nat :=
  [0x402bfc, 0x402c16, 0x402c2e, 0x402c3f, 0x402c62, 0x403379, 0x403409]

/-- Minimal strengthening beyond `Pid1RunCensus`: a non-RET, non-crypto PID-1 instruction outside
`prepCallPCs` cannot jump directly to one of the 7 post-CALL continuations in `prepContPCs`. -/
def Pid1NoNonRetToPrepCont : Prop :=
  ∀ {h : List Edge} {s u : KernelState} {w : Cursor} {es : List Event} {inputs : StepInputs},
    Invariant installed h s w → MachineInv s → Control.selected s →
    Engine.step P s (.run inputs) = .next u es →
    s.RIP.toNat ∉ prepCallPCs → ¬ RetSuccessor s → ¬ Control.LiveCrypto h s →
    Control.selected u → u.RIP.toNat ∉ prepContPCs

end ProvableZdr.Gate.Proof.Launch
