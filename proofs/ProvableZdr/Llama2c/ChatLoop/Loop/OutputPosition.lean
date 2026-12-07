import ProvableZdr.Llama2c.ChatLoop.Public.PipePosition

namespace ProvableZdr.Llama2c.ChatLoop.Loop

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Output Public Musl.Stdio

/-- Adapt the concrete pipe-backed position admission to the callback consumed
    by `fromFirstPipeCount`.  `PositionAdmission` contains the sampled model
    output, formatter and writer returns, and the pipe-aware state transition.
    The callback receives the next `PipeState` and carries its persistent facts
    and logged reply suffix into the loop continuation. -/
theorem positionFromAdmission {K : Knows} {L : Lifting Img.image K} {α : Type}
    {a : Public.Activation} {st : Frames} {obs : KernelState → Decision → List α} {base : List α}
    {tokens : BitVec 64} {s : Compute.Greedy.Site} {pos : Nat} {fresh : Bool}
    {acc : List α} {v : Regs} {m : KernelData} {H : Mallocng.HeapState}
    {phase : Musl.Stdio.InputPhase} {pipePhase : ChatInputPhase} {epoch : KernelData}
    {user : List UInt8} {arrays : Compute.Forward.Run.Arrays} {writes : List Range}
    {B : Musl.Fmt.ScanCall → Nat} {b : Nat}
    (selected : Selected (a.loop tokens) s pos fresh v m)
    (facts : PositionAdmission (K:=K) (L:=L) (arrays:=arrays) (writes:=writes) (B:=B)
      a st obs base tokens s pos fresh acc v m a.caller.mem H phase pipePhase epoch user b)
    (logged : Logged obs base acc) (limit : pos < 512) :
    CallsSegment L a.tid obs (CallsEnd Img.image outcomes a st a.tid obs base · · K)
      (modelBudget + max 167 (facts.scanBudget + facts.printBudget + facts.flushBudget + 67) + b)
      acc ((ForwardSite.block s v m).withStack st) := by
  exact Public.position
    (cost := ⟨B, facts.scanBudget, facts.printBudget, facts.flushBudget, 0, 0⟩)
    selected facts logged limit

end ProvableZdr.Llama2c.ChatLoop.Loop
