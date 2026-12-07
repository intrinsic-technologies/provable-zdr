import ProvableZdr.Llama2c.Parts.Checkpoint.FseekObligations

namespace ProvableZdr.Llama2c.Parts.Checkpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Composition.CallLegs Img Musl.Stdio Musl.Stdio.Interior
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointClosure Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.ReadCheckpoint.CheckpointSeekReply Llama2c.ReadCheckpoint.CheckpointCallTrace

open Basic
open Mallocng.ScratchDepth.Interior (running_relation)
set_option maxRecDepth 24000

/-- The reader chain supplies the entry frame and call witnesses. -/
theorem checkpointFtellObligations {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.checkpointFtellObligationsType l := by
  intro ds0 H0 fp H a v ds x t outer frame pre file args regs noLock entry
  have stack : word v 4 = reg x.machine .rsp := by
    have enter := entry.enter
    have run := entry.running
    rw [Thread.enterFn_of_func Ftell.Public.lookup] at enter
    cases enter
    exact congrArg (Value.get 64) ((running_relation entry.agrees run).boundary.at_knows 4 4
      (by change (4, 4) ∈ entryMap (Fn.ftell.live 0); decide +kernel)).2
  obtain ⟨_, _, one, _, _⟩ := entry.kernel.staged
  have walk := ftellWalked (entry := ds) pre entry.kernel.quiet.current entry.kernel.noKvm
    entry.enter entry.agrees entry.running entry.only (ReaderSeek.stackFloor frame regs stack)
    entry.kernel.socketAbsent one.zombies
  have pin : word v 7 = fp := by rw [← args]; exact file
  obtain ⟨lock, apart⟩ := ReaderSeek.readerLock frame regs
  apply ReaderSeek.seekObligations walk frame.outside
    (noLock (f := "ftell") (by decide) pin lock apart entry (.ftell args pre)) (fun _ _ h => h)
  intro o rs r post mem
  obtain ⟨nominal, original, _⟩ := post
  exact ftellReplyClass original mem

end ProvableZdr.Llama2c.Parts.Checkpoint
