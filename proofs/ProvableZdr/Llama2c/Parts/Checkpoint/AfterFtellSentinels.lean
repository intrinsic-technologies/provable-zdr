import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFseekSentinels.Window

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Img Musl.Stdio Basic Llama2c.Calls Llama2c.ReadCheckpoint
open Llama2c.ReadCheckpoint.CheckpointClosure Llama2c.ReadCheckpoint.CheckpointReadObligations
open Mallocng

/-- `ftell` keeps `ReaderSentinels`.

    Proof: as for `afterFopenSentinels`, for `ftell`. -/
theorem afterFtellSentinels {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.afterFtellSentinelsType l := by
  intro ds0 H0 fp H a v ds ds' x y t outer o rs frame sent pre file args regs entry post pre' ex atY noEntry store physical kernel
  obtain ⟨nom, raw, elapsed, _⟩ := post
  have rsp : a.caller.rsp = readerSp l ds0 - 96 := by
    change word a.caller.args 4 = _
    rw [args, regs.rsp]
  have surv := (TimerReader.ftellSurvives pre.2 raw.1).congr elapsed.memory.1 elapsed.memory.2.1
  rw [← pre.1.2, store, rsp] at surv
  obtain ⟨above, w, ha⟩ := frame.statics.window
  apply AfterFseekSentinels.carry sent
  intro d lo hi
  dsimp only
  apply surv.load (Frame.Mapped.of_readable (w.readAt (by omega) (by omega)))
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact w.apartAt (k' := 24) (by omega) (by decide) (by omega) (by omega) (by omega)

end ProvableZdr.Llama2c.Parts.Checkpoint
