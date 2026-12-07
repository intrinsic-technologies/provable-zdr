import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFseekSentinels.Window
import ProvableZdr.Llama2c.ReadCheckpoint.MappedResult

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Img Musl.Stdio Basic Llama2c.Calls Llama2c.ReadCheckpoint
open Llama2c.ReadCheckpoint.CheckpointClosure Llama2c.ReadCheckpoint.CheckpointReadObligations
open Mallocng

/-- `__mmap` keeps `ReaderSentinels`.

    Proof: as for `afterFopenSentinels`, for `__mmap`; the new mapping does not cover the stack. -/
theorem afterMmapSentinels {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.afterMmapSentinelsType l := by
  intro ds0 H0 a v ds ds' x y t outer o rs frame sent pre args regs entry post pre' ex atY noEntry store physical kernel
  obtain ⟨nom, raw, elapsed, _⟩ := post
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, fr⟩ := raw
  have surv := fr.toSurvives.congr elapsed.memory.1 elapsed.memory.2.1
  have base : Musl.Mman.fbase a.caller.args = readerSp l ds0 - 96 - 64 := by
    unfold Musl.Mman.fbase
    rw [args, regs.rsp]
  have errno : Musl.errnoSlotOf a.caller.args a.caller.mem = 0x4180ac := by
    change memLoad a.caller.mem (word a.caller.args 53) 64 + 0x34 = _
    rw [← pre.1.2, args, regs.fs, frame.statics.tls.2]; decide
  rw [base, errno, ← pre.1.2, store] at surv
  obtain ⟨above, w, ha⟩ := frame.statics.window
  apply AfterFseekSentinels.carry sent
  intro d lo hi
  dsimp only
  apply surv.load (Frame.Mapped.of_readable (w.readAt (by omega) (by omega)))
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact w.apartAt (k' := 64) (by omega) (by decide) (by omega) (by omega) (by omega)
  obtain rfl := List.mem_singleton.mp hr
  exact AfterFseekSentinels.errnoApart frame hi (by decide)

end ProvableZdr.Llama2c.Parts.Checkpoint
