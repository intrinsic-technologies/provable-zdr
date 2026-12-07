import ProvableZdr.Llama2c.ReadCheckpoint.Blocks
import ProvableZdr.Llama2c.MapWeights.Layout

namespace ProvableZdr.Llama2c.ReadCheckpoint

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img.Fn.read_checkpoint

/-- Execute the final reader call block through the call instruction, with the
    mapper still at instruction zero and the reader's real return frame live. -/
theorem checkpointMapperSteps (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (classifier : Readable m (word v 4 + 19) 1) (weights : Readable m (word v 4 + 8) 8)
    (room : Writable Img.image.code m (word v 4 - 8) 8) :
    ∃ (child : Call) (t : Thread KernelData),
      Thread.enterFn Img.image "memory_map_weights" child.args child.mem (frames 22 0x4020d8 s) = some t ∧
      StepsLe Img.image 64 (block 21 (b21 Img.place_read_checkpoint) v m s) t ∧
      child.rsp = word v 4 - 8 ∧ child.mem = memStore m (word v 4 - 8) (0x4020d8 : BitVec 64) ∧
      word child.args 7 = memLoad m (word v 4 + 8) 64 ∧ word child.args 6 = word v 12 ∧
      word child.args 2 = word v 0 + 256 ∧ word child.args 1 = (memLoad m (word v 4 + 19) 8).setWidth 64 := by
  obtain ⟨w, step, dest, config, mapped, shared, sp, _⟩ := weightsCall v m s classifier weights room
  let child : Call := ⟨w, memStore m (word v 4 - 8) (0x4020d8 : BitVec 64)⟩
  have entered : Thread.enterFn Img.image "memory_map_weights" child.args child.mem (frames 22 0x4020d8 s) =
      some (Llama2c.MapWeights.block 0 (Img.Fn.memory_map_weights.b0 Llama2c.MapWeights.π) child.args child.mem (frames 22 0x4020d8 s)) := by
    rw [Thread.enterFn_of_func Llama2c.MapWeights.lookup, Thread.enter_of_func Llama2c.MapWeights.lookup]
    rfl
  change _ = Thread.Outcome.ofOption (Thread.enterFn Img.image "memory_map_weights" child.args child.mem _) at step
  rw [entered] at step
  exact ⟨child, _, entered, StepsLe.blockAt lookup step (by decide : max 1 (counts 21).length ≤ 64),
    sp, rfl, dest, config, mapped, shared⟩

end ProvableZdr.Llama2c.ReadCheckpoint
