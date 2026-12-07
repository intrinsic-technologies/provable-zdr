import ProvableZdr.Llama2c.Parts.Checkpoint.AtFopenExtra

namespace ProvableZdr.Llama2c.Parts.Checkpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Img Musl.Stdio Llama2c.Calls Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.FileReader
open Llama2c.ReadCheckpoint.CheckpointReadObligations

/-- A pure stretch of `read_checkpoint` keeps `ReaderExtra`.

    Proof: Every range of `W` is below `sp0 - 48` or inside `[sp0 + 104, sp0 + 392)`, while the path word is at or above `sp0 + 992` (`CheckpointSlot.modelPath` from `frame.cut0`), so `kept` and `timers` keep its load, readability and bytes (`pathBytesOfLoad`), the address space and the file system. -/
theorem ofKeptBytesExtra {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.ofKeptBytesExtraType l := by
  intro ds0 H ph ds ds' s s' k ws frame extra kept within timers _ _ _ _ _ _
  have slot : CheckpointSlot l ds0 H (atPrefix l ds0) := frame.cut0.extra
  let top := readerSp l ds0 + 24 + 968
  have win : Window (atPrefix l ds0).external top 32712 56 := slot.locals.heap.window
  have sp : readerSp l ds0 = top - 992 := by dsimp only [top]; bv_omega
  have high : top.toNat ≤ (reg (atPrefix l ds0) .rdi).toNat := slot.modelPath.2.2.2.2.1
  obtain ⟨_, w, _⟩ := frame.statics.window
  apply AtFopenExtra.keptTimers frame.cut0 extra.pathRead extra.pathLoad extra.unmapped kept timers w.injective
  intro r hr
  rcases within r hr with ⟨_, bound⟩ | ⟨_, bound⟩
  · have addr : readerSp l ds0 - 48 = top - BitVec.ofNat 64 1040 := by rw [sp]; bv_omega
    rw [addr, win.at_ (by decide : 1040 ≤ 32712)] at bound
    omega
  · have addr : readerSp l ds0 + 392 = top - BitVec.ofNat 64 600 := by rw [sp]; bv_omega
    rw [addr, win.at_ (by decide : 600 ≤ 32712)] at bound
    omega

end ProvableZdr.Llama2c.Parts.Checkpoint
