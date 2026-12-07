import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations

import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekFrame
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekHeap

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Musl.Stdio Basic Llama2c.Calls Llama2c.ReadCheckpoint
open Llama2c.ReadCheckpoint.CheckpointClosure Llama2c.ReadCheckpoint.CheckpointReadObligations

/-- `ftell` keeps `ReaderExtra`.

    Proof: The `ftell` stores are its stack window; `lseek` maps nothing. -/
theorem afterFtellExtra {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.afterFtellExtraType l := by
  intro ds0 H0 fp H a v ds ds' x y t outer o rs frame extra pre file args regs entry post pre' ex atY noEntry store physical kernel
  obtain ⟨nom, raw, elapsed, _⟩ := post
  have rsp : a.caller.rsp = readerSp l ds0 - 96 := by
    change word a.caller.args 4 = _
    rw [args, regs.rsp]
  have surv := (TimerReader.ftellSurvives pre.2 raw.1).congr elapsed.memory.1 elapsed.memory.2.1
  rw [← pre.1.2, store, rsp] at surv
  have view := ((OffsetFrame.timers elapsed).view.trans (TimerReader.tellOffset raw.1).view)
  rw [← pre.1.2, store] at view
  have path := frame.cut0.extra.modelPath
  let p := reg (atPrefix l ds0) .rdi
  have high : (readerSp l ds0 + 24 + 968).toNat ≤ p.toNat := path.2.2.2.2.1
  have top := frame.statics.top
  have limit : AddressSpace.userAddressLimit + 992 < 2^64 := by decide
  have abovePath : (readerSp l ds0).toNat ≤ p.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add] at high
    change (((readerSp l ds0).toNat + 24) % 2^64 + 968) % 2^64 ≤ p.toNat at high
    omega
  obtain ⟨above, w, _⟩ := frame.statics.window
  have load : memLoad y.machine.external p 64 = memLoad x.machine.external p 64 := by
    apply surv.load (Frame.Mapped.of_readable extra.pathRead)
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    apply w.injective.apart extra.pathRead.1 (w.readAt (k := 24) (n := 24) (by decide) (by omega)).1
    right
    change (readerSp l ds0 - 96 - BitVec.ofNat 64 24).toNat + 24 ≤ p.toNat
    rw [w.at_ (by decide)]
    have floor := frame.statics.floor
    have sp : (readerSp l ds0 - 96).toNat = (readerSp l ds0).toNat - 96 :=
      rsp_sub_toNat (k := 96) (by omega)
    rw [sp]
    omega
  refine ⟨Musl.Stdio.Exit.readableOfSpace view extra.pathRead, load.trans extra.pathLoad, ?_,
    extra.unmapped.of_view view (kernel.fileSystem.trans frame.kernel.fileSystem.symm)⟩
  rw [view]
  exact extra.pathBytes.ofLoad rfl view load

end ProvableZdr.Llama2c.Parts.Checkpoint
