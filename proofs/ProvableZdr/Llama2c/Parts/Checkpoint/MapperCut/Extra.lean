import ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut.Slot

namespace ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointReadObligations Img

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

theorem extra {l ds0 H0 ds s H} (f : ReaderFrame l ds0 H0 .mapped ds s)
    (sp : reg s .rsp = readerSp l ds0 - 96)
    (config : CheckpointConfigAt s (readerSp l ds0 + 104)) (slot : WeightsSlot l ds H s) :
    CutExtra .weights l ds H s := by
  have t : reg s .rsp+200 = readerSp l ds0+104 := by rw [sp]; bv_omega
  refine ⟨?_,t ▸ config,slot⟩
  have v := pushes f (.rbx,48) (by decide)
  rw [f.cut0.extra.transformer] at v
  rw [t,show reg s .rsp + 48 = readerSp l ds0 - 48 by rw [sp]; bv_omega]
  exact v

end ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut
