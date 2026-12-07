import ProvableZdr.Llama2c.RunState.Machine.BackSlot
import ProvableZdr.Llama2c.Main.BuildTransformer.Expiry

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Composition.Concrete Mallocng Musl.Stdio
open Llama2c.Main Constructor

private theorem backSlotExpired {l finish J t file timer st} (dl tm)
    (h : BuildTokenizerSampler.TransformerBackSlot l finish J t) (found : t.external.openFiles.openFiles.get? file = some timer)
    (target : timer.target = .timerfd st) :
    BuildTokenizerSampler.TransformerBackSlot l finish J {t with external := expiredKernel t.external file st dl tm} := by
  have files : CheckpointFiles l J t (reg t .rsp) := ⟨h.path,h.modelFd,h.freeFd,h.unmapped,h.zero⟩
  have after_ := CallLegs.checkpointFilesAfterExpiry dl tm files found target
  have locals := CallLegs.localsAfterExpiry h.toMainLocals.toMainLocalsMem file st dl tm
  have b := h.built
  have built : Cleanup.Transformer l J {t with external := expiredKernel t.external file st dl tm} (reg t .rsp) :=
    ⟨b.object,b.owns,b.distinct,b.classifier,b.fd,after_.modelFd,b.length,b.mapping⟩
  have compute : TransformerCompute J (expiredKernel t.external file st dl tm) (reg t .rsp) :=
    h.compute.of_space_backing rfl rfl
  exact ⟨⟨locals,h.steps,h.seed,h.options,h.transformer⟩,built,h.prior,h.frontBound,after_.path,after_.modelFd,
    after_.freeFd,after_.unmapped,after_.zero,h.control,compute⟩

theorem backSlotAfterExpiries {l finish J a b} (t : KernelState) (history : TimersExpired a b)
    (h : BuildTokenizerSampler.TransformerBackSlot l finish J {t with external := a}) :
    BuildTokenizerSampler.TransformerBackSlot l finish J {t with external := b} := by
  induction history with
  | refl => exact h
  | expire time found target armed rest ih => exact ih (backSlotExpired _ time h found target)

end ProvableZdr.Llama2c.RunState.Machine
