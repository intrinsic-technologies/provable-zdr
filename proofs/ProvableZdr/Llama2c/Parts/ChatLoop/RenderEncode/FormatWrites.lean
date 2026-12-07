import ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintHelpersRegion
import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Guides
import ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagnosticCheck
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites

namespace ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode
open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img
open Llama2c.Main.BuildTokenizerSampler Llama2c.Main.BuildTokenizerSampler.WriteCheck
open Llama2c.Main.Exit Llama2c.BuildTokenizer.Machine.PrintRegion Llama2c.BuildTokenizer.Machine.DiagCheck Img

private theorem filesStay {m k} (h : NativeStore m k) {a} (prior : Files a m) : Files a k := by
  induction h with
  | same => exact prior
  | write ptr val wr => exact prior.store wr
  | trans _ _ ih jh => exact jh (ih prior)

theorem guardedKeeps {n} {body : Body KernelData n} (h : Guarded body) : BodyKeeps body := by
  induction body with
  | terminate => trivial
  | letOp _ _ _ ih => exact ⟨fun args m v k ev _ prior => filesStay (h.1 args m v k ev) prior,ih h.2⟩

set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

diag_assemble_fn printf_core 572
diag_certify_fn sprintf 4
diag_certify_fn vsprintf 1
diag_certify_fn vsnprintf 6
diag_certify_fn vfprintf 27
certify_file_blocks __lockfile 15 as lockWrites
certify_file_blocks __unlockfile 8 as unlockWrites

end ProvableZdr.Llama2c.Parts.ChatLoop.RenderEncode
