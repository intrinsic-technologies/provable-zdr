/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.VM.Launch
import ProvableZdr.Llama2c.Img.Image
import ProvableZdr.Llama2c.Img.Instrs
import ProvableZdr.Llama2c.Img.Load

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

/-- The loaded process enters the named ELF entry with its full context. -/
theorem launch_agrees {input : LinuxUser.Loader.Input} {launch : LinuxUser.Loader.Launch}
    {s : LinuxUser.KernelState} {tid : LinuxUser.Tid}
    (h : LinuxUserPrelude.LoadedWith LinuxUser.Machine.Profile.platform elfBytes input launch s tid) :
    ∃ th, Thread.enterFn image "_start"
        (LinuxUserProofs.VM.argsOf (LinuxUser.Machine.ThreadContext.capture s)) s.external [] = some th ∧
      LinuxUserProofs.VM.Agrees instrs.lifting (LinuxUserProofs.VM.launchThread image s tid (some th)) ∧
      LinuxUserProofs.VM.Running (LinuxUserProofs.VM.launchThread image s tid (some th)) tid th :=
  LinuxUserProofs.VM.Agrees.launchFileNamed instrs codeLoaded entryOf
    (Image.ofList_func namesNodup (i := 3) rfl) rfl
    (Image.ofList_blockAddr namesNodup (i := 3) rfl _) h

end ProvableZdr.Llama2c.Img
