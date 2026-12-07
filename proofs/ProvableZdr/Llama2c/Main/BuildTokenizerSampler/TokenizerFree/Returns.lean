import ProvableZdr.Llama2c.Main.Cleanup.InnerFree
import ProvableZdr.Llama2c.BuildTokenizer.FreeCall
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.Survivors
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreeSites

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
open X86 X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.BuildTokenizer Cleanup

/-- The piece release repeats the same saved PC at each ordinal. The vocabulary
and score-table releases continue at their respective successor blocks. -/
noncomputable def innerReturn (a : BuildTokenizer.Free.Site) (outer : BuildTokenizer.Free.Frames) : InnerFreeReturn where
  pc := a.guard
  frames := a.frames outer
  returned o := Free.block (a.label+1) a.after o.values o.store outer
  pops := Free.Site.pops
  registers := fun ag run =>
    let h := Machine.callerRegistersAt a ag run
    ⟨h.1.symm,h.2⟩

/-- The tail jump to free retains main's frame. Its RET returns to main
block 29 on the outer call's stack. -/
noncomputable def sortedReturn : InnerFreeReturn where
  pc := Cut.tokenizerFreed.pc
  frames := LegPlans.Site.freeTokenizer.frames []
  returned o := LegPlans.Site.freeTokenizer.back o []
  pops := fun guard hp => LegPlans.Site.ret (hp.returns.1.trans
    (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) guard))
  registers := fun ag run =>
    let h := registers ag run
    ⟨h.1,h.2.2.2.2.1⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
