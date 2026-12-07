import ProvableZdr.Llama2c.ReadCheckpoint.OpenLiterals
import ProvableZdr.Llama2c.Musl.Stdio.FdopenRep
import ProvableZdr.Mallocng.Launch

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86Proofs LinuxUser LinuxUserProofs Musl.Stdio Mallocng

theorem OpenLiterals.of_rodata {m : KernelData} (ro : RodataAtLaunch m) (got : memLoad m 0x416fd8 64 = 0x40ef2c) :
    OpenLiterals m := by
  refine ⟨⟨ro.access _ _ (by decide) (by decide), ?_, ro.access _ _ (by decide) (by decide), ?_, ?_, ?_⟩,
    got⟩
  all_goals rw [ro.load _ _ (by decide) (by decide)]; decide +kernel

theorem OpenLiterals.atLaunch {m : KernelData} (ro : RodataAtLaunch m) (rw : LaunchImage.DataAtLaunch m) :
    OpenLiterals m := .of_rodata ro (Fdopen.launchReadPtr rw)

end ProvableZdr.Llama2c.ReadCheckpoint
