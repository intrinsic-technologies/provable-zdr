import ProvableZdr.Llama2c.RunState.Machine.FwriteSites
import ProvableZdr.Llama2c.RunState.Machine.FwritexSites
import ProvableZdr.Llama2c.RunState.Machine.TowriteSites
import ProvableZdr.Llama2c.Main.Exit.WriterEntrySites
import ProvableZdr.Llama2c.Main.Exit.CloseSites
import ProvableZdr.Llama2c.Main.Exit.WriterReturnSites

namespace ProvableZdr.Llama2c.RunState.Machine.MessageCorridors
open X86Proofs LinuxUser LinuxUserProofs.VM Img Llama2c.Main.Exit Trace
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

abbrev caller : List (Option ReturnSite) := [some ("main",17)]
abbrev outer := some ("malloc_run_state",23)::caller
abbrev inner := some ("fwrite",3)::outer
noncomputable abbrev setupSites := FwritexSites.sites ++ TowriteSites.sites

theorem enter : unchecked (accepts FwriteSites.sites) (.atBlock "__fwritex" 0 inner)
    22 false (.atBlock "fwrite" 0 outer) = false := by decide +kernel

theorem setup : unchecked (accepts setupSites) (.atBlock "__fwritex" 1 inner)
    38 false (.atBlock "__fwritex" 0 inner) = false := by decide +kernel

theorem prepare : unchecked (accepts WriterEntrySites.sites) (.atBlock "__stdio_write" 11 inner)
    30 false (.atBlock "__stdio_write" 0 inner) = false := by decide +kernel

noncomputable abbrev returnSites := WriterReturnSites.sites ++ CloseSites.sites ++ FwriteSites.sites

theorem returned : unchecked (accepts returnSites)
    (.atBlock "malloc_run_state" 23 caller) 57 false (.atBlock "__stdio_write" 12 inner) = false := by decide +kernel

end ProvableZdr.Llama2c.RunState.Machine.MessageCorridors
