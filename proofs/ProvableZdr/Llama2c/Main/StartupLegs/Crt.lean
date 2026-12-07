import ProvableZdr.Llama2c.Main.StartupLegs.CrtWalk
import ProvableZdr.Llama2c.Main.StartupLegs.TaskKernel

namespace ProvableZdr.Llama2c.Composition.Startup

open Concrete

private theorem crtHandoff (l : Launch) : Leg carry l .elf .main ∧ SiteInterval l .elf (some .main) :=
  crtOfStartup l ⟨KernelFacts.phase,KernelFacts.clearTid⟩

theorem crt (l : Launch) : Leg carry l .elf .main := (crtHandoff l).1

theorem crtSites (l : Launch) : SiteInterval l .elf (some .main) := (crtHandoff l).2

end ProvableZdr.Llama2c.Composition.Startup
