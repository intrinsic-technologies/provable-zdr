import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorBacked
import ProvableZdr.Gate.LinuxLemmas.LoadInit

namespace ProvableZdr.Gate.Proof.KernelFrame.AllEntriesBacked
open Spec Spec.Gate LinuxUser

private theorem load {p exe argv envp cfg boot choice s}
    (loaded : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s)
    (isFresh : LinuxLemmas.Fresh boot) :
    AllEntriesBacked s.external := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build_fresh isFresh loaded
  rintro ⟨id⟩ t got fd entry slot
  cases id with
  | zero =>
    change some _ = some t at got
    cases got
    change none = some entry at slot
    contradiction
  | succ n =>
    change none = some t at got
    contradiction

theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : AllEntriesBacked s.external := by
  unfold sBoot at loaded
  cases exe : Loader.readExecutable gateElf with
  | error err => simp [exe, Except.toOption] at loaded
  | ok image =>
    simp only [exe, Except.toOption] at loaded
    exact load (p := P) (exe := image) (argv := b.arguments) (envp := b.environmentOptions)
      (choice := b.choice) (cfg := _) (boot := _) loaded ⟨rfl, rfl, rfl⟩

end ProvableZdr.Gate.Proof.KernelFrame.AllEntriesBacked
