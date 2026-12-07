import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LiveDefs
import ProvableZdr.Gate.LinuxLemmas.LoadInit

namespace ProvableZdr.Gate.Proof.Extra.OpenPipe
open Spec Spec.Gate LinuxUser LinuxUserPrelude Sub.HandlerWalks.Live

private theorem load {p exe argv envp cfg inherited choice s}
    (loaded : (Loader.loadInit p exe argv envp cfg inherited choice).toOption = some s)
    (isFresh : LinuxLemmas.Fresh inherited) :
    PipesLive s.external := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build_fresh isFresh loaded
  intro id file pipe opened
  change none = some file at opened
  contradiction

/-- Init starts with an empty open-file table. -/
theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : PipesLive s.external := by
  unfold sBoot at loaded
  cases exe : readExecutable gateElf with
  | error err => simp [exe, Except.toOption] at loaded
  | ok image =>
    simp only [exe, Except.toOption] at loaded
    exact load (p := P) (exe := image) (argv := b.arguments) (envp := b.environmentOptions)
      (choice := b.choice) (cfg := _) (inherited := _) loaded ⟨rfl, rfl, rfl⟩

end ProvableZdr.Gate.Proof.Extra.OpenPipe
