import ProvableZdr.Gate.Proof.Sub.CatalogFrames.OpenPipes
import ProvableZdr.Gate.Proof.Machine.Carried

namespace ProvableZdr.Gate.Proof.Extra.OpenPipe
open Spec Spec.Gate LinuxUser Sub.HandlerWalks.Live

theorem step {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : PipesLive s.external) (accepted : Engine.step P s d = .next u es) :
    PipesLive u.external :=
  step_of_rows Sub.CatalogFrames.openPipeChangingRows inv src old accepted

theorem of_source {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    PipesLive s.external :=
  SourceFacts.carried (X := fun _ s => PipesLive s.external) (fun _ loaded => boot loaded)
    (fun before facts old accepted => step before facts old accepted) inv src

end ProvableZdr.Gate.Proof.Extra.OpenPipe
