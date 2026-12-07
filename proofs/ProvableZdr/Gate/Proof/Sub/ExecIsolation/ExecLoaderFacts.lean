import ProvableZdr.Gate.Proof.Sub.ExecIsolation.LoaderChecks
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem ConfigAt.step {h s w d u es} (inv : Invariant installed h s w) (old : ConfigAt s)
    (edge : Engine.step P s d = .next u es) : ConfigAt u := by
  intro c found
  rw [KfFields.HostSettings.step inv inv.machineInv edge] at found
  exact old c found

theorem configAt {h s w} (inv : Invariant installed h s w) : ConfigAt s :=
  Invariant.inductSource (field := ConfigAt) (fun _ loaded => ConfigAt.boot loaded)
    (fun source held edge => ConfigAt.step source held edge) inv

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
