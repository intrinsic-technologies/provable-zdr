import ProvableZdr.Gate.Proof.Machine.PauseAbsorbed
import ProvableZdr.Gate.Proof.Successor
import ProvableZdr.Gate.Proof.Machine.Extra

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Away from the pause and the wipe instructions, the live parent has no scrub cut.
An earlier terminal pause would keep it in the pause loop at this very successor. -/
theorem scrub_away {h s w u i} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (after : Control.selected u) (step : Engine.step P s (.run i) = .next u [])
    (stos : u.RIP.toNat ∉ ReleasePC.stos) (pause : u.RIP.toNat ∉ ReleasePC.pauseLoop) :
    Control.ScrubProgress (h ++ [⟨s,.run i,u,[]⟩]) u := by
  have context := Control.activeContext after.1 after.2
  apply Successor.scrub_run_since inv.endpoint.refined.machine.scrub on.1
  · intro ctx found atStos
    cases Option.some.inj (context.symm.trans found)
    exact (stos atStos).elim
  · rintro ⟨ctx,found,atPause⟩
    cases Option.some.inj (context.symm.trans found)
    exact (pause atPause).elim
  · intro seen _
    have frozen : Absorbed s := seen.elim Absorbed.of_atPause (pause_absorbed src.prefixMachine inv)
    exact (pause ((frozen.step inv src.machine step).live after)).elim
  · rintro (⟨ctx,found,here | loop⟩ | ⟨t,entry,row,phase,_⟩)
    · cases Option.some.inj (context.symm.trans found)
      change u.RIP = 0x4000a7 at here
      exact (stos (by rw [here]; decide)).elim
    · cases Option.some.inj (context.symm.trans found)
      exact (pause loop).elim
    · have user := after.2
      rcases phase with pending | blocked
      · simp [row,pending,Task.Phase.isUser] at user
      · simp [row,blocked,Task.Phase.isUser] at user

end ProvableZdr.Gate.Proof.QuietRest.Uncovered
