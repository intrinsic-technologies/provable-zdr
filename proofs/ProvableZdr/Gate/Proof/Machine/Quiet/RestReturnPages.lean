import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentIsolationClosed
import ProvableZdr.Gate.Proof.Machine.Quiet.RestReturnControl

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser

/-- The prefix's page-table bounds give allocation and uniqueness. Parent
isolation gives disjointness from every file page at the target. -/
theorem return_pages {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es) :
    Control.PrivateBacking u ∧ Control.ParentBackingDisjoint u.external := by
  have valid := (InvariantExtra.prefixRest_step inv src target step).1.bssValid
  have isolated := Sub.PhaseWindows.parentIsolation_step inv src src.extra.parentIsolation step
  exact ⟨fun sp vm => ⟨valid.allocated sp vm,valid.unique sp vm⟩,
    Sub.PhaseWindows.backingDisjoint_of_isolation isolated⟩

/-- After a PID-1 response, checking its image and the kind of each writable
mapping suffices. The prefix and isolation proofs handle the physical pages. -/
theorem machine_return_layout {h s w d u es c}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (target : MachineInv u)
    (kpc : CurrentKernelPc s) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr ≠ 34)
    (image : Control.ImageLayout (h ++ [⟨s,d,u,es⟩]) u)
    (anon : ∀ sp, u.external.space? ⟨0⟩ = some sp → ∀ a m, sp.mappingAt? a = some m →
      m.permissions.write = true → m.kind = .privateAnonymous) :
    Control.MachineControl (h ++ [⟨s,d,u,es⟩]) u := by
  obtain ⟨backing,disjoint⟩ := return_pages inv src target step
  exact machine_nonpause inv src target kpc step call pid nr image backing
    ⟨anon,fun sp vm a m pb mapped _ back => disjoint sp vm a m pb mapped back⟩

end ProvableZdr.Gate.Proof.QuietRest
