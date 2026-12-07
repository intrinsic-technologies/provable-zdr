import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkCopyAt
import ProvableZdr.Gate.Proof.Machine.Extra

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs

theorem fork_child_bytes {h s w u es answers tid args} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩)
    (child : 1 < tid.val) :
    ∀ a n, (a,n) ∈ ([(0x4479c8,8),(0x451080,4),(0x45108c,4),(0x451094,4)] : List (Nat × Nat)) →
      ∀ j < n, Extra.taskByte u tid (a+j) = Extra.taskByte s pid1 (a+j) :=
  fork_child_bytes_of_mapping inv src.machine src.extra.prefixRest.bssValid step seen child

end ProvableZdr.Gate.Proof.KernelFrame
