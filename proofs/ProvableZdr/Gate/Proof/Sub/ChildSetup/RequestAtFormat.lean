import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Machine.EngineReadRequest
import ProvableZdr.Gate.Contracts.Receive.ReadFrameSyscall
import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderedFields
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Unique
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Launch
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Kept

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser

/-- At the first field-length load, the receive buffer holds the authenticated
plaintext of the same active attempt observed at a later cut of this execution. -/
theorem reqAtFormatEntry {h s w tail u v i req weights}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (selected : Control.selected s) (pc : s.RIP = 0x402c68)
    (active : (monAt installed h).active = some i)
    (later : Invariant installed (h ++ tail) u v)
    (stillActive : (monAt installed (h ++ tail)).active = some i)
    (request : ChildFds.ForkRequest (h ++ tail) i req weights) :
    bytesAt s 0x4510c8 req := by
  obtain ⟨h1, e, rest, _, split, inv1, src1, sel1, pc1, active1, kept⟩ :=
    ReqAtFormat.keptSinceLaunch inv src selected pc active
  obtain ⟨plain, weights', birth, bytes⟩ := ReqAtFormat.plainAtLaunch inv1 src1 sel1 pc1 active1
  have carried : ChildFds.ForkRequest (h ++ tail) i plain weights' := by
    have extended := ReqAtFormat.forkRequest_append birth (e :: rest ++ tail)
    rw [split]
    simpa only [List.append_assoc, List.cons_append] using extended
  obtain rfl := ReqAtFormat.forkRequest_unique request carried
  have size := forkRequestSize request
  exact Receive.bytesAt_of_gateByte_eq bytes (by omega) (fun j lt => kept _ (by omega) (by omega))

end ProvableZdr.Gate.Proof.Sub.ChildSetup
