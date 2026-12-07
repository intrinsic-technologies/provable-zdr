import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderLoops

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser CallSetup

/-- The two formatting loops copy the active authenticated request's
prompt fields into the write buffer, replacing NUL and LF with spaces and
appending LF after each field. The wrapper preserves that buffer until write. -/
theorem renderedInputAtWrite {h s w f input fd count i req weights}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (head : (callStack h).head? = some f) (cont : f.continuation = 0x40337e)
    (write : Launch.PendingPipeWrite input fd count s)
    (active : (monAt installed h).active = some i) (request : ChildFds.ForkRequest h i req weights) :
    s.external.currentSpace?.bind (fun sp => sp.readBytes s.external.backing 0x447bb0 count.toNat) =
      some (lines req).toList := by
  exact renderedInputAtWrite_of_formatter formatterCopies inv src head cont write active request
    @reqAtFormatEntry

end ProvableZdr.Gate.Proof.Sub.ChildSetup
