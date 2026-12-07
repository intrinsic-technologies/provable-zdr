import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderedWrite
import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderHistory
import ProvableZdr.Gate.Proof.ReceiveBuffer

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser CallSetup

/-- The data and cursor delivered by the final LF store, before the write-count increment. -/
def FormatterCopies : Prop :=
  ∀ {first s : KernelState} {req : ByteArray}, req.size = 1024 → first.RIP = 0x402c68 →
    RequestBytes first req → FormatterPath first s → s.RIP = 0x40335d →
    (s.regValue .r13).toNat + 1 = (lines req).size ∧ bytesAt s 0x447bb0 (lines req)

theorem renderedInputAtWrite_of_formatter (copies : FormatterCopies) {h s w f input fd count i req weights}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (head : (callStack h).head? = some f) (cont : f.continuation = 0x40337e)
    (write : Launch.PendingPipeWrite input fd count s)
    (active : (monAt installed h).active = some i) (request : ChildFds.ForkRequest h i req weights)
    (entryFact : type_of% @reqAtFormatEntry := by exact @reqAtFormatEntry) :
    s.external.currentSpace?.bind (fun sp => sp.readBytes s.external.backing 0x447bb0 count.toNat) =
      some (lines req).toList := by
  obtain ⟨pre,e,rest,v,cut,old,source,selected,pc,agree,n,kept⟩ :=
    renderedWriteAttemptOrigin inv src head cont write
  obtain ⟨first,entry,bytes,trace⟩ := authenticatedFormatterPath (suffix := e :: rest) old source selected pc
    (agree ▸ active) (cut ▸ inv) (cut ▸ active) (cut ▸ request) entryFact
  obtain ⟨length,stored⟩ := copies (forkRequestSize request) entry bytes trace pc
  have size := n.trans length
  obtain ⟨c,_⟩ := write.call
  have found : s.external.task? pid1 = some c.task := Option.get_mem c.present
  apply renderedInputAtWrite_of_bytes inv write size
  apply Receive.bytesAt_of_gateByte inv.endpoint.refined.machine found stored
  have bound := write.countPos
  exact fun j lt => kept _ (by omega)

end ProvableZdr.Gate.Proof.Sub.ChildSetup
