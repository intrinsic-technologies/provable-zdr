import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotDefs
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Sub.Kept

def beforeWait : Row where
  anchors := [Span.at 0x40042e,Span.at 0x400628,Span.at 0x403874,Span.at 0x4039a1]
  live := [⟨0x400436,0x400446,[]⟩,⟨0x400633,0x400643,[]⟩,
    ⟨0x40387f,0x403895,[]⟩,⟨0x4039ac,0x4039c2,[]⟩,⟨0x400260,0x400270,[]⟩]

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
theorem beforeWaitClosed : beforeWait.closed = true := by kept_closed beforeWait

open Sub.MTruncate

theorem writerReached : childSlotWriterPCs.all (fun pc => ReleasePC.reached pc.toNat) = true := by decide +kernel

theorem waitInterior : beforeWait.live.all (fun p => childSlotWriterPCs.all (fun pc => !p.has pc.toNat)) = true := by decide +kernel

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
