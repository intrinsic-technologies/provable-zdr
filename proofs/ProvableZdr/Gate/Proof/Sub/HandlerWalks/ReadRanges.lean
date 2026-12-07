import ProvableZdr.Gate.Proof.Sub.HandlerWalks.CopyControlParts
import ProvableZdr.Gate.Proof.Pid1Prov.IssueAll
import ProvableZdr.Gate.Proof.Sub.ReadParts.ProtocolWire
import ProvableZdr.Gate.Proof.Pid1Prov.ReadSpanIssue

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs X86.UserProcess
open CallSetup Census Census.Prov Pid1Prov Pid1OpenSites.Launch Receive

private abbrev IssueSpan (s : KernelState) :=
  let args := Engine.syscallArguments (ThreadContext.capture s)
  ReadSpan args.arg2.toNat args.arg3.toNat

/-- The existing operand required by the variable reply-record read. -/
def OutputSpill : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = 0x405753 → memLoad s.external 0x447b98 64 = 0x5510f1

/-- All eight direct callers use buffers wholly inside the gate's writable segment.
The proof is `Pid1Prov.issueReadSpan`, which discharges the output spill itself. -/
theorem read_span_at_issue (_spill : OutputSpill) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4000ce) : IssueSpan s :=
  Pid1Prov.issueReadSpan inv src on pc

/-- Recover the issue instruction of a pending or blocked read (`Pid1Prov.savedReadSpan`). -/
theorem saved_read_span (_spill : OutputSpill) {h s w task entry} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (saved : SavedCall h s task entry 0) :
    ReadSpan (Engine.syscallArguments entry.context).arg2.toNat (Engine.syscallArguments entry.context).arg3.toNat :=
  Pid1Prov.savedReadSpan inv src ⟨task,saved.found,saved.saved⟩ saved.number

theorem launchReadSpan_of_spill (source : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (spill : OutputSpill) : LaunchReadSpan :=
  fun inv saved _ => saved_read_span spill inv (source inv) saved

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
