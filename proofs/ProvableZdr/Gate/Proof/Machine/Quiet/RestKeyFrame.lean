import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateCallsIssue
import ProvableZdr.Gate.Proof.Sub.Kept.IoctlSrc
import ProvableZdr.Gate.Proof.Sub.Kept.CallsCarrier
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Sub.ReadParts.WireReadBytes
import ProvableZdr.Gate.Contracts.Wire.AttestPublicBytes
import ProvableZdr.Gate.Proof.Machine.Quiet.RestCallWire

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.Kept

/-- The attestation scalar immediately follows the NSM response buffer and ends
before the first pipe array. -/
private def ScalarByte (a : Nat) : Prop := 0x451040 ≤ a ∧ a < 0x451060

private theorem scalar_issue : CallsCarrier.IssueBounds ScalarByte := by
  intro h s w i u es inv src on site step
  exact Pid1Entries.State.Calls.CopyGaps.bounds_at_issue (Q := ScalarByte)
    (fun a ⟨lo,hi⟩ => .inl ⟨lo,by omega⟩) ⟨SlotCalls.ioctlRbx_src,Pid1Prov.outputSpill⟩ inv src on site step

/-- A quiet edge outside a PID-1 user instruction keeps the archived NSM
response, the derived key, and all 32 bytes of the saved scalar. -/
theorem attested_nonrun {h s w d u es key} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (quiet : NoEmission h s d u es)
    (notRun : ∀ i, d = .run i → ¬Control.selected s) (old : AttestedKey installed h s key) :
    AttestedKey installed (h ++ [⟨s,d,u,es⟩]) u key := by
  obtain ⟨⟨pre,e,post,raw,doc,split,seen,decoded,secret⟩,derived,size,scalar⟩ := old
  refine ⟨⟨pre,e,post ++ [⟨s,d,u,es⟩],raw,doc,by simp [split],seen,decoded,secret⟩,
    quiet.2.2.1 ▸ derived,size,?_⟩
  have pk := src.extra.prefixData src.machine
  obtain ⟨rel,_⟩ := avoidRel_nonPid1Run (Q := ScalarByte) pk src.extra.noKvmDevice src.machine notRun
    (fun _ ref _ _ _ => CallsCarrier.pendingCall_q scalar_issue inv src ref)
    (fun _ _ _ _ _ found phase => CallsCarrier.blocked_q scalar_issue inv src found phase) step
  have kept (j : Nat) (small : j < key.size) :
      Control.gateByte u (0x451040+j) = Control.gateByte s (0x451040+j) :=
    rel.bytes pk (0x451040 + j) (show Pid1BssAddress _ from ⟨by omega,by omega⟩)
      (show ScalarByte _ from ⟨by omega,by omega⟩)
  apply ReadParts.bytesAt_keep scalar _ kept
  refine ⟨0x451040+0,?_⟩
  have pos : 0 < key.size := by omega
  rw [kept 0 pos, Contracts.Wire.gateByte_of_bytesAt scalar ⟨0,pos⟩]
  rfl

/-- The retained attestation scalar discharges the last wire field at every
PID-1 reply or resume outside the session read and write handlers. -/
theorem wire_call_no_io {h s w d u es c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (kpc : CurrentKernelPc s) (hist : h ≠ []) (step : Engine.step P s d = .next u es)
    (quiet : NoEmission h s d u es) (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1)
    (notRead : ¬ (siteAt h s = .readFrame ∧ c.nr = 0)) (notWrite : ¬ ((siteAt h s).writes ∧ c.nr = 1)) :
    WireRefinement installed (h ++ [⟨s,d,u,es⟩]) u w :=
  wire_call_of_attested inv src.machine kpc step quiet call pid notRead notWrite
    (fun k site phase => attested_nonrun inv src step quiet
      (fun i eq _ => ReadParts.call_not_run call i eq) ((inv.endpoint.refined.wire hist).attested k site phase))

end ProvableZdr.Gate.Proof.QuietRest
