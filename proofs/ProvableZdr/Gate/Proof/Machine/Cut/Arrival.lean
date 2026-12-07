import ProvableZdr.Gate.Proof.Machine.Cut.Target
import ProvableZdr.Gate.Proof.Machine.Cut.RestHeld

/-! Assemble the cut fields for every quiet accepted decision. -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift

/-- The `MachineCuts` fields other than `terminalPause` and `lowPagesClear`. -/
structure CutsRest (m : Model) (h : List Edge) (s : KernelState) (w : Cursor) : Prop where
  record : AtRecord s → RecordMemory s (rxAt m h) (monAt m h).session.phase w.ready w.next
  serving : s.external.current = some pid1 →
    s.RIP.toNat ∈ [ReleasePC.launchCall, ReleasePC.replySeal, ReleasePC.replyAES] →
    ∃ k, HasKeys (rxAt m h) k ∧ keysAt s k ∧ w.ready = true ∧ w.next < 2^64 ∧
      bytesAt s 0x5510d0 (littleBytes 8 w.next)
  send : s.external.current = some pid1 →
    s.RIP.toNat ∈ ReleasePC.frameWrites →
    ∃ f next, (monAt m h).session.phase = .sending f next ∧
      bytesAt s 0x5510e1 f.encode ∧ s.regValue .rdx = BitVec.ofNat 64 f.encode.size
  paused : s.external.current = some pid1 → s.RIP.toNat = ReleasePC.pause →
    ∀ off < 0x14c728, bytesAt s (0x408000 + off) (octets [0])
  createOpen : CreateOpenCut m h s
  sendPending : SendPendingCut m h

/-- The `MachineCuts` fields other than `lowPagesClear`. -/
structure CutsRestPause (m : Model) (h : List Edge) (s : KernelState) (w : Cursor) : Prop
    extends CutsRest m h s w where
  terminalPause : TerminalPauseContext s → TerminalPauseGuard m h s

/-- REPLACES `cut_arrival` (`Machine/Invariant.lean`): the seven fields of `MachineCuts` other than
`lowPagesClear` across a quiet accepted decision. `terminalPause` follows from F3 by
`terminalPause_arrival`. A child edge also needs `ChildEmitKeepsPid1` /
`ChildEmitAttempts`, which join as premises when their revised statements are published. -/
theorem cutsRestPause_of_held {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es)
    (quiet : NoEmission h s d u es) (cuts : MachineCuts installed h s w) :
    CutsRestPause installed (h ++ [Edge.mk s d u es]) u w := by
  have held := cuts_rest_pause inv mi target step quiet cuts
  have pc := pcFields_rest inv mi step (pcFields_residue inv step quiet
    (fun _ pi _ _ => cutSource_of held.2 aesServing inv mi (run_of_parentInstruction pi).2))
  exact ⟨⟨pc.record, pc.serving, pc.send, pc.paused, pc.createOpen,
    sendPending_quiet quiet cuts.sendPending⟩, held.1⟩

/-- `CutArrival` at every quiet accepted decision: `ZdrObligations.cutArrival`. -/
theorem cut_arrival_wired {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es)
    (quiet : NoEmission h s d u es) : CutArrival h s d u es w := by
  intro cuts
  have rest := cutsRestPause_of_held inv mi target step quiet cuts
  exact
    { record := rest.record
      serving := rest.serving
      send := rest.send
      paused := rest.paused
      terminalPause := rest.terminalPause
      createOpen := rest.createOpen
      sendPending := rest.sendPending
      lowPagesClear := lowPagesClear_arrival inv mi step }

end ProvableZdr.Gate.Proof.Cut
