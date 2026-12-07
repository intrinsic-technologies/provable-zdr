import ProvableZdr.Gate.Proof.CleanupSite
import ProvableZdr.Gate.Proof.Invariant.TimerWaitSource

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The per-field facts that an emitting arrival needs at the source cursor. -/
structure ArrivalFacts (h : List Edge) (w : Cursor) (e : Edge) : Prop where
  record : AtRecord e.after →
    RecordMemory e.after (rxAt installed (h ++ [e]))
      (monAt installed (h ++ [e])).session.phase w.ready w.next
  serving : e.after.external.current = some pid1 →
    e.after.RIP.toNat ∈ [ReleasePC.launchCall, ReleasePC.replySeal, ReleasePC.replyAES] →
    ∃ k, HasKeys (rxAt installed (h ++ [e])) k ∧ keysAt e.after k ∧
      w.ready = true ∧ w.next < 2^64 ∧ bytesAt e.after 0x5510d0 (littleBytes 8 w.next)
  send : e.after.external.current = some pid1 → e.after.RIP.toNat ∈ ReleasePC.frameWrites →
    ∃ f next, (monAt installed (h ++ [e])).session.phase = .sending f next ∧
      bytesAt e.after 0x5510e1 f.encode ∧ e.after.regValue .rdx = BitVec.ofNat 64 f.encode.size
  paused : e.after.external.current = some pid1 → e.after.RIP.toNat = ReleasePC.pause →
    ∀ off < 0x14c728, bytesAt e.after (0x408000 + off) (octets [0])
  terminalPause : TerminalPauseContext e.after → TerminalPauseGuard installed (h ++ [e]) e.after
  createOpen : CreateOpenCut installed (h ++ [e]) e.after
  sendPending : SendPendingCut installed (h ++ [e])
  lowPagesClear : ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte e.after a = none
  wire : h ++ [e] ≠ [] → WireRefinement installed (h ++ [e]) e.after w
  attempts : AttemptRefinement installed (history (h ++ [e]))
  machine : Control.MachineControl (h ++ [e]) e.after
  kill : KillCut installed (h ++ [e]) e.after
  lifetime : ChildLifetime (h ++ [e]) e.after

/-- Shared emitting-arrival constructor. The cursor is the source cursor `w`. -/
theorem emitting_arrival {h s w d u es} (inv : Invariant installed h s w)
    (source : MachineInv s) (target : MachineInv u)
    (step : Engine.step P s d = .next u es) (emit : Emitting h s d)
    (edge : EdgeFacts installed ⟨s,d,u,es⟩)
    (facts : ArrivalFacts h w ⟨s,d,u,es⟩) :
    MachineCuts installed (h ++ [⟨s,d,u,es⟩]) u w ∧
      Refinement installed (h ++ [⟨s,d,u,es⟩]) u w := by
  refine ⟨⟨facts.record, facts.serving, facts.send, facts.paused, facts.terminalPause,
    facts.createOpen, facts.sendPending, facts.lowPagesClear⟩, ?_⟩
  exact ⟨facts.wire, facts.attempts, facts.machine, facts.kill, facts.lifetime⟩

/-- Adapter for the emitting-arrival premise. The child track supplies
the `ArrivalFacts` witness; this theorem only instantiates the shared assembly. -/
theorem child_arrival_of_facts {h s w d u es}
    (inv : Invariant installed h s w) (source : MachineInv s) (target : MachineInv u)
    (step : Engine.step P s d = .next u es) (emit : Emitting h s d)
    (edge : EdgeFacts installed ⟨s,d,u,es⟩)
    (facts : ArrivalFacts h w ⟨s,d,u,es⟩) :
    MachineCuts installed (h ++ [⟨s,d,u,es⟩]) u w ∧
      Refinement installed (h ++ [⟨s,d,u,es⟩]) u w :=
  emitting_arrival inv source target step emit edge facts

end ProvableZdr.Gate.Proof.Cleanup
