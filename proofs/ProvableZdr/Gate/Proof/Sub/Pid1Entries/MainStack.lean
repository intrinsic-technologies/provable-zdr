import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadEdgeCore
import ProvableZdr.Gate.Contracts.Receive.MainStackLoad

/-! # The main frame's stack pointer at WEIGHTS' entry and at the header read

`Receive.gateMain_body_rsp` puts a selected PID 1's stack pointer at `0x44bfa0` at every PC of
`gate_main`'s body. This gives `WeightsMainStack` (`0x400da8`) directly, and `RspAtHeaderRead`
(`0x400b79` at an earlier edge of the history) through the invariant of that prefix. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup

/-- The premises of `Receive.gateMain_body_rsp`, each a theorem of the main proof. -/
structure MainStackPremises : Prop where
  coverage : GateTransferCoverage
  onlyStart : Receive.Pid1OnlyStartEntersMain
  replyFrame : Receive.Pid1ReplyFrame
  resumeFrame : Receive.Pid1ResumeFrame
  liveFrames : Coverage.Pid1LiveFramesOwn
  retAligned : Receive.Pid1RetAlignedOwn
  visibleKept : Receive.Pid1VisibleKept
  machine : Receive.ReachedMachineInv

/-- A selected PID 1 in `gate_main`'s body has the main frame's stack pointer. -/
theorem MainStackPremises.rsp (p : MainStackPremises) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (body : Receive.MainRows.InMainBody s.RIP.toNat) :
    s.regValue .rsp = 0x44bfa0 :=
  Receive.gateMain_body_rsp p.coverage p.onlyStart p.replyFrame p.resumeFrame p.liveFrames
    p.retAligned p.visibleKept p.machine inv sel body

theorem weightsMainStack_of (p : MainStackPremises) : WeightsMainStack := fun inv sel pc =>
  p.rsp inv sel (by rw [pc]; exact ⟨by decide, by decide, by decide⟩)

theorem rspAtHeaderRead_of (p : MainStackPremises) : RspAtHeaderRead := by
  intro h s w inv pre post issued split sel pc
  have pos : h[pre.length]? = some issued := by simp [split]
  obtain ⟨prior, invAt⟩ := inv.prefix pre.length issued pos
  have before : h.take pre.length = pre := by simp [split]
  rw [before] at invAt
  rw [p.rsp invAt sel (by rw [pc]; exact ⟨by decide, by decide, by decide⟩)]
  rfl

end ProvableZdr.Gate.Proof.Pid1Entries
