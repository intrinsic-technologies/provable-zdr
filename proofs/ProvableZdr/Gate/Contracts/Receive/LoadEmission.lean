import ProvableZdr.Gate.Proof.SessionStepEffect
import ProvableZdr.Gate.Proof.Files.Caller
import ProvableZdr.Gate.Contracts.Receive.LoadPremises
import ProvableZdr.Gate.Proof.ReceiveSiteCensus

/-! `SiteEmission .load`: the one emitting decision at LOAD.

`load_emission` itself reads `MachineInv.step`, so it lives in `LoadControlSite`; this module
keeps its premises and the cut arrivals outside `HistoryInduction`.

At site `.load` the only edge that changes the observed state is the completion of the
creating open (0x4003c6: open("/m", 0x800c1, 0o444)). The monitor is in `.creating kw keys`;
its `fileStep` feeds `.fileResult (n ≥ 0)` and moves to `.weights kw keys 0` or rejects LOAD
(`.sending fail .paused`). Nothing else is observed on that edge, so its effect is
the `SessionStepEffect` once the new monitor is valid and keeps its attempts.

The quiet edges at LOAD's cut points are the site's cut arrivals; the CALL into 0x4003b0 is
`load_createOpen_arrival`.

Named premises and their suppliers:
* `LoadOutcome`: LOAD's crypto chain and the monitor's LOAD dispatch;
* `LoadEmittingReply` (`Proof/ReceiveLoadReply.lean`): an emitting `.load` edge is the
  creating open's completion, called from 0x400fdc, with the monitor session unchanged since that
  CALL; `load_emitting_reply` derives it from the site census and `LoadCallIsCreate`; a child-exit
  notification is covered by `NotifyPost`;
* `CreateReplyKernel`: the completion emits no stream bytes or exits, keeps the NSM
  log, the path literal at 0x4070ef is "/m\0", and its cut arrival and refinement. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- In `.creating` the monitor has no active attempt. -/
theorem creating_idle {h kw keys} (phase : (monAt installed h).session.phase = .creating kw keys) :
    (monAt installed h).active = none := by
  cases act : (monAt installed h).active with
  | none => rfl
  | some j =>
    obtain ⟨q, _, ok⟩ := (Contracts.Attempt.monitor_inv installed (history h)).active j act
    change Contracts.Attempt.PhaseOk (monAt installed h).session.phase q at ok
    rw [phase] at ok
    exact ok.elim

end ProvableZdr.Gate.Proof.Receive
