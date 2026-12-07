import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReachedHandlers
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.RecordedSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloRawFrames
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Run
import LinuxUserProofs.Step.Growth.Kill

/-! # H8 wired: `pair` and `enabled` with the handler table in place

`reachedReplyDispatch` (`Src.ReachedHandlers`) asks for `safe`, `ready` and the standalone site
(`SoloSiteReplies`). This module supplies the site from `soloRawFileFrames` and the two H0
statements the assembly takes:

* `pair` takes `RecordedSiteSrc`, which is `recordedSiteSrc` (`Src.RecordedSite`).
* `enabled` takes `ReachedRunReplySite`. `engineRunReplySiteSrc` (`Src.RecordedSite`) proves that
  statement under one more hypothesis: the standalone instruction did not trap.
  `reachedRunReplySite` discharges it. The joint instruction entered a syscall, so the matched
  run carries no event (`issuedLive`), and a delivered trap always emits one
  (`trapped_ne_next_nil`). The standalone task is in user mode by the run view
  (`RunView.caller`).

`engineRunEnabledWired` has no input besides `safe` and `ready`. `engineReplyPairWired` also
takes `ReplyFilesSrc`, the descriptor relation across a paired reply. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- A run decision accepted with no event ran a user instruction that did not trap: a delivered
trap emits at least the trap event. -/
theorem silentRunPasses {s u : KernelState} {i} {tid : Tid} {sr : KernelData.UserExecution s.external tid}
    (found : s.external.userExecution? tid = some sr) (step : Engine.step P s (.run i) = .next u []) :
    ∃ mid, Attempt.run P s sr i = .completed mid ∨ Attempt.run P s sr i = .syscall mid := by
  simp only [Engine.step,sr.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,found] at step
  cases attempt : Attempt.run P s sr i with
  | completed mid => exact ⟨mid,.inl (by first | rfl | exact attempt)⟩
  | syscall mid => exact ⟨mid,.inr (by first | rfl | exact attempt)⟩
  | trap fault after =>
    simp only [attempt] at step
    cases reached : after.external.taskAt? tid with
    | none => rw [reached] at step; contradiction
    | some ref =>
      rw [reached] at step
      exact (trapped_ne_next_nil P after ref fault i.failingFrameGrowths u step).elim
  | reject | gap => rw [attempt] at step; contradiction

/-- H0 after a matched run that issues a call, in the form `engineRunEnabledOfReached` takes. -/
theorem reachedRunReplySite (replies : SoloSiteReplies) (safe : Llama2c.PrefixConfined engineElf) :
    ReachedRunReplySite := by
  intro h j w idx q i finish events run joint b req weights loaded past s mid next jr inv src rec cur image
    launch pre source registered ran jointRun soloRun post ref entry
  have row := TaskAt.lookup jr.toTaskAt
  have user : jr.task.phase = .user := Procs.user_of_isUser jr.user
  have cpu := ChildMode.user_entry (source.context _ row (.inl user)) (by rw [row]; exact congrArg some user)
  have view : RunView run.tid run.sink soloPorts.sink j s :=
    ⟨congrArg (@Machine.ThreadContext.capture Unit) cpu.view,cpu.ext.sink,
      cpu.ext.jointSelected.trans cpu.ext.soloSelected.symm,cpu.ext.phase,cpu.ext.pages⟩
  obtain ⟨sr,soloRegistered⟩ := view.caller jr
  have silent : events = [] := issuedLive jr registered ran jointRun
  subst silent
  exact engineRunReplySiteSrc replies safe inv src rec cur image launch pre source registered ran
    soloRegistered (silentRunPasses soloRegistered soloRun) jointRun soloRun post ref entry

/-- H0 at a recorded source, as the statement `RecordedSiteSrc`. -/
theorem recordedSiteOf (replies : SoloSiteReplies) (safe : Llama2c.PrefixConfined engineElf) : RecordedSiteSrc :=
  recordedSiteSrc replies safe

/-- `pair`: the paired reply, from the handler table and the descriptor relation across it. -/
theorem engineReplyPairWired (safe : Llama2c.PrefixConfined engineElf) (ready : Sub.GenModel.EngineUserReady)
    (files : ReplyFilesSrc) : EngineReplyPairSrc :=
  engineReplyPairOfHandlers safe ready (soloSiteRepliesOf soloRawFileFrames)
    (recordedSiteOf (soloSiteRepliesOf soloRawFileFrames) safe) files

/-- `enabled`: every accepted joint reply at a newly issued call is accepted by the standalone
kernel. -/
theorem engineRunEnabledWired (safe : Llama2c.PrefixConfined engineElf) (ready : Sub.GenModel.EngineUserReady) :
    EngineRunEnabledSrc :=
  engineRunEnabledOfHandlers safe ready (soloSiteRepliesOf soloRawFileFrames)
    (reachedRunReplySite (soloSiteRepliesOf soloRawFileFrames) safe)

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
