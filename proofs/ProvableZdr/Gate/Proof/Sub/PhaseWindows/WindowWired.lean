import ProvableZdr.Gate.Proof.Sub.PhaseWindows.WindowWiredSrc
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepSite
import ProvableZdr.Gate.Proof.Sub.Kept.ChildArm
import ProvableZdr.Gate.Proof.Sub.Kept.ReplyOrigin
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

/-! # `SleepWindow` and `SleepPhase`, plugged

`sleepWindow_at` (`Window.lean`) at the source facts of `Invariant.sourceFacts`, with
`WindowWiredSrc.lean`'s parameters, except `SleepCaller`: `sleepCaller_of`, from `LaunchStarting`
and `NotOtherSleep` (the first part of `ExecIsolation.sleepSite_of`). The main-proof facts come
through `sourceFacts`.

`sleepPhase` closes `ExecIsolation.SleepSiteProof.SleepPhase` from the same premises as
`sleepSite_of`: `sleepSite_of starting notOther (sleepPhase starting notOther) stamp`. -/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census
open Census.Prov Sub.Kept Pid1OpenSites.Launch ExecIsolation ExecIsolation.SleepSiteProof

/-- PID 1's saved sleep is under the CALL at 0x403849. Adapted from
Proof/Sub/ExecIsolation/SleepSite.lean:285-322 (`sleepSite_of`, up to `issue_args`). -/
theorem sleepCaller_of (starting : LaunchStarting) (notOther : NotOtherSleep) : SleepCaller := by
  intro h s w task entry inv saved
  have notPrep : ¬ Prepare h s := fun prep => by
    have nr := (prepareSite starting inv saved prep).2
    simp at nr
  have mi := inv.sourceFacts.machine
  have measured : Coverage.MeasuredEntry entry := by
    rcases saved.saved with p | ⟨wait, p⟩
    · exact mi.pid1Ctx.pending saved.found p
    · exact mi.pid1Ctx.blocked saved.found p
  obtain ⟨site, ret, regs, _⟩ := measured
  have siteEq : site = 0x400349 :=
    BitVec.eq_of_toNat_eq (by
      have := (by decide +kernel : ∀ x ∈ Coverage.syscallRows, x.2 = 230 → x.1 = 0x400349) _
        regs.row saved.number
      simpa using this)
  obtain ⟨pre, first, rest, span⟩ :=
    Contracts.Reply.entry_interval inv.reached ⟨task, saved.found, saved.saved⟩
  obtain ⟨v, prior⟩ := inv_split inv span.split
  obtain ⟨ip, record, origin⟩ := span.issuedSaved prior prior.sourceFacts.machine
  have eq : ip = site := (BitVec.add_left_inj (2 : BitVec 64)).mp (origin.symm.trans ret)
  obtain ⟨inputs, run, selected, pc⟩ := parentInstruction_source record
  have atSleep : first.before.RIP = 0x400349 := pc.trans (eq.trans siteEq)
  have stack := stack_of_interval span atSleep
  obtain ⟨chain, -⟩ := issue_args prior selected atSleep (stack ▸ notOther inv saved notPrep)
  exact stack ▸ chain

/-- `SleepWindow`, plugged: `sleepWindow_at` at the source facts of `Invariant.sourceFacts`. -/
theorem sleepWindow (starting : LaunchStarting) (notOther : NotOtherSleep) : SleepWindow :=
  fun inv saved => sleepWindow_at userCurrent_at Pid1Stack.handlers
    (fun inv _ saved => sleepCaller_of starting notOther inv saved) forkReplyBefore_at
    inv inv.sourceFacts saved

/-- `ExecIsolation.SleepSiteProof.SleepPhase` from the premises of `sleepSite_of`. -/
theorem sleepPhase (starting : LaunchStarting) (notOther : NotOtherSleep) : SleepPhase :=
  sleepPhase_of (sleepWindow starting notOther)

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
