import ProvableZdr.Gate.Proof.Sub.PhaseWindows.Window
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
import ProvableZdr.Gate.Proof.Sub.Kept.ChildArmCore

/-! # `SleepWindowAt` and `SleepPhaseAt`, plugged at states with source facts

`sleepWindow_at` (`Window.lean`) with its parameters supplied from the source facts, without the
history induction:
* `UserCurrentAt`: `Sub.KfFields.TaskPhases.of_source`'s `user` field;
* the handler premises: `Sub.Pid1Stack.handlers`;
* `SleepCallerAt`: `sleepCaller_at`, from `PrepareSiteAt` and `NotOtherSleepAt`;
* `ForkReplyBeforeAt`: `Sub.Kept.fork_reply_before_src`.

`sleepPhase_src` closes `ExecIsolation.SleepSiteProof.SleepPhaseAt` from the same premises, for
`ExecIsolation.sleepSite_at`. -/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census
open Census.Prov Sub.Kept Pid1OpenSites.Launch ExecIsolation ExecIsolation.SleepSiteProof

/-- PID 1's saved sleep is under the CALL at 0x403849, at a state with source facts. -/
theorem sleepCaller_at (prepare : PrepareSiteAt) (notOther : NotOtherSleepAt) : SleepCallerAt := by
  intro h s w task entry inv src saved
  have notPrep : ¬ Prepare h s := fun prep => by
    have nr := (prepare inv src saved prep).2
    simp at nr
  have mi := src.machine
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
  have srcP : SourceFacts pre first.before := src_prefix src span.split
  obtain ⟨ip, record, origin⟩ := span.issuedSaved prior srcP.machine
  have eq : ip = site := (BitVec.add_left_inj (2 : BitVec 64)).mp (origin.symm.trans ret)
  obtain ⟨inputs, run, selected, pc⟩ := parentInstruction_source record
  have atSleep : first.before.RIP = 0x400349 := pc.trans (eq.trans siteEq)
  have stack := stack_of_interval span atSleep
  obtain ⟨chain, -⟩ :=
    issue_args_src prior srcP selected atSleep (stack ▸ notOther inv src saved notPrep)
  exact stack ▸ chain

/-- `UserCurrentAt`, from the carried task phases. -/
theorem userCurrent_at : UserCurrentAt :=
  fun inv src => (Sub.KfFields.TaskPhases.of_source inv src).user pid1

/-- `ForkReplyBeforeAt`, from `Sub.Kept.fork_reply_before_src`. -/
theorem forkReplyBefore_at : ForkReplyBeforeAt :=
  fun inv src sel pc => fork_reply_before_src inv src sel pc

/-- `SleepWindowAt`, plugged. -/
theorem sleepWindow_src (prepare : PrepareSiteAt) (notOther : NotOtherSleepAt) : SleepWindowAt :=
  sleepWindow_at userCurrent_at Pid1Stack.handlers (sleepCaller_at prepare notOther)
    forkReplyBefore_at

/-- `ExecIsolation.SleepSiteProof.SleepPhaseAt` from the premises of `sleepSite_at`. -/
theorem sleepPhase_src (prepare : PrepareSiteAt) (notOther : NotOtherSleepAt) : SleepPhaseAt :=
  sleepPhase_at (sleepWindow_src prepare notOther)

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
