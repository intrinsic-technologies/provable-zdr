import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepSiteCore
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepSiteAtDefs
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.PrepareWalk
import ProvableZdr.Gate.Proof.Pid1Prov.Sleep
import ProvableZdr.Gate.Proof.Pid1Prov.IssueComplete
import ProvableZdr.Gate.Census.Rows.F4011a0P09
/-! # Slice C: `SleepSite`

PID 1's launch sleep is the CALL at 0x403849 of the `clock_nanosleep` wrapper 0x400330, whose
SYSCALL is at 0x400349. The wrapper shifts its arguments: `rdi := 1` (CLOCK_MONOTONIC),
`rsi := rdi`, `rdx := rsi`, `r10 := rdx`. The caller sets `edi = 1` (TIMER_ABSTIME) at 0x40383f
and `rsi = rbp` at 0x403844, and `rbp = rsp + 0x160 = 0x447b30` at 0x403837, before the EINTR
loop 0x40383f to 0x403852. So at the issue the three arguments are 1, 1 and 0x447b30.

The proof of the arguments:
* the saved entry was issued at 0x400349 (`Contracts.Reply.entry_interval`, `issuedSaved`,
  `stepSpec_of_syscall`, as in `waitSite`); the call stack has not moved since
  (`stack_of_interval`);
* at the issue, the caller is 0x403849 (`callerAtIssue`; the callers 0x400951 and 0x400f56 are
  excluded by `NotOtherSleep`), the wrapper's and the caller's setup give `rdi`, `rsi`, and
  `rdx = rbp` (`registersFromSetup`);
* `rbp` is kept from 0x403837 through the loop and the wrapper (`sleepRbp`, a kept-since row).

Premises:
* `LaunchStarting` (through `prepareSite`): excludes the prepare code;
* `NotOtherSleep` (from its `PostFork.postForkRow`): outside the prepare code
  PID 1's saved sleep is not under the CALLs 0x400951 or 0x400f56;
* `SleepPhase`: the monitor waits to kill, with the active attempt's deadlines;
* `SleepTimespec`: the timespec at 0x447b30 is the kill deadline (the arithmetic of 0x403725 to
  0x403794 with `r15` the configured kill offset, kept to the sleep). -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov
open Sub.Kept Sub.Pid1OpenSites.Launch

namespace SleepSiteProof

/-- At PID 1's SYSCALL 0x400349 under a caller other than 0x400951 and 0x400f56, the caller is
0x403849 and the arguments are CLOCK_MONOTONIC, TIMER_ABSTIME and 0x447b30 (`issue_args_src`). -/
theorem issue_args {h s w} (inv : Invariant installed h s w) (on : Control.selected s)
    (pc : s.RIP = 0x400349)
    (notOther : ¬ [0x400951] <+: callSites h ∧ ¬ [0x400f56] <+: callSites h) :
    [0x403849] <+: callSites h ∧ s.regValue .rdi = 1 ∧ s.regValue .rsi = 1 ∧
      s.regValue .rdx = 0x447b30 :=
  issue_args_src inv inv.sourceFacts on pc notOther

end SleepSiteProof

open SleepSiteProof in
/-- `clock_nanosleep` (0x403849): the session waits to kill, and the call sleeps on CLOCK_MONOTONIC
until the absolute kill deadline. -/
theorem sleepSite_of (starting : LaunchStarting) (notOther : NotOtherSleep) (phase : SleepPhase)
    (stamp : SleepTimespec) : SleepSite := by
  intro h s w task entry inv saved
  have notPrep : ¬ Prepare h s := fun prep => by
    have nr := (prepareSite starting inv saved prep).2
    simp at nr
  obtain ⟨keys, j, k, r, i, q, t, act, ph, qt, times⟩ := phase inv saved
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
  obtain ⟨actual, en, row, phase', issued, _⟩ :=
    stepSpec_of_syscall (pc := 0x400349) (by decide +kernel) prior selected atSleep (run ▸ span.step)
  have args : Engine.syscallArguments entry.context =
      Engine.syscallArguments (ThreadContext.capture first.before) := by
    obtain ⟨t, hit, pending | ⟨_, blocked⟩⟩ := span.after
    · cases Option.some.inj (row.symm.trans hit)
      cases Task.Phase.syscall.inj (phase'.symm.trans pending)
      exact issued.arguments
    · cases Option.some.inj (row.symm.trans hit)
      rw [phase'] at blocked
      cases blocked
  have stack := stack_of_interval span atSleep
  obtain ⟨chain, di, si, dx⟩ := issue_args prior selected atSleep (stack ▸ notOther inv saved notPrep)
  refine ⟨keys, j, k, r, i, q, t, k, r, act, ph, qt, times, ?_, ?_, ?_⟩
  · rw [args]
    exact di
  · rw [args]
    exact si
  · rw [args]
    change timespec s (first.before.regValue .rdx) = some k
    rw [dx]
    exact stamp inv saved (stack ▸ chain) act qt times

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
