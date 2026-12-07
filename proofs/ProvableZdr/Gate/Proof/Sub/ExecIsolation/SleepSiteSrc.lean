import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepSiteCore
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepSiteAtDefs

/-! # Slice C: `SleepSite` at a state with source facts

`sleepSite_of` (`SleepSite.lean`) with each premise asked at a state with source facts: the
machine invariant is `src.machine`, the issue's source facts come from the archive
(`Kept.src_prefix`), and the prepare-code exclusion is `PrepareSiteAt`. No history induction. -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov
open Sub.Kept Sub.Pid1OpenSites.Launch

open SleepSiteProof in
/-- `clock_nanosleep` (0x403849): the session waits to kill, and the call sleeps on CLOCK_MONOTONIC
until the absolute kill deadline. -/
theorem sleepSite_at (prepare : PrepareSiteAt) (notOther : NotOtherSleepAt) (phase : SleepPhaseAt)
    (stamp : SleepTimespecAt) : SleepSiteAt := by
  intro h s w task entry inv src saved
  have notPrep : ¬ Prepare h s := fun prep => by
    have nr := (prepare inv src saved prep).2
    simp at nr
  obtain ⟨keys, j, k, r, i, q, t, act, ph, qt, times⟩ := phase inv src saved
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
  obtain ⟨v, arch⟩ := inv.prefix pre.length first (by simp [span.split])
  have prior : Invariant installed pre first.before v := by simpa [span.split] using arch
  have srcP : SourceFacts pre first.before := src_prefix src span.split
  obtain ⟨ip, record, origin⟩ := span.issuedSaved prior srcP.machine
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
  obtain ⟨chain, di, si, dx⟩ :=
    issue_args_src prior srcP selected atSleep (stack ▸ notOther inv src saved notPrep)
  refine ⟨keys, j, k, r, i, q, t, k, r, act, ph, qt, times, ?_, ?_, ?_⟩
  · rw [args]
    exact di
  · rw [args]
    exact si
  · rw [args]
    change timespec s (first.before.regValue .rdx) = some k
    rw [dx]
    exact stamp inv src saved (stack ▸ chain) act qt times

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
