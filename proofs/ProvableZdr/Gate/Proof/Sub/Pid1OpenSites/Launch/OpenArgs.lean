import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.OpenSite
import ProvableZdr.Gate.Proof.Sub.EmitCuts.Classify
import ProvableZdr.Gate.Census.Prov.WrapperHistory
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Contracts.Wire.SiteCallOrigin
import ProvableZdr.Gate.Census.RunCensus

/-! # C1 `OpenCallArgs`

An emitting cleanup `open` was issued at the cleanup site (its saved entry stays pending until the
reply, so the site is the issue's), at one of the four measured `open` SYSCALLs. By
`OpenSiteNotCleanup` it is the truncating wrapper's `0x4003e6`, whose arguments are the immediates
`0x4070ef`, `0x80201`, `0` (`registersAtIssue`). The saved entry's arguments are those of the
issuing state (`Pid1Phase.Issued.arguments`). The derivation of the issue edge is
`Contracts.Wire.site_call_origin`'s; the `Issued` step is a copy of `Machine/ModelFiles.lean`
`pendingCreator` (private). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census Census.Prov
open Contracts.Reply

namespace Sub.Pid1OpenSites.Launch

theorem open_mode_zero {a : Syscalls.RawArguments} (h : a.arg3 = 0) :
    (Syscalls.Files.Open.Arguments.decode a).toRequest.mode = 0 := by
  simp only [Syscalls.Files.Open.Arguments.decode, Syscalls.Files.Open.Arguments.toRequest, h]
  first | rfl | decide | simp

/-- **C1.** An emitting cleanup `open` carries the measured model path, flags and mode. -/
theorem openCallArgs_of (parts : ∀ {h s w}, Invariant installed h s w → Sub.Kept.Parts h s)
    (facts : ∀ {h s w}, Invariant installed h s w → SourceFacts h s) : Cleanup.C1.OpenCallArgs := by
  intro h s w answers u es c inv mi _ site _ _ issued nr
  have owner : siteAt h s = .cleanup := gateSite_parent_of_ne_launch site (by decide)
  obtain ⟨ref, _, num, args, _⟩ := Contracts.Attempt.call_reply (e := ⟨s, .reply answers, u, es⟩)
    rfl issued.observed
  obtain ⟨found, ph, _⟩ := Contracts.Attempt.ref_task ref
  have held : SavedEntry s ref.entry := ⟨ref.task, issued.parent ▸ found, .inl ph⟩
  obtain ⟨pre, issue, delay, span⟩ := entry_interval inv.reached held
  obtain ⟨cursor, arch⟩ := inv.prefix pre.length issue (by simp [span.split])
  have source : Invariant installed pre issue.before cursor := by simpa [span.split] using arch
  have srcF := facts source
  obtain ⟨pc, instr, ret⟩ := span.issuedSaved source srcF.machine
  obtain ⟨i, run, active, ip⟩ := CallSetup.parentInstruction_source instr
  have siteI : siteAt pre issue.before = .cleanup := (span.site_while_saved held).symm.trans owner
  -- the measured row of the pending entry
  have measured : Coverage.MeasuredEntry ref.entry := by
    first | exact mi.pid1Ctx.pending (issued.parent ▸ found) ph
          | simpa only [ph] using mi.pid1Ctx _ (issued.parent ▸ found)
  obtain ⟨other, ret', registers, _⟩ := measured
  have same : pc = other := by
    have eq := congrArg (fun x : BitVec 64 => x - 2) (ret.symm.trans ret')
    change pc + 2 - 2 = other + 2 - 2 at eq
    simpa only [BitVec.add_sub_cancel] using eq
  rw [← same, ← num, ← args] at registers
  have row := registers.row
  rw [nr] at row
  have sites : ∀ p ∈ Coverage.syscallRows, p.2 = 2 →
      p.1 = 0x400386 ∨ p.1 = 0x4003a6 ∨ p.1 = 0x4003c6 ∨ p.1 = 0x4003e6 := by decide +kernel
  have pcE : issue.before.RIP.toNat = 0x4003e6 := by
    rw [ip]
    rcases sites _ row rfl with e | e | e | e
    · exact absurd siteI (openSiteNotCleanup_of parts source active (by rw [ip]; exact .inl e))
    · exact absurd siteI (openSiteNotCleanup_of parts source active (by rw [ip]; exact .inr (.inl e)))
    · exact absurd siteI (openSiteNotCleanup_of parts source active (by rw [ip]; exact .inr (.inr e)))
    · exact e
  -- Copy (Machine/ModelFiles.lean, `pendingCreator`): the entry was issued at `issue.before`.
  have issuedP : Pid1Phase.Issued issue.before ref.entry := by
    rcases Census.pid1_run_row_or_syscall source active (run ▸ span.step) with ordinary |
      ⟨t, entry, hit, isd, data⟩
    · obtain ⟨_, hit, saved⟩ := span.after
      exact (span.before ⟨_, ordinary.task ▸ hit, saved⟩).elim
    · obtain ⟨t', hit', after | ⟨_, after⟩⟩ := span.after
      · cases Option.some.inj (hit'.symm.trans hit)
        cases Task.Phase.syscall.inj (after.symm.trans isd)
        exact data
      · cases Option.some.inj (hit'.symm.trans hit)
        rw [isd] at after
        contradiction
  obtain ⟨_, _, _, _, regs⟩ := registersAtIssue (b := (0x4003e6, Wrappers.pre4003e6))
    (by decide +kernel) source srcF.extra.transfers srcF.prefixMachine active pcE
  have argsI : c.args = Engine.syscallArguments (LinuxUser.Machine.ThreadContext.capture issue.before) :=
    args.trans issuedP.arguments
  have a1 : c.args.arg1 = issue.before.regValue .rdi := by
    rw [argsI]; exact ReqArm.capture_get _ _
  have a2 : c.args.arg2 = issue.before.regValue .rsi := by
    rw [argsI]; exact ReqArm.capture_get _ _
  have a3 : c.args.arg3 = issue.before.regValue .rdx := by
    rw [argsI]; exact ReqArm.capture_get _ _
  refine ⟨a1.trans (regs .rdi), a2.trans (regs .rsi), open_mode_zero (a3.trans (regs .rdx))⟩

end Sub.Pid1OpenSites.Launch
end ProvableZdr.Gate.Proof
