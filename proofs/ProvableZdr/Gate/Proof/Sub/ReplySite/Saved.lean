import ProvableZdr.Gate.Proof.Sub.ReplySite.Coverage
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepSite
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseIssue
import ProvableZdr.Gate.Contracts.CallSetup.CallOrigins

namespace ProvableZdr.Gate.Proof.Sub.ReplySite
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Sub.Kept

/-- Among the measured CALL encodings only the release wrapper returns to 0x400f5b. -/
private theorem release_caller {h f} (live : f ∈ callStack h)
    (ret : f.continuation = 0x400f5b) : f.edge.before.RIP = 0x400f56 := by
  obtain ⟨_, _, _, _, _, length⟩ := callStack_origin live
  obtain ⟨row, listed, pc, size⟩ := gateCallSite_of_length length
  have checked : ∀ r ∈ gateCallSites,
      r.pc.add (BitVec.ofNat 64 r.form.length) = 0x400f5b → r.pc = 0x400f56 := by decide +kernel
  exact pc.trans (checked row listed (by simpa only [CallFrame.continuation, pc, ← size] using ret))

/-- A saved PID-1 clock sleep at REP was issued by the release wrapper.
The issue interval preserves the call stack through the pending and blocked states. -/
theorem saved_sleep_span {h s w entry} (inv : Invariant installed h s w)
    (owner : siteAt h s = .reply) (held : Contracts.Reply.SavedEntry s entry)
    (number : (Engine.syscallNumber entry.context).toNat = 230) :
    onSpan h (Pid1Prov.savedIssueContext entry) SealSite.sleepSpan := by
  obtain ⟨task, found, phases⟩ := held
  have mi := reached_machineInv inv
  have measured : Coverage.MeasuredEntry entry := by
    rcases phases with pending | ⟨wait, blocked⟩
    · exact mi.pid1Ctx.pending found pending
    · exact mi.pid1Ctx.blocked found blocked
  obtain ⟨ip, ret, regs, _⟩ := measured
  have row : (ip.toNat, 230) ∈ Coverage.syscallRows := number ▸ regs.row
  have ipNat : ip.toNat = 0x400349 :=
    (by decide +kernel : ∀ x ∈ Coverage.syscallRows, x.2 = 230 → x.1 = 0x400349) _ row rfl
  have atSaved : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400349 := by
    change (entry.returnPoint.rip - 2).toNat = _
    rw [ret]
    change ((ip + 2) - 2).toNat = _
    rw [BitVec.add_sub_cancel, ipNat]
  have held' : Contracts.Reply.SavedEntry s entry := ⟨task, found, phases⟩
  obtain ⟨pre, first, rest, span⟩ := Contracts.Reply.entry_interval inv.reached held'
  obtain ⟨_, prior⟩ := inv_split inv span.split
  obtain ⟨actual, record, returnPC⟩ := span.issuedSaved prior prior.sourceFacts.machine
  have eq : actual = ip := (BitVec.add_left_inj (2 : BitVec 64)).mp (returnPC.symm.trans ret)
  obtain ⟨_, _, selected, pc⟩ := parentInstruction_source record
  have issue : first.before.RIP = 0x400349 := pc.trans (eq.trans (BitVec.eq_of_toNat_eq ipNat))
  have savedSite := (span.site_while_saved held').symm.trans owner
  have transfer : GateTransferCoverage := Coverage.gateTransferCoverage_local
  have kept : Receive.Pid1VisibleKept := @Receive.pid1VisibleKept_closed
  have live : Coverage.Pid1LiveFramesOwn := ZdrInstance.pid1LiveFramesOwn
  have aligned : Receive.Pid1RetAlignedOwn := ZdrInstance.pid1RetAlignedOwn
  have start : Receive.Pid1OnlyStartEntersMain := Census.pid1OnlyStartEntersMain_of_coverage transfer kept @reached_machineInv
  have frames : SealCallerFrames := seal_caller_frames transfer @reached_machineInv kept live aligned
  obtain write | ⟨_, _, f, tail, stack, caller⟩ := sealed_site_issue_frame true @reached_machineInv
    kept (public_machine_returns start live aligned @reached_machineInv) live aligned (frames true)
    prior savedSite selected (by rw [issue]; decide +kernel)
  · rw [issue] at write
    contradiction
  have frame := release_caller (show f ∈ callStack pre by rw [stack]; simp) caller
  refine ⟨?_, ?_, ?_⟩
  · change 0x400330 ≤ (Pid1Prov.savedIssueContext entry).RIP.toNat
    rw [atSaved]; decide
  · change (Pid1Prov.savedIssueContext entry).RIP.toNat ≤ 0x40034b
    rw [atSaved]; decide
  · change [0x400f56] <+: callSites h
    rw [ExecIsolation.SleepSiteProof.stack_of_interval span issue]
    simp [callSites, stack, frame]

end ProvableZdr.Gate.Proof.Sub.ReplySite
