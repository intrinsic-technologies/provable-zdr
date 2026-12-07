import ProvableZdr.Gate.Proof.Pid1Prov.IssueCases
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs Contracts.Reply CallSetup Census Census.Prov

/-- All four wait wrappers point at a four-byte local in user space. -/
theorem wait4_status_range_at_issue {h s w} (inv : Invariant installed h s w)
    (past : PriorTransfers h) (archive : FrameArchive h)
    (machines : ∀ e ∈ h, MachineInv e.before)
    (on : Control.selected s) (pc : s.RIP = 0x400270) :
    AddressSpace.isUserRange (Engine.syscallArguments (ThreadContext.capture s)).arg2.toNat 4 = true := by
  obtain ⟨f,top,call,addr⟩ := Pid1Prov.waitStatus_of_table inv past machines on pc
  have sites : ∀ p ∈ gateDirectSources 0x400260,
      p = 0x400446 ∨ p = 0x400643 ∨ p ∈ [0x403895,0x4039c2] := by decide +kernel
  rcases sites _ call with helper | cleanup | direct
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,sp⟩ := requestCallerFrames inv past archive top
      (by rw [helper]; decide) (by rw [helper]; decide) (by rw [helper]; decide +kernel)
    rw [addr,sp,helper]; decide
  · obtain ⟨_,_,_,_,sp⟩ := cleanupCallerFrames inv past archive top
      (by rw [cleanup]; decide) (by rw [cleanup]; decide) (by rw [cleanup]; decide +kernel)
    rw [addr,sp,cleanup]; decide
  · obtain ⟨_,_,prior,_,_,sel⟩ := callerArchive inv past machines (List.mem_of_head? top)
    have bounds : ∀ ip ∈ [0x403895,0x4039c2], 0x4011b1 ≤ ip ∧ ip ≤ 0x4057e4 ∧
        Pid1Prov.waitOffset ip = 0x1e0 := by decide +kernel
    obtain ⟨lo,hi,off⟩ := bounds _ direct
    have sp := prior.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext sel.1 sel.2) (.inl ⟨lo,hi⟩)
    have stack : f.edge.before.regValue .rsp = BitVec.ofNat 64 Control.phaseSP := BitVec.toNat_inj.mp sp
    rw [addr,stack,off]; decide

/-- Transport a register property from the measured wait4 invocation to its saved
entry. Its source includes the table case and the caller's archived frames. -/
theorem wait4_saved_arguments {h s w entry} (inv : Invariant installed h s w) (mi : MachineInv s)
    (archive : FrameArchive h) (past : PriorTransfers h)
    (saved : SavedEntry s entry) (number : Engine.syscallNumber entry.context = 61)
    (property : Syscalls.RawArguments → Prop)
    (atIssue : ∀ {pre v cursor}, Invariant installed pre v cursor → PriorTransfers pre → FrameArchive pre →
      (∀ edge ∈ pre, MachineInv edge.before) → Control.selected v → v.RIP = 0x400270 →
      HoldsAt gateTable pre v (ThreadContext.capture v) →
      property (Engine.syscallArguments (ThreadContext.capture v))) :
    property (Engine.syscallArguments entry.context) := by
  obtain ⟨pre,e,tail,span⟩ := entry_interval inv.reached saved
  obtain ⟨v,snapshot⟩ := inv.prefix pre.length e (by simp [span.split])
  have prior : Invariant installed pre e.before v := by simpa [span.split] using snapshot
  obtain ⟨t,found,waiting⟩ := saved
  have measured : Coverage.MeasuredEntry entry := by
    rcases waiting with pending | ⟨w,blocked⟩
    · exact mi.pid1Ctx.pending found pending
    · exact mi.pid1Ctx.blocked found blocked
  obtain ⟨site,ret,regs,_⟩ := measured
  have siteEq : site = 0x400270 := by
    have row := regs.row
    rw [number] at row
    have uniq : ∀ x ∈ Coverage.syscallRows, x.2 = 61 → x.1 = 0x400270 := by decide +kernel
    exact BitVec.toNat_inj.mp (uniq _ row rfl)
  obtain ⟨ip,record,origin⟩ := span.issuedSaved prior (archive pre e tail span.split).1
  have eq : ip = site := (BitVec.add_left_inj (2 : BitVec 64)).mp (origin.symm.trans ret)
  obtain ⟨inputs,run,selected,pc⟩ := parentInstruction_source record
  have atWait := pc.trans (eq.trans siteEq)
  have preFrame : FrameArchive pre := fun front x rest split =>
    archive front x (rest ++ e :: tail) (by simp [span.split,split])
  have prePast : PriorTransfers pre := fun {front x rest} split =>
    past (pre := front) (post := rest ++ e :: tail) (by simp [span.split,split])
  have machines : ∀ x ∈ pre, MachineInv x.before := by
    intro x mem
    obtain ⟨before,after,split⟩ := List.append_of_mem mem
    exact (preFrame before x after split).1
  obtain ⟨actual,en,row,phase,issued,_⟩ := stepSpec_of_syscall (pc := 0x400270) (by decide +kernel)
    prior selected atWait (run ▸ span.step)
  obtain ⟨t,hit,pending | ⟨_,blocked⟩⟩ := span.after
  all_goals cases Option.some.inj (row.symm.trans hit)
  · cases Task.Phase.syscall.inj (phase.symm.trans pending)
    rw [issued.arguments]
    exact atIssue prior prePast preFrame machines selected atWait
      (Pid1Prov.issueTable_of_parent prior prePast machines selected (atWait ▸ (by decide))
        (by rw [atWait]; decide))
  · rw [phase] at blocked; cases blocked

theorem saved_wait4_status_range {h s w entry} (inv : Invariant installed h s w) (mi : MachineInv s)
    (archive : FrameArchive h) (past : PriorTransfers h)
    (saved : SavedEntry s entry) (number : Engine.syscallNumber entry.context = 61) :
    AddressSpace.isUserRange (Engine.syscallArguments entry.context).arg2.toNat 4 = true :=
  wait4_saved_arguments inv mi archive past saved number (fun raw => AddressSpace.isUserRange raw.arg2.toNat 4 = true) (fun inv past ar machines on pc _ =>
    wait4_status_range_at_issue inv past ar machines on pc)

/-- Supplier premise for the PID selector at the measured wait4 instruction. -/
def Wait4NotAnyAtIssue : Prop :=
  ∀ {h s w}, Invariant installed h s w → PriorTransfers h → FrameArchive h →
    (∀ edge ∈ h, MachineInv edge.before) → Control.selected s → s.RIP = 0x400270 →
    HoldsAt gateTable h s (ThreadContext.capture s) →
    ((Engine.syscallArguments (ThreadContext.capture s)).arg1.setWidth 32).toInt ≠ -1

theorem wait4_not_any_at_block (selector : Wait4NotAnyAtIssue) {h s w answers cpu result}
    (inv : Invariant installed h s w) (mi : MachineInv s) (archive : FrameArchive h) (past : PriorTransfers h)
    (call : KernelData.PendingSyscall s.external pid1) (number : Engine.syscallNumber call.entry.context = 61)
    (_ran : Syscalls.execute s.external 61 (Engine.syscallArguments call.entry.context) answers cpu = .ok result)
    (_blocked : result.outcome = .blocked) :
    ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toInt ≠ -1 := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  exact wait4_saved_arguments inv mi archive past ⟨_,found,.inl phase⟩ number
    (fun raw => (raw.arg1.setWidth 32).toInt ≠ -1) (fun a b c d e f g => selector a b c d e f g)

end ProvableZdr.Gate.Proof.Extra.KernelStop
