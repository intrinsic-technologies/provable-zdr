import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadRanges

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs X86.UserProcess
open CallSetup Census Census.Prov Pid1Prov Pid1OpenSites.Launch Receive HandlerWalks

/-- Recover the BSS range of the original scalar read from a pending or blocked
entry, including pipe reads made outside the launch phase. -/
theorem savedPipeReadSpan (spill : HandlerWalks.OutputSpill) {h s w task entry} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (found : s.external.task? pid1 = some task)
    (saved : Saved task.phase entry) (number : (Engine.syscallNumber entry.context).toNat = 0) :
    ReadSpan (Engine.syscallArguments entry.context).arg2.toNat (Engine.syscallArguments entry.context).arg3.toNat := by
  obtain ⟨pre,e,tail,interval⟩ := Contracts.Reply.entry_interval inv.reached ⟨task,found,saved⟩
  obtain ⟨v,snapshot⟩ := inv.prefix pre.length e (by simp [interval.split])
  have prior : Invariant installed pre e.before v := by simpa [interval.split] using snapshot
  have before := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.LoopLocal ProvableZdr.Gate.Proof.Pid1Prov.earlierSource) src interval.split
  have measured : Coverage.MeasuredEntry entry := by
    rcases saved with pending | ⟨w,blocked⟩
    · exact src.machine.pid1Ctx.pending found pending
    · exact src.machine.pid1Ctx.blocked found blocked
  obtain ⟨site,rip,regs,_⟩ := measured
  have sites : ∀ x ∈ Coverage.syscallRows, x.2 = 0 → x.1 = 0x4000ce := by decide +kernel
  have atRead : site = 0x4000ce := BitVec.toNat_inj.mp (sites _ regs.row number)
  obtain ⟨ip,record,origin⟩ := interval.issuedSaved prior before.machine
  have ipEq : ip = site := (BitVec.add_left_inj (2 : BitVec 64)).mp (origin.symm.trans rip)
  obtain ⟨inputs,decision,selected,pc⟩ := parentInstruction_source record
  have where_ := pc.trans (ipEq.trans atRead)
  obtain ⟨issued,en,row,phase,operands,_⟩ := stepSpec_of_syscall (pc := 0x4000ce) (by decide +kernel)
    prior selected where_ (decision ▸ interval.step)
  obtain ⟨t,hit,pending | ⟨_,blocked⟩⟩ := interval.after
  all_goals cases Option.some.inj (row.symm.trans hit)
  · cases Task.Phase.syscall.inj (phase.symm.trans pending)
    rw [operands.arguments]
    exact read_span_at_issue spill prior before selected where_
  · rw [phase] at blocked; cases blocked


end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
