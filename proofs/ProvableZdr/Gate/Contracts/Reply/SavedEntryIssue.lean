import ProvableZdr.Gate.Contracts.Reply.PacketEntry
import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs CallSetup

private theorem saved_before_of_frame {s u : KernelState} {entry : SyscallEntry}
    (frame : Coverage.CtxFrame s u) (saved : SavedEntry u entry) : SavedEntry s entry := by
  obtain ⟨t, found, phase⟩ := saved
  obtain ⟨prev, lookup, kept | ⟨_,parked⟩⟩ := frame.task t found
  · refine ⟨prev, lookup, ?_⟩
    rcases phase with pending | ⟨wait, blocked⟩
    · rw [pending] at kept
      exact kept
    · rw [blocked] at kept
      rcases kept with old | ⟨old,_⟩
      · exact .inr old
      · exact .inl old
  · rcases phase with pending | ⟨wait, blocked⟩ <;> simp_all

/-- Follow the first edge of the saved-entry interval. A kernel frame or ordinary instruction
keeps any pending or blocked entry. Only PID 1's syscall instruction can introduce this one. -/
theorem EntryInterval.issuedSaved {h pre issue delay entry w}
    (span : EntryInterval h entry pre issue delay) (source : Invariant installed pre issue.before w)
    (mi : MachineInv issue.before) :
    ∃ pc, parentInstruction issue = some pc ∧ entry.returnPoint.rip = pc + 2 := by
  have frameFalse (frame : Coverage.CtxFrame issue.before issue.after) : False :=
    span.before (saved_before_of_frame frame span.after)
  have ran := span.step
  cases d : issue.decision with
  | run i =>
    rw [d] at ran
    by_cases selected : Control.selected issue.before
    · rcases Census.pid1_run_row_or_syscall source selected ran with row | ⟨t,held,found,phase,issued⟩
      · obtain ⟨t,found,phase⟩ := span.after
        exact (span.before ⟨t,row.task ▸ found,phase⟩).elim
      · obtain ⟨t',found',same | ⟨wait,blocked⟩⟩ := span.after
        · cases Option.some.inj (found'.symm.trans found)
          cases Task.Phase.syscall.inj (same.symm.trans phase)
          exact ⟨_,by simp [parentInstruction,d,selected.1,selected.2],issued.ret⟩
        · cases Option.some.inj (found'.symm.trans found)
          rw [phase] at blocked
          contradiction
    · exact (frameFalse (Pid1Phase.run_other source mi selected ran)).elim
  | reply a => exact (frameFalse (Pid1Phase.reply source mi (d ▸ ran))).elim
  | resume t a => exact (frameFalse (Pid1Phase.resume source mi (d ▸ ran))).elim
  | schedule t => exact (frameFalse (Pid1Phase.schedule source mi (d ▸ ran))).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal t => exact (Pid1Phase.reapExternal source mi (d ▸ ran)).elim
  | trigger f a => exact (Pid1Phase.trigger source mi (d ▸ ran)).elim
  | network id event =>
    have view := congrArg EngineProjection.EngineSocketView.machine
      (EngineProjection.network_view (d ▸ ran))
    change EngineProjection.withoutNetworkObjects issue.after =
      EngineProjection.withoutNetworkObjects issue.before at view
    obtain ⟨t,found,phase⟩ := span.after
    have same := congrArg (fun s : KernelState => s.external.task? pid1) view
    exact (span.before ⟨t,same ▸ found,phase⟩).elim

end ProvableZdr.Gate.Contracts.Reply

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser CallSetup

/-- The edge that introduces a
saved syscall entry is a PID-1 user instruction two bytes before the entry's
return point. -/
def SavedEntryIssue : Prop :=
  ∀ {h : List Edge} {entry : SyscallEntry} {pre : List Edge} {issue : Edge} {delay : List Edge}
    {s : KernelState} {w : Cursor},
    Invariant installed h s w → Contracts.Reply.EntryInterval h entry pre issue delay →
    ∃ pc, parentInstruction issue = some pc ∧ entry.returnPoint.rip = pc + 2

theorem savedEntryIssue_of_machine
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s) : SavedEntryIssue := by
  intro h entry pre issue delay s w inv span
  obtain ⟨prior, snapshot⟩ := inv.prefix pre.length issue (by simp [span.split])
  have source : Invariant installed pre issue.before prior := by simpa [span.split] using snapshot
  exact span.issuedSaved source (machine source)

end ProvableZdr.Gate.Proof
