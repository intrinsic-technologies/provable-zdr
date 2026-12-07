import ProvableZdr.Gate.Proof.Sub.PreExec.Run
import ProvableZdr.Gate.Proof.Machine.Extra.ChildRunFrameSource
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalDefs

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath CallSetup

namespace Sub.PreExec

/-- The active reporter retains the operands of this particular fork, even when
its saved context is pending or parked. -/
theorem reporterStateAt {h s w tid pre f tail p j} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.reporter j) s) : Outside s tid ∨ ReporterState s tid p := by
  obtain ⟨⟨_,prior⟩,origin⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  have small := (birth.statusFd_bounds prior origin.machine (last_segment (cut ▸ inv.reached)).1).2
  let entry := privconst% ProvableZdr.Gate.Proof.Sub.PreExec.ActiveReporter ProvableZdr.Gate.Proof.Sub.PreExec.enter
  let advance : AdvanceFor ActiveReporter := fun {h s w d u es v tid p j n} =>
    (privconst% ProvableZdr.Gate.Proof.Sub.PreExec.ActiveReporter ProvableZdr.Gate.Proof.Sub.PreExec.advance)
      (write_retry_of_packet marker_retry_packet) (h := h) (s := s) (w := w) (d := d) (u := u) (es := es)
      (v := v) (tid := tid) (p := p) (j := j) (n := n)
  have actual : Outside s tid ∨ ActiveReporter s tid p := by
    refine (privconst% ProvableZdr.Gate.Proof.Sub.PreExec.ReporterHistory
      ProvableZdr.Gate.Proof.Sub.PreExec.archived) (R := ActiveReporter) walk ?_ live birth other small
      (fun {h s w d u es v tid p j pre f tail} => @entry h s w d u es v tid p j pre f tail)
      (fun {h s w d u es v tid p j n} => @advance h s w d u es v tid p j n)
    intro xs e rest split
    have at_ : h = ((pre ++ [f]) ++ xs) ++ e :: rest := by simp [cut,split]
    obtain ⟨⟨v,before⟩,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src at_
    exact ⟨v,before,facts,by simpa [split] using live xs.length (by simp [split]),Contracts.Reply.after_edge inv at_⟩
  exact actual.imp_right And.left

/-- Both executing phases provide the operands expected by the instruction census. -/
theorem runOperands {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : PreExecRunOperands h s := by
  apply preExecRunOperands_of_walks inv src
  · intro tid pre f tail p j other cut birth live walk
    exact (SetupFrame.along_uninterrupted_of_exec inv src other
      (ForkWordSrc.of_row (Kept.configSpill_at_fork Pid1Prov.outputSpill))
      (ForkWordSrc.of_row (Kept.engineWord_at_fork Pid1Prov.outputSpill))
      ExecIsolation.CompleteNoGrowthProof.execNoGrowth outside_kept cut birth live walk).imp_right And.left
  · intro tid pre f tail p j other owner gate cut birth live walk _
    rcases reporterStateAt inv src other cut birth live walk with outside | state
    · rcases outside owner.task (TaskAt.lookup owner.toTaskAt) with image | ⟨_,exiting⟩
      · exact (gate image).elim
      · cases (Procs.user_of_isUser owner.user).symm.trans exiting
    · have row := state.operands.1
      exact ⟨row.memory,row.cpu,row.stack _ (resume_live owner),state.operands.2,
        fun _ => row.session _ (resume_live owner)⟩

end Sub.PreExec

/-- Every measured pre-exec instruction takes an event-free step. A raw trap
would pass through trap delivery, which cannot produce that successor. -/
theorem Sub.PreExec.noTrapOfSource {h s w tid i trap after} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (owner : KernelData.UserExecution s.external tid) (other : tid ≠ pid1) (gate : childExecutable s tid ≠ some 4) :
    Attempt.run P s owner i ≠ .trap trap after := by
  intro trapped
  obtain ⟨image,ready,operands⟩ := Sub.PreExec.runOperands inv src other owner gate
  obtain ⟨u,_,ran,_⟩ := prepared_run inv src.prefixMachine owner (user_execution_lookup owner)
    gate image (ready i) operands
  obtain ⟨_,row,_⟩ := Procs.attempt_trap_phase i owner trapped
  obtain ⟨ref,atRef,_⟩ := taskAt?_of_task? row
  rw [engineStep_trap owner.selected (user_execution_lookup owner) trapped atRef] at ran
  exact trapped_ne_next_nil P after ref trap i.failingFrameGrowths u ran

theorem KfSigkill.preExecNoTrap : KfSigkill.PreExecNoTrap := by
  intro h s w i tid owner trap after inv other gate
  exact Sub.PreExec.noTrapOfSource inv inv.sourceFacts owner other gate

end ProvableZdr.Gate.Proof
