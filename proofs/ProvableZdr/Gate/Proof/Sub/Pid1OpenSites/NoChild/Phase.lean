import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.PathA
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.PathB
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.ReplyOffset
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.PrepFlag

/-! # `NoChildPhase`: the session's phase at the no-child join 0x403a61

The last PID-1 instruction before a selected state at 0x403a61 is one of its two conditional
branches (`noChild_source`):

* the `jne` at 0x40379f (preparation failed): landing on the target means ZF = 0, and
  `prepFailed_session` (path A) gives `.waitingToReply` with the not-started reply sealed;
* the `js` at 0x4037ad (fork failed): landing on the target means SF = 1; 0x403a61 lies outside
  every child window, so no child is outstanding, and `forkFailed_session` (path B) gives the
  same phase.

The branch keeps the kernel data and the edges after it are passive, so the monitor at the join
is the monitor at the branch (`session_after_jump`).

Path A rests on two facts of the preparation region, kept as premises of `noChildPhase_of`:
F1 `PrepFlagAtRead` and F2 `ReplyOffsetAtSpill` (`NoChild/Facts.lean`). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Seal-site's `Sub.SealSite.Plain.NoChildPhase`, restated with the identical body. -/
def NoChildPhase : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → Control.selected s →
    s.RIP = 0x403a61 → ∃ keys i r f, (monAt installed h).session.phase = .waitingToReply keys i r f ∧
      sealRep keys i (frameOf .notStarted .empty) = some f

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov X86 X86Proofs Receive

/-- The no-child join, from source facts at every reached state and the two preparation facts. -/
theorem noChildPhase_of (source : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (flagged : PrepFlagAtRead) (offset : ReplyOffsetAtSpill) : Launch.NoChildPhase := by
  intro h s w inv sel pc
  have src := source inv
  obtain ⟨pre,e,idle,_,i,split,before,run,on,step,ext,landed,quiet,origin⟩ := noChild_source inv src sel pc
  have srcE := sourceFacts_at src split
  have m := before.endpoint.refined.machine
  have transfer (soloE : Solo pid1 e.before)
      (phaseE : ∃ keys i r f, (monAt installed pre).session.phase = .waitingToReply keys i r f ∧
        sealRep keys i (frameOf .notStarted .empty) = some f) :
      ∃ keys i r f, (monAt installed h).session.phase = .waitingToReply keys i r f ∧
        sealRep keys i (frameOf .notStarted .empty) = some f := by
    obtain ⟨sess,_,_⟩ := session_after_jump inv split run (by rw [ext])
      (soloE.of_tables (by unfold KernelTables; rw [ext])) (fun x mem => (quiet x mem).1)
    rw [sess]; exact phaseE
  rcases origin with jne | js
  · obtain ⟨_,_,_,toPC⟩ := jumpForm_step_exact (.jcc32 5 0x2bc) m on (by rw [jne]; decide) (by rw [jne]; decide)
      (by rw [jne]; decide +kernel) step
    dsimp only at toPC
    have taken : (StatusFlags.ofRFLAGS e.before.RFLAGS).ZF = false := by
      split at toPC
      · rename_i holds
        have ne : (!(StatusFlags.ofRFLAGS e.before.RFLAGS).ZF) = true := holds
        simpa using ne
      · rw [landed,jne] at toPC
        exact absurd toPC (by decide)
    obtain ⟨soloE,phaseE⟩ := prepFailed_session before srcE flagged offset on jne taken
    exact transfer soloE phaseE
  · obtain ⟨_,_,_,toPC⟩ := jumpForm_step_exact (.jcc32 8 0x2ae) m on (by rw [js]; decide) (by rw [js]; decide)
      (by rw [js]; decide +kernel) step
    dsimp only at toPC
    have taken : (StatusFlags.ofRFLAGS e.before.RFLAGS).SF = true := by
      split at toPC
      · rename_i holds
        exact holds
      · rw [landed,js] at toPC
        exact absurd toPC (by decide)
    have endEmpty : outstandingChild h = none := by
      cases child : outstandingChild h with
      | none => rfl
      | some tid =>
        have window := inv.endpoint.refined.lifetime.parent tid child sel.1 sel.2
        rw [pc] at window
        exact absurd window (by decide +kernel)
    have vis : VisibleAll (e :: idle) := by
      intro x mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact visible_selected on
      · exact ⟨_,(quiet x later).2.1⟩
    have child : outstandingChild pre = none := by
      rw [← outstanding_visible_suffix (pre := pre) vis,← split]; exact endEmpty
    obtain ⟨soloE,phaseE⟩ := forkFailed_session before srcE child on js taken
    exact transfer soloE phaseE

/-- The no-child join from the main proof's source facts. F1 is `prepFlagAtRead` (`NoChild/PrepFlag.lean`);
F2 comes from the kept row of CONFIG+0x30 (`replyOffsetAtSpill`), which leaves the call
disjointness `ReplyOffsetApart`. -/
theorem noChildPhase (apart : ReplyOffsetApart) : Launch.NoChildPhase :=
  noChildPhase_of (fun inv => inv.sourceFacts) prepFlagAtRead (replyOffsetAtSpill apart)

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
