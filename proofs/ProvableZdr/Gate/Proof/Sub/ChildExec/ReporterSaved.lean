import ProvableZdr.Gate.Proof.Sub.SealSite.ChildMarkerRetry

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack
open Sub.ChildExecPath Sub.SealSite.ChildGate CallSetup

/-- Before the child exits or changes its image, every reporter phase has its measured frame. -/
theorem reporterOutsideOrState {h s w tid pre f tail p j} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (cut : h = pre ++ f :: tail)
    (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.reporter j) s) :
    Outside s tid ∨ ReporterState s tid p := by
  obtain ⟨⟨_,prior⟩,origin⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  have small := (birth.statusFd_bounds prior origin.machine (last_segment (cut ▸ inv.reached)).1).2
  have sourceAt {xs e rest} (split : tail = xs ++ e :: rest) :
      ∃ w, Invariant installed ((pre ++ [f]) ++ xs) e.before w ∧ SourceFacts ((pre ++ [f]) ++ xs) e.before ∧
        outstandingChild ((pre ++ [f]) ++ xs) = some tid ∧
        ∃ v, Invariant installed (((pre ++ [f]) ++ xs) ++ [e]) e.after v := by
    have at_ : h = ((pre ++ [f]) ++ xs) ++ e :: rest := by simp [cut,split]
    obtain ⟨⟨w,before⟩,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src at_
    exact ⟨w,before,facts,by simpa [split] using live xs.length (by simp [split]),Contracts.Reply.after_edge inv at_⟩
  exact (privconst% ProvableZdr.Gate.Proof.Sub.SealSite.ChildReporterArchive
    ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate.archived) (base := pre ++ [f]) walk (fun split => sourceAt split) (by
      intro xs e rest k split prev
      obtain ⟨_,before,facts,_,_⟩ := sourceAt split
      apply SetupFrame.along_uninterrupted_of_exec before facts other forkSpill forkEngine
        Sub.ExecIsolation.CompleteNoGrowthProof.execNoGrowth outsideKept (by simp) birth _ prev
      intro n le
      simpa only [split,List.take_append_of_le_length le] using live n (by simp [split]; omega))
    other small Sub.ExecIsolation.CompleteNoGrowthProof.execNoGrowth outsideKept markerRetry

/-- Recover the reporter's frame and saved operands at a live or saved context of this fork's child. -/
theorem reporterState {h s w tid pre f tail p j r} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (gate : childExecutable s tid ≠ some 4) (cut : h = pre ++ f :: tail)
    (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.reporter j) s) (saved : taskResume? s tid = some r) :
    ReporterState s tid p := by
  have state := reporterOutsideOrState inv src other cut birth live walk
  rcases state with out | frame
  · cases found : s.external.task? tid with
    | none => simp [taskResume?,found] at saved
    | some t =>
      obtain ⟨work,phase⟩ := (out t found).resolve_left gate
      simp [taskResume?,found,phase] at saved
  · exact frame

/-- Recover the reporter's operands at a live or saved context of this fork's child. -/
theorem reporterSaved {h s w tid pre f tail p j r} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (gate : childExecutable s tid ≠ some 4) (cut : h = pre ++ f :: tail)
    (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.reporter j) s) (saved : taskResume? s tid = some r) :
    SavedOperands s tid p :=
  (reporterState inv src other gate cut birth live walk saved).2.1.2

end ProvableZdr.Gate.Proof.Sub.ChildExec
