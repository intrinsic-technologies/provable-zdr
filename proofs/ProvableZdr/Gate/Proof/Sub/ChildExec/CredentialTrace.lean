import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialBirth
import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialMemory
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SetupResumes

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack
open Sub.ChildExecPath Sub.ExecIsolation

private theorem live_of_resume {s tid r} (found : taskResume? s tid = some r) :
    ∃ t, s.external.task? tid = some t ∧ ∀ work, t.phase ≠ .exiting work := by
  cases row : s.external.task? tid with
  | none => simp [taskResume?,row] at found
  | some t =>
    exact ⟨t,rfl,fun work ph => by simp [taskResume?,row,ph] at found⟩

private theorem inside_of_resume {s tid r p j} (mi : MachineInv s) (other : tid ≠ pid1)
    (held : Holds rules tid p (.setup j) s) (found : taskResume? s tid = some r) : ¬ Outside s tid := by
  obtain ⟨t,row,live⟩ := live_of_resume found
  intro outside
  obtain ⟨w,phase⟩ := (outside t row).resolve_left (SetupFrames.setup_gate mi other held.2 found)
  exact live w phase

/-- At every resumable endpoint of this incarnation's setup walk, the child's
own memory still contains the two complete words copied at the recorded fork. -/
theorem ids_along {h s w pre f tail tid p j} (inv : Invariant installed h s w)
    (other : tid ≠ pid1) (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.setup j) s)
    (endResume : ∃ r, taskResume? s tid = some r) (kind : Setresid.Kind) :
    taskBytes s tid (slot kind).toNat (leBytes 8 65534) := by
  generalize tag : Phase.setup j = ph at walk
  induction walk generalizing h w j with
  | born initial =>
    have ⟨⟨_,prior⟩,_⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv inv.sourceFacts cut
    have words := ids_at_birth prior birth (CallSetup.last_segment (cut ▸ inv.reached)).1
    cases kind
    · exact words.2
    · exact words.1
  | @step xs a b e prior ran change held ih =>
    subst b
    cases a with
    | setup k =>
      have hist : h = ((pre ++ [f]) ++ xs) ++ e :: [] := by simp [cut]
      obtain ⟨⟨_,before⟩,src⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
        ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv inv.sourceFacts hist
      have childLive : ∀ i ≤ xs.length, outstandingChild ((pre ++ [f]) ++ xs.take i) = some tid := by
        intro i bound
        have bound' : i ≤ (xs ++ [e]).length := by simp; omega
        simpa only [List.take_append_of_le_length bound] using live i bound'
      obtain ⟨r,shown⟩ := endResume
      obtain ⟨r0,was⟩ := SetupFrames.setup_resumes_closed inv cut (past := xs) (rest := []) rfl
        birth live (live_of_resume shown)
      have bs : ¬ Outside e.before tid := inside_of_resume src.machine other prior.last was
      have us : ¬ Outside e.after tid := inside_of_resume inv.sourceFacts.machine other held shown
      have short : (pre ++ [f]) ++ xs = pre ++ f :: xs := by simp
      have frame := SetupFrame.along_of_exec before src other
        (ForkWordSrc.of_row (Sub.Kept.configSpill_at_fork Pid1Prov.outputSpill))
        (ForkWordSrc.of_row (Sub.Kept.engineWord_at_fork Pid1Prov.outputSpill))
        CompleteNoGrowthProof.execNoGrowth
        (OutsideFrame.outsideKept_of ReplyFrames.replyTaskFrame_closed ExitFrames.exitFrame)
        short birth childLive prior
      have tracked := childLive xs.length (Nat.le_refl _)
      rw [List.take_length] at tracked
      have bytes := step_ids before other tracked bs us ⟨r,shown⟩ (frame.resolve_left bs) prior.last ran
      have prev := ih before short childLive ⟨r0,was⟩ (j := k) rfl
      intro i bound
      exact (bytes kind ⟨i,by simpa [leBytes] using bound⟩).trans (prev i bound)
    | reporter k | engine | engineExit | loaderDeath | killed | reporterExit | retired => cases change

end ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
