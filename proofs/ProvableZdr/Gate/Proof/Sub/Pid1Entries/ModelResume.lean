import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelFile
import ProvableZdr.Gate.Proof.Machine.CallPolicyVsock
import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop

/-! # A resumed PID 1 call cannot write the model file

The retained wait determines the open description on a resume. The pipe and socket
classification below is the source-local part of `Files.ModelWrite.resume_target`;
its module also imports the completed machine induction.
-/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude

namespace ModelFile
private theorem pipeTarget {k : KernelData} {id f}
    (valid : (k.openFiles.openFiles.get? id).any (fun opened => opened.target.testPipe matches .is _) = true)
    (hit : k.openFiles.openFiles.get? id = some f) : ∃ p, f.target = .pipe p := by
  rw [hit] at valid
  simp only [Option.any_some] at valid
  cases kind : f.target <;> simp [kind, OpenTarget.testPipe] at valid ⊢

/-- The description a PID-1 retry retains is a pipe or a socket, never a
regular file. This is `CallPolicy.resumeWrite` with its target stated. -/
theorem resume_target {s u : KernelState} {ans es c f} (mi : MachineInv s)
    (step : Engine.step P s (.resume pid1 ans) = .next u es)
    (call : (Edge.mk s (.resume pid1 ans) u es).call = some c)
    (file : (Edge.mk s (.resume pid1 ans) u es).callFile c = some f) :
    (∃ p, f.target = .pipe p) ∨ ∃ sock, f.target = .socket sock := by
  obtain ⟨_, task, entry, wait, found, phase, _⟩ := Contracts.Attempt.call_resume rfl call
  obtain ⟨_, facts⟩ := mi.procs
  have gate := facts.waits pid1 task entry wait found phase
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp facts.tasks).2
    (pid1, task) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  have valid : s.external.taskWaitValid wait = true := by
    simpa only [phase] using (Bool.and_eq_true_iff.mp row).2
  have retained : wait.references.head?.bind s.external.openFiles.openFiles.get? = some f := by
    simpa only [Edge.callFile, found, Task.heldWait, phase, Option.bind_eq_bind, Option.bind_some] using file
  have finish {id} (held : s.external.openFiles.openFiles.get? id = some f)
      (hasPipe : (s.external.openFiles.openFiles.get? id).any
        (fun opened => opened.target.testPipe matches .is _) = true) :
      (∃ p, f.target = .pipe p) ∨ ∃ sock, f.target = .socket sock := .inl (pipeTarget hasPipe held)
  cases wait <;> try contradiction
  all_goals first
    | exact finish retained valid
    | exact finish retained (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp valid).1).1).1
    | solve | cases retained
    | skip
  case socket w =>
    cases w <;> try contradiction
    rcases CallPolicy.vsockWrite mi step found phase file with sock | ⟨child,_⟩
    · exact .inr sock
    · exact (child rfl).elim

end ModelFile

theorem pid1ModelResumes_holds : Pid1ModelResumes := by
  intro h s w u es tid ans inv src step writer
  obtain ⟨c, call, pid, shape⟩ := writer
  obtain ⟨who, t, entry, wait, found, phase, number, _⟩ :=
    Contracts.Attempt.call_resume rfl call
  have eq : tid = pid1 := who.symm.trans pid
  subst eq
  exfalso
  rcases shape with ⟨nr, _⟩ | ⟨_, f, file, target⟩
  · exact src.extra.stop.pid1_open_not_blocked found phase (number.symm.trans nr)
  · rcases ModelFile.resume_target src.machine step call file with ⟨_, pipe⟩ | ⟨_, sock⟩
    · rw [target] at pipe; cases pipe
    · rw [target] at sock; cases sock

end ProvableZdr.Gate.Proof.Pid1Entries
