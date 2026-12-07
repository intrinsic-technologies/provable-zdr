import ProvableZdr.Gate.Proof.Machine.CallPolicyWrites

namespace ProvableZdr.Gate.Proof.CallPolicy
open Spec Spec.Gate LinuxUser LinuxUserPrelude

private theorem pipeTarget {k : KernelData} {id f}
    (valid : (k.openFiles.openFiles.get? id).any (fun opened => opened.target.testPipe matches .is _) = true)
    (hit : k.openFiles.openFiles.get? id = some f) : ∃ p, f.target = .pipe p := by
  rw [hit] at valid
  simp only [Option.any_some] at valid
  cases kind : f.target <;> simp [kind, OpenTarget.testPipe] at valid ⊢

/-- Among gate waits, only pipe and VSOCK waits retain a file. A live pipe wait identifies its
pipe description by task validity even when the descriptor number has gone out of scope. -/
theorem resumeWrite {s u : KernelState} {tid ans es c} (mi : MachineInv s)
    (call : (Edge.mk s (.resume tid ans) u es).call = some c) {f}
    (file : (Edge.mk s (.resume tid ans) u es).callFile c = some f)
    (socket : ∀ task entry wait, s.external.task? tid = some task →
      task.phase = .blocked entry (.socket (.vsock wait)) → WriteTarget c.tid f.target) :
    WriteTarget c.tid f.target := by
  obtain ⟨_, task, entry, wait, found, phase, _⟩ := Contracts.Attempt.call_resume rfl call
  obtain ⟨_, facts⟩ := mi.procs
  have gate := facts.waits tid task entry wait found phase
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp facts.tasks).2
    (tid, task) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  have valid : s.external.taskWaitValid wait = true := by
    simpa only [phase] using (Bool.and_eq_true_iff.mp row).2
  have retained : wait.references.head?.bind s.external.openFiles.openFiles.get? = some f := by
    simpa only [Edge.callFile, found, Task.heldWait, phase, Option.bind_eq_bind, Option.bind_some] using file
  have finish {id} (held : s.external.openFiles.openFiles.get? id = some f)
      (hasPipe : (s.external.openFiles.openFiles.get? id).any
        (fun opened => opened.target.testPipe matches .is _) = true) : WriteTarget c.tid f.target := by
    obtain ⟨_, kind⟩ := pipeTarget hasPipe held
    simp [WriteTarget, kind]
  cases wait <;> try contradiction
  all_goals first
    | exact finish retained valid
    | exact finish retained (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp valid).1).1).1
    | solve | cases retained
    | skip
  case socket w =>
    cases w <;> try contradiction
    exact socket task entry _ found phase

end ProvableZdr.Gate.Proof.CallPolicy
