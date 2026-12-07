import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Proof.MachineProcsSleep
import ProvableZdr.Gate.Contracts.Attempt.Wait

namespace ProvableZdr.Gate.Proof.ChildFds
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- The suspended task itself pins the pipe file. This lookup uses no descriptor table. -/
theorem pipeReadFile {s u : KernelState} {tid ans es c t entry w id}
    (mi : MachineInv s) (task : s.external.task? tid = some t)
    (blocked : t.phase = .blocked entry w) (pipe : PipeReadOf w id) :
    ∃ f, (Edge.mk s (.resume tid ans) u es).callFile c = some f ∧
      s.external.openFiles.openFiles.get? id = some f ∧ ∃ p, f.target = .pipe p := by
  obtain ⟨_, facts⟩ := mi.procs
  have valid := (privconst% ProvableZdr.Gate.Proof.MachineProcsSleep
    ProvableZdr.Gate.Proof.Procs.blocked_valid) facts.tasks task blocked
  have head : w.references.head? = some id := by
    rcases pipe with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have present : (s.external.openFiles.openFiles.get? id).any
      (fun f => f.target.testPipe matches .is _) = true := by
    rcases pipe with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact valid
    · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1).1
  obtain ⟨f, opened, kind⟩ : ∃ f, s.external.openFiles.openFiles.get? id = some f ∧
      (f.target.testPipe matches .is _) = true := by
    cases hit : s.external.openFiles.openFiles.get? id with
    | none => rw [hit] at present; cases present
    | some f => exact ⟨f, rfl, by simpa only [hit, Option.any_some] using present⟩
  refine ⟨f, ?_, opened, ?_⟩
  · simpa [Edge.callFile, task, Task.heldWait, blocked, head] using opened
  · cases target : f.target <;> simp [target, OpenTarget.testPipe] at kind ⊢

/-- When the engine's pending read names an open descriptor, the existing child table
classifies the exact file observed by the reply, including on error returns. -/
theorem readReply {s u : KernelState} {ans es c} (mi : MachineInv s)
    (child : c.tid ≠ pid1) (engine : childExecutable s c.tid = some 4)
    (present : ∃ f, descriptorFile? s c.tid (c.args.arg1.setWidth 32).toNat = some f) :
    ∃ f, (Edge.mk s (.reply ans) u es).callFile c = some f ∧
      ChildEngineFile (c.args.arg1.setWidth 32).toNat f := by
  obtain ⟨f, fd⟩ := present
  exact ⟨f, fd, mi.childFds.engine _ _ _ child engine fd⟩

/-- The wait supplies existence. Its association with the issued descriptor supplies
classification through the engine's descriptor table. -/
theorem readResume {s u : KernelState} {ans es c t entry w id}
    (mi : MachineInv s) (child : c.tid ≠ pid1) (engine : childExecutable s c.tid = some 4)
    (task : s.external.task? c.tid = some t) (blocked : t.phase = .blocked entry w)
    (pipe : PipeReadOf w id) (slot : descriptorId s c.tid (c.args.arg1.setWidth 32).toNat = some id) :
    ∃ f, (Edge.mk s (.resume c.tid ans) u es).callFile c = some f ∧
      ChildEngineFile (c.args.arg1.setWidth 32).toNat f := by
  obtain ⟨f, actual, opened, _⟩ := pipeReadFile (u := u) (es := es) (ans := ans) (c := c)
    mi task blocked pipe
  refine ⟨f, actual, mi.childFds.engine _ _ _ child engine ?_⟩
  have held := congrArg (fun oid : Option OpenFileId => oid.bind s.external.openFiles.openFiles.get?) slot
  change _ = s.external.openFiles.openFiles.get? id at held
  simpa [descriptorId, descriptorFile?, Option.bind_assoc] using held.trans opened

/-- The observed retry uses the arguments saved at issue. The pipe wait provides the
live description even if the retried handler returns an errno. -/
theorem readResumeAt {s u : KernelState} {tid ans es c}
    (mi : MachineInv s) (origin : BlockedReadPipe s)
    (observed : (Edge.mk s (.resume tid ans) u es).call = some c)
    (child : c.tid ≠ pid1) (engine : childExecutable s c.tid = some 4) (read : c.nr = 0 ∨ c.nr = 19) :
    ∃ f, (Edge.mk s (.resume tid ans) u es).callFile c = some f ∧
      ChildEngineFile (c.args.arg1.setWidth 32).toNat f := by
  obtain ⟨who, t, entry, w, found, phase, nr, args, _⟩ := Contracts.Attempt.call_resume rfl observed
  subst tid
  obtain ⟨id, pipe, slot⟩ := origin child engine found phase (nr ▸ read)
  exact readResume mi child engine found phase pipe (args ▸ slot)

end ProvableZdr.Gate.Proof.ChildFds
