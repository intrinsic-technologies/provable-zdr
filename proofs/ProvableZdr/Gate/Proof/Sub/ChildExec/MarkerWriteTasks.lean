import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWriteGrowth
import ProvableZdr.Gate.Contracts.Cleanup.OpenEvents

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers

/-- Adding a byte in a one-byte pipe write keeps the task table throughout the write pass. -/
private theorem pipe_write_tasks {file opened id buffer count} {ctx last : Context} {out : Outcome}
    (ran : (Pipe.write file opened id buffer count).run ctx = .ok (out, last)) (one : count = 1)
    {byte : UInt8} (absent : byte ∉ pbytes ctx.kernel id) (added : byte ∈ pbytes last.kernel id) :
    last.kernel.tasks = ctx.kernel.tasks := by
  subst count
  unfold Pipe.write at ran
  dsimp only at ran
  split at ran
  · cases ran
    exact rfl
  · exact ((writePass_post _ _ _ _ _ _ _ ran).2 maxRw_one byte absent added).2.2

/-- Decode the description used by the scalar write, and use pipe growth to select the
pipe arm of the file operations. -/
private theorem write_body_tasks (args : Files.Write.Arguments) {ctx last : Context} {out : Outcome}
    (ran : (Files.Write.execute args).run ctx = .ok (out, last)) (one : args.count = 1)
    {id : PipeId} {byte : UInt8} (absent : byte ∉ pbytes ctx.kernel id)
    (added : byte ∈ pbytes last.kernel id) : last.kernel.tasks = ctx.kernel.tasks := by
  unfold Files.Write.execute at ran
  obtain ⟨s0, c0, g0, r0⟩ := run_bind_ok ran
  obtain ⟨rfl, rfl⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWriteGrowth
    ProvableZdr.Gate.Proof.Quiet.Handlers.run_get_eq) g0
  obtain ⟨table, c1, g1, r1⟩ := run_bind_ok r0
  obtain ⟨rfl, _⟩ := Transfers.run_getFileTable g1
  obtain ⟨space, c2, g2, r2⟩ := run_bind_ok r1
  obtain ⟨rfl, _⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWriteGrowth
    ProvableZdr.Gate.Proof.Quiet.Handlers.run_space) g2
  obtain ⟨o, c3, g3, r3⟩ := run_bind_ok r2
  obtain ⟨rfl, _⟩ := descriptorContext_ctx g3
  cases o with
  | none => cases r3; rfl
  | some d =>
    obtain ⟨check, c4, g4, r4⟩ := run_bind_ok r3
    have same : c4.kernel = c3.kernel := reads_checkWrite _ _ _ _ g4
    cases check with
    | error v => cases r4; rw [same]
    | ok access =>
      have no : byte ∉ pbytes c4.kernel id := same.symm ▸ absent
      have target := writePipe?_eq ((fileOpsWrite_post d space _ _ access same r4) id byte no added).1
      unfold Files.FileOperations.write at r4
      dsimp only at r4
      split at r4 <;> try (exfalso; grind only)
      rename_i dest found
      have eq : dest = id := OpenTarget.pipe.inj (found.symm.trans target)
      subst dest
      simp only [pure_bind] at r4
      exact (pipe_write_tasks r4 one no added).trans (congrArg KernelData.tasks same)

/-- A dispatched one-byte scalar write that added a new pipe byte keeps the source task
table, including through stack growth and the final driver sweep. -/
theorem marker_write_tasks {k : KernelData} {raw : RawArguments} {answers cpu} {r : Syscalls.Result}
    (ran : Syscalls.execute k 1 raw answers cpu = .ok r) (one : raw.arg3 = 1)
    {id : PipeId} {byte : UInt8} (absent : byte ∉ pbytes k id) (added : byte ∈ pbytes r.kernel id) :
    r.kernel.tasks = k.tasks := by
  have route : catalog.lookup (1 : BitVec 64) =
      some (fun args => growingStacks (Files.Write.execute (.decode args))) := rfl
  obtain ⟨last, body, pipes⟩ := Quiet.Handlers.dispatch_run route ran
  obtain ⟨sameLast, sameBody, _, tasks, _⟩ := Cleanup.OpenEvents.dispatch_outcome_release route ran
  cases Prod.mk.inj (Except.ok.inj (body.symm.trans sameBody)) |>.2
  have post := Contracts.Attempt.growing_stacks_post (Files.Write.execute (.decode raw))
    (fun u => u.pipes = k.pipes ∧ u.tasks = k.tasks)
    (fun _ u => byte ∈ pbytes u id → u.tasks = k.tasks)
    (fun source _ _ held exec yes =>
      (write_body_tasks _ exec one (by rwa [pbytes_congr held.1]) yes).trans held.2)
    (by intro kk sp a n perm kind held; unfold StackGrowth.grow; split <;> exact held)
    (ctx := { kernel := k, answers, cpu }) ⟨rfl, rfl⟩ body
  exact tasks.trans (post (by rwa [← pbytes_congr pipes]))

end ProvableZdr.Gate.Proof.Sub.ChildExec
