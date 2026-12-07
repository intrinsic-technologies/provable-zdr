import ProvableZdr.Gate.Proof.Machine.Quiet.Frame

/-! # The descriptors an executed engine starts with

`ExecStdio` asks that a task whose `execve` takes effect on an edge hold exactly descriptors 0, 1
and 2 afterwards, 0 on one pipe and 1 and 2 on one description of another pipe. It splits in two:

- `ExecSource s tid`, a gate fact at the edge's source: the descriptors of `tid` that survive
  `execve` (`FileTable.closeOnExec`) are exactly these three, on two different pipes, and init is
  alive in another process. The child's `dup2` calls and the close-on-exec flags PID 1 sets give
  it (`ChildGateFds`, the pipe facts at the `pipe2` edge).
- `ExecKeeps`, a model fact about the reply that completes an `execve` (`Syscalls.Execve.complete`,
  then `Engine.completeSyscall`): the task keeps the surviving descriptors, on the same targets.
  While another process is alive, a fatal signal taken after the exec only queues the thread's exit
  (`Syscalls.Exit.fatal` runs no exit stage), so the table survives the edge. -/

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Gate fact at the source of an executing edge. -/
def ExecSource (s : KernelState) (tid : Tid) : Prop :=
  ∃ task table, s.external.task? tid = some task ∧
    s.external.fileTable? task.fileTable = some table ∧
    (∃ init, s.external.task? pid1 = some init ∧ init.process ≠ task.process) ∧
    ∃ input output, table.closeOnExec.descriptors.toList =
        [(0,⟨input,false⟩),(1,⟨output,false⟩),(2,⟨output,false⟩)] ∧
      ∃ a b fin fout, s.external.openFiles.openFiles.get? input = some fin ∧ fin.target = .pipe a ∧
        s.external.openFiles.openFiles.get? output = some fout ∧ fout.target = .pipe b ∧ a ≠ b

/-- Model fact: an edge on which task `tid`'s `execve` takes effect, while init is alive in another
process, leaves `tid` a table with the descriptors of its old one that survive `execve`, on
descriptions with the same targets. -/
def ExecKeepsAt (s : KernelState) : Prop :=
  ∀ answers u es tid task table init, Engine.step P s (.reply answers) = .next u es →
    executed ⟨s,.reply answers,u,es⟩ tid = true →
    s.external.task? tid = some task → s.external.fileTable? task.fileTable = some table →
    s.external.task? pid1 = some init → init.process ≠ task.process →
    ∃ task' table', u.external.task? tid = some task' ∧
      u.external.fileTable? task'.fileTable = some table' ∧
      table'.descriptors.toList = table.closeOnExec.descriptors.toList ∧
      ∀ fd entry, table'.descriptors.get? fd = some entry → ∀ f,
        s.external.openFiles.openFiles.get? entry.openFileId = some f →
        ∃ f', u.external.openFiles.openFiles.get? entry.openFileId = some f' ∧ f'.target = f.target

/-- Only a `reply` executes. -/
theorem executed_reply {e : Edge} {tid : Tid} (hit : executed e tid = true) :
    ∃ answers, e.decision = .reply answers := by
  obtain ⟨before, decision, after, events⟩ := e
  cases decision with
  | reply answers => exact ⟨answers, rfl⟩
  | _ => simp [executed, Id.run] at hit

/-- The exec frame is needed only at this edge’s source state. -/
theorem exec_of_source_at {s d u es} (keeps : ExecKeepsAt s)
    (step : Engine.step P s d = .next u es)
    (source : ∀ tid, executed ⟨s,d,u,es⟩ tid = true → ExecSource s tid) :
    ExecStdio ⟨s,d,u,es⟩ := by
  intro tid hit
  obtain ⟨answers, decided⟩ := executed_reply hit
  change d = .reply answers at decided
  subst decided
  obtain ⟨task, table, found, held, ⟨init, alive, other⟩, input, output, kept, a, b, fin, fout,
    hin, pin, hout, pout, distinct⟩ := source tid hit
  obtain ⟨task', table', found', held', same, targets⟩ :=
    keeps answers u es tid task table init step hit found held alive other
  have entry (fd : DescriptorNumber) (e : DescriptorEntry) (mem : (fd, e) ∈ table'.descriptors.toList) :
      table'.descriptors.get? fd = some e :=
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  rw [same, kept] at entry
  obtain ⟨fin', hin', tin⟩ := targets 0 ⟨input,false⟩ (entry 0 _ (by simp)) fin hin
  obtain ⟨fout', hout', tout⟩ := targets 1 ⟨output,false⟩ (entry 1 _ (by simp)) fout hout
  exact ⟨task', table', input, output, found', held', same.trans kept,
    a, b, fin', fout', hin', tin.trans pin, hout', tout.trans pout, distinct⟩

end ProvableZdr.Gate.Proof.Quiet
