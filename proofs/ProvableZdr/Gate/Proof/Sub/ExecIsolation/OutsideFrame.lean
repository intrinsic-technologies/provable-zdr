import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Exec
import ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerLifetime
import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkEmpty
import ProvableZdr.Gate.Contracts.Launch.ForkCallOrigin
import ProvableZdr.Gate.Proof.Machine.ChildKept
import ProvableZdr.Gate.Proof.Machine.Quiet.Exec
import ProvableZdr.Gate.Proof.ChildLifetime
import ProvableZdr.Gate.Proof.Machine.Extra

/-! # `OutsideKept` without `Machine.Invariant`

`Machine/Extra/ChildPathProgress.lean` takes
`OutsideKept` inside the induction, so its proof and import closure must avoid
`Machine/Invariant.lean`, `Invariant.sourceFacts` and `Row.holds`. `Sub/ChildExec/ImageParts.lean`
imports `Sub/ChildExec/Reporter.lean`, which imports `Machine.Invariant`. This module therefore
restates the per-edge frame parts it needs, with the same text, over an import closure free of
`Machine.Invariant`:
* `TaskFrame`, `ExitingKept`: definitions adapted from `Sub/ChildExec/ImageParts.lean`, verbatim;
* `taskFrame_schedule`, `taskFrame_run`, `taskFrame_resume`: proofs adapted from the same file;
* `ReplyTaskFrame`, `ExitFrame`: explicit premises
  (`Sub.ChildExec.ImageParts.ReplyTaskFrame` and
  `Sub.ChildExec.ImageParts.ExitFrame`), restated verbatim;
* `pending_inside`, `no_fork`, `outsideKept_of`: adapted from
  `Sub/ChildExecPath/Outside.lean` (`pending_inside`, `no_fork`, `outside_step`).

The reply arm needs no `ExecFrame`: a task outside its gate execution (engine image or exit
work) cannot have a pending `execve` (`pending_inside`), so the edge is not its committed exec.
The fork exclusion of `ReplyTaskFrame` is proved (`no_fork`): a PID-1 `fork` observed on the edge
is either a reply to PID 1's pending `fork`, where the monitor's child index is empty
(`empty_at_pending_fork`), or a resume of a blocked PID 1, whose blocked call is not `fork`
(`Pid1Ctx.blocked_number`). -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation.OutsideFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack

/-- Adapted from `Sub/ChildExec/ImageParts.lean` (`TaskFrame`, verbatim). No task appears at
`tid`, and a surviving task keeps its executable, or is now in exit without the engine image. -/
def TaskFrame (e : Edge) (tid : Tid) : Prop :=
  ∀ t, e.after.external.task? tid = some t →
    ∃ old, e.before.external.task? tid = some old ∧
      (childExecutable e.after tid = childExecutable e.before tid ∨
        (∃ w, t.phase = .exiting w) ∧ childExecutable e.after tid ≠ some 4)

/-- Adapted from `Sub/ChildExec/ImageParts.lean` (`ExitingKept`, verbatim). Exit is terminal: a
task with exit work keeps exit work, or departs. -/
def ExitingKept (e : Edge) (tid : Tid) : Prop :=
  ∀ old work, e.before.external.task? tid = some old → old.phase = .exiting work →
    ∀ t, e.after.external.task? tid = some t → ∃ w, t.phase = .exiting w

/-- Premise: `Sub.ChildExec.ImageParts.ReplyTaskFrame`, restated verbatim. Reply edges other
than `tid`'s committed exec
and a completed PID-1 fork add no task at `tid`; a surviving task keeps its executable or is in
exit without inode 4. -/
def ReplyTaskFrame : Prop :=
  ∀ {h s w u es answers tid}, Invariant installed h s w → MachineInv s → tid ≠ pid1 →
    Engine.step P s (.reply answers) = .next u es →
    (∀ c n, (Edge.mk s (.reply answers) u es).call = some c → c.tid = pid1 → c.nr = 57 →
      c.result = some n → False) →
    executed ⟨s, .reply answers, u, es⟩ tid = false → TaskFrame ⟨s, .reply answers, u, es⟩ tid

/-- Premise: `Sub.ChildExec.ImageParts.ExitFrame`,
restated verbatim. Exit is terminal on `run`, `schedule`, `resume` and `reply`
edges. -/
def ExitFrame : Prop :=
  ∀ {h s w d u es tid}, Invariant installed h s w → MachineInv s → tid ≠ pid1 →
    Engine.step P s d = .next u es → ExitingKept ⟨s, d, u, es⟩ tid

/-- The target of `Machine/Extra/ChildPathProgress.lean:269`,
verbatim: once the child has no user-mode gate execution it never regains one. -/
def OutsideKept : Prop := ∀ {h s w u d es tid}, Invariant installed h s w → SourceFacts h s →
  tid ≠ pid1 → outstandingChild h = some tid → Engine.step P s d = .next u es →
  Outside s tid → Outside u tid

/-! ## Task frames of the non-reply decisions -/

-- Adapted from Sub/ChildExec/ImageParts.lean (`taskFrame_schedule`).
theorem taskFrame_schedule {s u t es tid} (mi : MachineInv s)
    (step : Engine.step P s (.schedule t) = .next u es) :
    TaskFrame ⟨s, .schedule t, u, es⟩ tid := by
  intro task found
  have frame := (KernelFrame.schedule mi step).tasks
  obtain ⟨before, prior, fields⟩ := frame.tasks tid task found
  exact ⟨before, prior, .inl (childExecutable_of_task frame.exe found prior fields.1)⟩

-- Adapted from Sub/ChildExec/ImageParts.lean (`taskFrame_run`).
theorem taskFrame_run {s u i es tid} (mi : MachineInv s)
    (step : Engine.step P s (.run i) = .next u es) :
    TaskFrame ⟨s, .run i, u, es⟩ tid := by
  intro t found
  change u.external.task? tid = some t at found
  rcases (KernelFrame.run mi step).tasks with kept | ⟨id, mid, caller, entry, _, kept, was, endAt⟩
  · obtain ⟨before, prior, fields⟩ := kept.tasks tid t found
    exact ⟨before, prior, .inl (childExecutable_of_task kept.exe found prior fields.1)⟩
  · have look := task?_setTask mid id tid {caller with phase := .syscall entry}
    rw [← endAt] at look
    have spaces : u.external.spaces = mid.spaces := by rw [endAt]; rfl
    by_cases same : id = tid
    · subst same
      have here : u.external.task? id = some {caller with phase := .syscall entry} := by
        rw [look]; simp
      rw [found] at here
      cases here
      obtain ⟨before, prior, fields⟩ := kept.tasks id caller was
      refine ⟨before, prior, .inl ?_⟩
      change ((u.external.task? id).bind (fun t => u.external.space? t.space)).bind (·.executable) =
        ((s.external.task? id).bind (fun t => s.external.space? t.space)).bind (·.executable)
      rw [found, prior]
      simp only [Option.bind_some, KernelData.space?, spaces]
      rw [fields.1]
      exact kept.exe before.space
    · have there : u.external.task? tid = mid.task? tid := by
        rw [look]; simp [same]
      rw [found] at there
      obtain ⟨before, prior, fields⟩ := kept.tasks tid t there.symm
      refine ⟨before, prior, .inl ?_⟩
      change ((u.external.task? tid).bind (fun t => u.external.space? t.space)).bind (·.executable) =
        ((s.external.task? tid).bind (fun t => s.external.space? t.space)).bind (·.executable)
      rw [found, prior]
      simp only [Option.bind_some, KernelData.space?, spaces]
      rw [fields.1]
      exact kept.exe before.space

-- Adapted from Sub/ChildExec/ImageParts.lean (`taskFrame_resume`).
theorem taskFrame_resume {s u r answers es tid} (mi : MachineInv s)
    (step : Engine.step P s (.resume r answers) = .next u es) :
    TaskFrame ⟨s, .resume r answers, u, es⟩ tid := by
  intro t after
  change u.external.task? tid = some t at after
  obtain ⟨_, _, task, _, _, _, _, found, _, rows, _, _⟩ := (KernelFrame.resume mi step).trace
  by_cases same : tid = r
  · subst same
    exact ⟨task, found, .inl (childExecutable_of_task rows.exe after found (rows.self t after).1)⟩
  · obtain ⟨before, was, kept⟩ := rows.others tid t same after
    exact ⟨before, was, .inl (childExecutable_of_task rows.exe after was kept.1)⟩

/-- Adapted from Sub/ChildExec/ImageParts.lean (`imageStep_network`, its task frame). -/
theorem taskFrame_network {s u id event es tid}
    (step : Engine.step P s (.network id event) = .next u es) :
    TaskFrame ⟨s, .network id event, u, es⟩ tid := by
  obtain ⟨tasks, spaces, _⟩ := network_child_tables step
  have task : u.external.task? tid = s.external.task? tid := by
    simp only [KernelData.task?, tasks]
  have exe : childExecutable u tid = childExecutable s tid := by
    simp only [childExecutable, KernelData.task?, KernelData.space?, tasks, spaces]
  intro t found
  exact ⟨t, task ▸ found, .inl exe⟩

/-- Adapted from Sub/ChildExec/ImageParts.lean (`executed_present`). -/
theorem executed_present {e : Edge} {tid : Tid} (hit : executed e tid = true) :
    ∃ task, e.before.external.task? tid = some task := by
  cases found : e.before.external.task? tid with
  | some task => exact ⟨task, rfl⟩
  | none =>
    obtain ⟨answers, decided⟩ := Quiet.executed_reply hit
    obtain ⟨s, d, u, es⟩ := e
    change d = .reply answers at decided
    subst decided
    change s.external.task? tid = none at found
    simp [executed, found, Id.run] at hit

/-! ## The reply arm -/

-- Adapted from Sub/ChildExecPath/Outside.lean (`pending_inside`).
/-- A task outside its gate execution has no pending `execve`. -/
theorem pending_inside {s : KernelState} {tid} (mi : MachineInv s) (other : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 59) :
    ¬ Outside s tid := by
  intro outside
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  rcases outside _ found with engine | ⟨work,exiting⟩
  · have allowed := (mi.childCalls.engine.pending tid other call engine).1.allowed
    rw [number] at allowed; exact absurd allowed (by decide)
  · cases phase.symm.trans exiting

-- Adapted from Sub/ChildExecPath/Outside.lean (`no_fork`, private there).
/-- While `tid` is outstanding, no edge observes a PID-1 `fork`: a reply to PID 1's pending fork
happens with an empty child index, and a resumed blocked PID 1 is not in a fork. -/
theorem no_fork {h s w u d es tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (live : outstandingChild h = some tid) {c : Call}
    (seen : (Edge.mk s d u es).call = some c) (who : c.tid = pid1) (number : c.nr = 57) : False := by
  rcases fork_observation_origin seen who number with ⟨_,_,call,_,nr⟩ | ⟨_,_,_,_,_,found,phase,nr⟩
  · have eq := live.symm.trans (empty_at_pending_fork inv src.machine src.extra.transfers
      src.prefixMachine call (BitVec.eq_of_toNat_eq nr))
    cases eq
  · exact src.machine.pid1Ctx.blocked_number found phase nr

-- Adapted from Sub/ChildExecPath/Outside.lean (`outside_step`).
/-- `OutsideKept` from the reply task frame and terminal exit. -/
theorem outsideKept_of (replies : ReplyTaskFrame) (exits : ExitFrame) : OutsideKept := by
  intro h s w u d es tid inv src other live step was
  have finish (frame : TaskFrame ⟨s,d,u,es⟩ tid) : Outside u tid := by
    intro task found
    obtain ⟨prior,row,same | ⟨gone,_⟩⟩ := frame _ found
    · rcases was _ row with image | ⟨work,phase⟩
      · exact .inl (same.trans image)
      · exact .inr (exits inv src.machine other step prior work row phase task found)
    · exact .inr gone
  cases d with
  | run i => exact finish (taskFrame_run src.machine step)
  | schedule t => exact finish (taskFrame_schedule src.machine step)
  | resume t a => exact finish (taskFrame_resume src.machine step)
  | network id event => exact finish (taskFrame_network step)
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from KernelFrame.accepted src.machine step).elim
  | reply answers =>
    apply finish (replies inv src.machine other step (fun _ _ obs pid nr _ => no_fork inv src live obs pid nr) ?_)
    cases hit : executed ⟨s,.reply answers,u,es⟩ tid with
    | false => rfl
    | true =>
      obtain ⟨t,row⟩ := executed_present hit
      obtain ⟨call,_,_,_,_,nr,_⟩ := KernelFrame.executed_handler src.machine step hit row
      exact (pending_inside src.machine other call nr was).elim

end ProvableZdr.Gate.Proof.Sub.ExecIsolation.OutsideFrame
