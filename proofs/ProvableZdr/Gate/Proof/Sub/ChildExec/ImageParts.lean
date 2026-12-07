import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageStepFrame
import ProvableZdr.Gate.Proof.Machine.Quiet.Exec
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-!
# The per-edge child image frame `ImageStepFrame`

`Invariant` carries `Reached`, so a counterexample must be a reached edge; none exists against
lean-x86:
* tasks appear only by `fork` (`Clone.execute`, `tasks.insert`). PID 1's numbers
  (`Pid1CallRegisters.allowed`), the gate copy's (`childGateNumbers`) and the engine's
  (`Llama2c.allowedNumbers`) contain none of 56/58/435, and only PID 1 has 57. Its successful
  fork returns the TID on the same reply with PID 1 in `.user` (`Pid1SignalsQuiet`: no delivery),
  so `result = some n` and the premise excludes that edge. `TaskLeaders` makes every task a group
  leader, so no `de_thread` takeover and no staged `.exec` (`ChildGateCalls.noExec`);
* an executable is set only by `Execve.complete` of the caller itself (`execveat`, scripts and
  interpreters are gaps; a past-no-return failure runs `fatal`, an `.exits` outcome without an
  image); PID 1 never issues 59 (`ChildGateCalls.init`), the engine cannot (no 59 allowed);
* exit is terminal: only `Exit.advance` writes an exiting phase and keeps `.exiting`; `notify`
  erases the task; `schedule` leaves exiting tasks unchanged; `resume` rejects them;
* `executed` installs the opened file, which is `/engine` (inode 4) on every reached gate copy.

This file reduces the claim to three per-edge parts and closes what needs none of them.
* `TaskFrame`: no task appears at `tid`, and a surviving task keeps its executable or is now in
  exit without inode 4 (exit release drops the space while the task remains). Proved here
  for `schedule`, `run` and `resume` from `KernelFrame.schedule`, `KernelFrame.run` and
  `KernelFrame.resume`; open for `reply` (`ReplyTaskFrame`).
* `ExitingKept`: a task with exit work keeps exit work or departs (`ExitFrame`).
  Open for `schedule`, `run`, `resume` and `reply`; no `KernelFrame` field carries the phase.
* `ExecOutside`: a committed exec of `tid` lands at inode 4, in exit, or with no task
  (`ExecFrame`). Open: the exec path must be carried to the pending `execve` (RDI is the CONFIG
  word at `0x44e018`, loaded at `0x40469a`/`0x4046a2`, which `Config.boot_store 0` sets to
  `0x407105` = `"/engine"`, `child_exec_vectors`), and the root lookup of `/engine` must give
  inode 4 (`Root.lean:60`); `Execve.complete` then installs it.

`network`, `trigger` and `reapExternal` are closed without any of the three.
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ImageParts
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- No task appears at `tid`, and a surviving task keeps its executable, or is now in exit
without the engine image (exit release drops the address space while the task remains). -/
def TaskFrame (e : Edge) (tid : Tid) : Prop :=
  ∀ t, e.after.external.task? tid = some t →
    ∃ old, e.before.external.task? tid = some old ∧
      (childExecutable e.after tid = childExecutable e.before tid ∨
        (∃ w, t.phase = .exiting w) ∧ childExecutable e.after tid ≠ some 4)

/-- Exit is terminal: a task with exit work keeps exit work, or departs. -/
def ExitingKept (e : Edge) (tid : Tid) : Prop :=
  ∀ old work, e.before.external.task? tid = some old → old.phase = .exiting work →
    ∀ t, e.after.external.task? tid = some t → ∃ w, t.phase = .exiting w

/-- A committed exec of `tid` lands outside: at the engine image, in exit, or with no task. -/
def ExecOutside (e : Edge) (tid : Tid) : Prop :=
  executed e tid = true → Extra.ChildTrack.Outside e.after tid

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

theorem executed_nonreply {s d u es tid} (nonreply : ∀ a, d ≠ .reply a) :
    executed ⟨s,d,u,es⟩ tid = false := by
  cases hit : executed ⟨s,d,u,es⟩ tid with
  | false => rfl
  | true =>
    obtain ⟨answers, decided⟩ := Quiet.executed_reply hit
    exact (nonreply answers decided).elim

/-- `ImageStep` from the three parts. Off the exec edge the frame and terminal exit give all
three fields; on it only `ExecOutside` is needed, since an exec needs a task at `tid`. -/
theorem imageStep_of_parts {e : Edge} {tid : Tid}
    (frame : executed e tid = false → TaskFrame e tid)
    (exits : executed e tid = false → ExitingKept e tid)
    (exec : ExecOutside e tid) : Extra.ChildTrack.ImageStep e tid := by
  cases hit : executed e tid with
  | true =>
    refine ⟨fun _ => exec hit, fun _ => .inr hit, fun absent => ?_⟩
    obtain ⟨task, found⟩ := executed_present hit
    rw [absent] at found
    cases found
  | false =>
    have fr := frame hit
    have ex := exits hit
    refine ⟨?_, ?_, ?_⟩
    · rintro (was | done)
      · intro t found
        obtain ⟨old, prior, same | ⟨exiting, _⟩⟩ := fr t found
        · rcases was old prior with image | ⟨work, phase⟩
          · exact .inl (same.trans image)
          · exact .inr (ex old work prior phase t found)
        · exact .inr exiting
      · rw [hit] at done
        cases done
    · intro image
      left
      cases found : e.after.external.task? tid with
      | none => simp [childExecutable, found] at image
      | some t =>
        obtain ⟨_, _, same | ⟨_, not4⟩⟩ := fr t found
        · exact same.symm.trans image
        · exact (not4 image).elim
    · intro absent
      cases found : e.after.external.task? tid with
      | none => rfl
      | some t =>
        obtain ⟨_, prior, _⟩ := fr t found
        rw [absent] at prior
        cases prior

/-! ## Closed decision kinds -/

theorem imageStep_network {s u id event es tid}
    (step : Engine.step P s (.network id event) = .next u es) :
    Extra.ChildTrack.ImageStep ⟨s, .network id event, u, es⟩ tid := by
  obtain ⟨tasks, spaces, _⟩ := network_child_tables step
  have task : u.external.task? tid = s.external.task? tid := by
    simp only [KernelData.task?, tasks]
  have exe : childExecutable u tid = childExecutable s tid := by
    simp only [childExecutable, KernelData.task?, KernelData.space?, tasks, spaces]
  apply imageStep_of_parts
  · intro _ t found
    exact ⟨t, task ▸ found, .inl exe⟩
  · intro _ old work prior phase t found
    change u.external.task? tid = some t at found
    rw [task, prior] at found
    cases found
    exact ⟨work, phase⟩
  · intro hit
    rw [executed_nonreply (fun _ eq => by cases eq)] at hit
    cases hit

theorem trigger_rejected {s u id answers es} (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) : False := by
  rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
  contradiction

theorem reap_rejected {s u pid es} (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) : False := by
  obtain ⟨_, facts⟩ := mi.procs
  rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
  contradiction

/-! ## Task frames of the non-reply decisions -/

theorem taskFrame_schedule {s u t es tid} (mi : MachineInv s)
    (step : Engine.step P s (.schedule t) = .next u es) :
    TaskFrame ⟨s, .schedule t, u, es⟩ tid := by
  intro task found
  have frame := (KernelFrame.schedule mi step).tasks
  obtain ⟨before, prior, fields⟩ := frame.tasks tid task found
  exact ⟨before, prior, .inl (childExecutable_of_task frame.exe found prior fields.1)⟩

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

/-! ## The open parts, stated with the claim's hypotheses -/

/-- OPEN (follow-up (12)): reply edges other than `tid`'s committed exec and a
completed PID-1 fork add no task at `tid`; a surviving task keeps its executable or is in exit
without inode 4. -/
def ReplyTaskFrame : Prop :=
  ∀ {h s w u es answers tid}, Invariant installed h s w → MachineInv s → tid ≠ pid1 →
    Engine.step P s (.reply answers) = .next u es →
    (∀ c n, (Edge.mk s (.reply answers) u es).call = some c → c.tid = pid1 → c.nr = 57 →
      c.result = some n → False) →
    executed ⟨s, .reply answers, u, es⟩ tid = false → TaskFrame ⟨s, .reply answers, u, es⟩ tid

/-- OPEN: exit is terminal on `run`, `schedule`, `resume` and `reply` edges. -/
def ExitFrame : Prop :=
  ∀ {h s w d u es tid}, Invariant installed h s w → MachineInv s → tid ≠ pid1 →
    Engine.step P s d = .next u es → ExitingKept ⟨s, d, u, es⟩ tid

/-- OPEN (the exec path and the install): a committed exec of a non-PID-1 task lands at inode 4,
in exit, or with no task. -/
def ExecFrame : Prop :=
  ∀ {h s w u es answers tid}, Invariant installed h s w → MachineInv s → tid ≠ pid1 →
    Engine.step P s (.reply answers) = .next u es → ExecOutside ⟨s, .reply answers, u, es⟩ tid

/-- The claim from its three open parts. -/
theorem imageStepFrameAt (reply : ReplyTaskFrame) (exit : ExitFrame)
    {h s w d u es tid} (inv : Invariant installed h s w) (mi : MachineInv s) (other : tid ≠ pid1)
    (step : Engine.step P s d = .next u es)
    (noFork : ∀ c n, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False)
    (exec : ∀ {answers}, Engine.step P s (.reply answers) = .next u es →
      ExecOutside ⟨s, .reply answers, u, es⟩ tid) :
    Extra.ChildTrack.ImageStep ⟨s,d,u,es⟩ tid := by
  cases d with
  | network id event => exact imageStep_network step
  | trigger id answers => exact (trigger_rejected mi step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact (reap_rejected mi step).elim
  | schedule t =>
    exact imageStep_of_parts (fun _ => taskFrame_schedule mi step)
      (fun _ => exit inv mi other step)
      (fun hit => by rw [executed_nonreply (fun _ eq => by cases eq)] at hit; cases hit)
  | run i =>
    exact imageStep_of_parts (fun _ => taskFrame_run mi step)
      (fun _ => exit inv mi other step)
      (fun hit => by rw [executed_nonreply (fun _ eq => by cases eq)] at hit; cases hit)
  | resume r answers =>
    exact imageStep_of_parts (fun _ => taskFrame_resume mi step)
      (fun _ => exit inv mi other step)
      (fun hit => by rw [executed_nonreply (fun _ eq => by cases eq)] at hit; cases hit)
  | reply answers =>
    exact imageStep_of_parts (reply inv mi other step noFork)
      (fun _ => exit inv mi other step) (exec step)

theorem imageStepFrame_of_parts (reply : ReplyTaskFrame) (exit : ExitFrame) (exec : ExecFrame) :
    Sub.ChildExec.ImageStepFrame := by
  intro h s w d u es tid inv mi other step noFork
  exact imageStepFrameAt reply exit inv mi other step noFork fun accepted => exec inv mi other accepted

end ProvableZdr.Gate.Proof.Sub.ChildExec.ImageParts
