import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalHandlers
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalStage
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalEdges
import ProvableZdr.Gate.Proof.Machine.Fields.MasksResume
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrack
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe
import ProvableZdr.Gate.LinuxLemmas.ResumeCurrent

/-! # Resume edges keep the child's statuses, and `StatusStep`

A resume of PID 1 is `resume_pid1_status`. A resume of any other task resumes the child (the
domain). Before its exec the child blocks only in its `pause` or in the `write` of its status byte
(`ChildTrack.childWait_of_blocked`), and the pipe of that write has a reader (`ChildWriteReader`).
The walk is the main proof's resume walk (`Frame.Publication.resume_rows`: `traced`, `body_rows`) with
`ConditionalStep L tid` in place of `Rows`:

* the selection of the child, its recorded return, the restored selection and the release of the
  wait keep the task and group tables, or update the child's phase only;
* `pause` changes nothing; the interrupted write is a setter frame; the retried write runs
  `Pipe.writePass` with a reader, where no signal is sent (`GioChild.writePassReader`).

No exit is emitted on a resume edge (`resume_kill`), and a resume is no reply, so no loader death. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open ProvableZdr.Gate.Proof ProvableZdr.Gate.Proof.Files.WriteActions

/-- The pipe of a write wait, if open, has a reader. -/
def WaitReader (k : KernelData) (w : Wait) : Prop :=
  ∀ f b n done, w = .pipeWrite f b n done → ∀ file id, k.openFiles.openFiles.get? f = some file →
    file.target = .pipe id → k.pipeHasReader id = true

theorem WaitReader.congr {k u : KernelData} {w : Wait} (files : u.openFiles = k.openFiles)
    (pipes : u.pipes = k.pipes) (old : WaitReader k w) : WaitReader u w := by
  intro f b n done eq file id got target
  rw [pipeHasReader_congr files pipes]
  rw [files] at got
  exact old f b n done eq file id got target

/-- Copy of `ChildResume.lean`'s private `getPipe_run`, with the kept context. -/
theorem getPipe_facts {file : OpenFileId} {ctx mid : Context} {opened : OpenFile} {id : PipeId}
    (ran : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) file).run ctx =
      .ok ((opened, id), mid)) :
    ctx.kernel.openFiles.openFiles.get? file = some opened ∧ opened.target = .pipe id ∧ mid = ctx := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  intro ran
  have tail := Transfers.run_get_bind ran
  clear ran
  try dsimp only at tail
  split at tail
  · rename_i held present
    split at tail
    · rename_i pipe tested
      cases tail
      refine ⟨present, ?_, rfl⟩
      cases target : opened.target <;> simp [OpenTarget.testPipe, target] at tested
      rw [tested]
    · cases tail
    · cases tail
  · cases tail

/-- A retried pipe write of the selected child, on a pipe with a reader, keeps its statuses. -/
theorem resumeWrite_good {L : ExitConditions} {tid : Tid} (file : OpenFileId) (buffers : List UserBuffer)
    (count written : Nat) {c last : Context} {out}
    (selected : c.kernel.current = some tid) (ready : Files.DeliveryReady c.kernel)
    (reader : ∀ opened id, c.kernel.openFiles.openFiles.get? file = some opened →
      opened.target = .pipe id → c.kernel.pipeHasReader id = true)
    (ran : (Pipe.resumeWrite file buffers count written).run c = .ok (out, last)) :
    ConditionalStep L tid c.kernel last.kernel := by
  unfold Pipe.resumeWrite at ran
  obtain ⟨⟨opened, id⟩, c1, got, tail⟩ := run_bind_ok ran
  obtain ⟨present, target, rfl⟩ := getPipe_facts got
  try dsimp only at tail
  exact (GioChild.writePassReader (L := L) (tid := tid) _ _ _ _ _ _ _
    ⟨ConditionalStep.refl _, IOBase.start selected ready⟩ (reader opened id present target) tail).good

/-- The chosen body of the child's `pause` or status write keeps its statuses. -/
theorem body_good {L : ExitConditions} {tid : Tid} {base : KernelData} {t e wait body} {c mid : Context} {out}
    (kind : wait = .pause ∨ ∃ f b n done, wait = .pipeWrite f b n done)
    (reader : WaitReader c.kernel wait)
    (selected : c.kernel.current = some tid) (ready : Files.DeliveryReady c.kernel)
    (pick : Resume.ChosenBody tid t e wait body) (prior : ConditionalStep L tid base c.kernel)
    (ran : body.run c = .ok (out, mid)) : ConditionalStep L tid base mid.kernel := by
  rcases kind with rfl | ⟨f, b, n, done, rfl⟩
  · cases pick <;> rename_i eq <;> cases eq <;> cases ran <;> exact prior
  · cases pick with
    | signal eq => cases eq
    | interrupt eq =>
      cases eq
      exact prior.trans (ConditionalStep.setter (SetterFrame.PipeIO.interrupt_write _ _ ran))
    | retry eq =>
      cases eq
      exact prior.trans (resumeWrite_good _ _ _ _ selected ready
        (fun opened id got target => reader f b n done rfl opened id got target) ran)

theorem good_started_work {t : Task} {e w} (phase : t.phase = .blocked e w) :
    ({t with phase := .syscall e} : Task).exitWork = t.exitWork := by
  simp [Task.exitWork, phase]

/-- The recorder rewrites the caller's phase without checking it (lean-x86); a caller that is not
exiting keeps having no exit work (`LinuxLemmas.ResumeCurrent.returns_live`). -/
theorem good_returned_work {task : Task} {entry wait value} (live : task.exitWork = none) :
    (Resume.returnedTask task entry wait value).exitWork = task.exitWork := by
  rw [live]
  unfold Resume.returnedTask
  cases Errno.restartCode? value <;> first | rfl | simp [Task.exitWork]

/-- The selected task of the resumed call's start is the caller in its syscall phase: no exit work. -/
theorem started_live {k : KernelData} {tid : Tid} {t : Task} {e : SyscallEntry} :
    ∀ t', (Resume.started k tid t e).currentTask? = some t' → t'.exitWork = none := by
  intro t' cur
  have eq : some ({t with phase := .syscall e} : Task) = some t' := by
    rw [← cur]
    change _ = (some tid).bind _
    simp [Resume.started, task?_setTask]
  cases eq
  rfl

/-- One traced resume step of the child keeps its statuses. -/
theorem traced_good {L : ExitConditions} {tid : Tid} {base k u : KernelData} {t : Task} {e wait}
    (prior : ConditionalStep L tid base k) (ready : Files.DeliveryReady k) (socks : OnlyVsockSockets k)
    (row : k.task? tid = some t) (phase : t.phase = .blocked e wait) (gate : GateWait wait)
    (kind : wait = .pause ∨ ∃ f b n done, wait = .pipeWrite f b n done)
    (reader : WaitReader k wait)
    (trace : Resume.RetryTrace k u tid t e wait) : ConditionalStep L tid base u := by
  cases trace with
  | @intro body c mid out committed es pick src ran rec release =>
    have start : ConditionalStep L tid base (Resume.started k tid t e) :=
      (prior.trans (ConditionalStep.tables (u := {k with current := some tid}) rfl rfl)).trans
        (ConditionalStep.set (k := {k with current := some tid}) row _ (good_started_work phase) rfl)
    have prepared : Files.DeliveryReady c.kernel := src ▸
      (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.started_ready) row ready
    have selected : c.kernel.current = some tid := by rw [src]; rfl
    have reader' : WaitReader c.kernel wait := WaitReader.congr (by rw [src]; rfl) (by rw [src]; rfl) reader
    have acted := body_good kind reader' selected prepared pick (src ▸ start) ran
    have license := (privconst% ProvableZdr.Gate.Proof.Machine.Fields.MasksResume
      ProvableZdr.Gate.Proof.MaskSteps.release_ok) gate pick prepared (src ▸ socks) ran
    have recorded : ConditionalStep L tid base committed := by
      cases rec with
      | returns tid' task value current hit =>
        have live := LinuxLemmas.ResumeCurrent.returns_live gate pick.chosen
          (fun t' cur => started_live t' (src ▸ cur)) ran
        have alive : task.exitWork = none :=
          live task (by simp only [KernelData.currentTask?, current, Option.bind_some, hit])
        exact acted.trans (ConditionalStep.set hit _ (good_returned_work alive) rfl)
      | blocked | exits => exact acted
    let final := {committed with current := Resume.restoredSelection k committed out}
    have moved : Resume.ReleaseOk wait.references final :=
      (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.ReleaseOk.moved) license
        (by cases rec <;> rfl) (by cases rec <;> rfl)
    have order : Resume.ReleaseOk (wait.releaseOrder final.openFileHeld) final := by
      rcases moved with vsock | plain
      · exact .inl vsock
      · exact .inr (fun f mem => plain f
          ((privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.releaseOrder_sub) gate _ mem))
    have quiet := Resume.releaseMany order release
    exact (recorded.trans (ConditionalStep.tables (u := final) rfl rfl)).trans
      (ConditionalStep.tables quiet.tasks quiet.processes)

/-- A resume whose resumed Walk.task is the child, blocked in its `pause` or in a write to a pipe with a
reader, keeps the child's statuses. -/
theorem resume_child_good {L : ExitConditions} {s u : KernelState} {es} {owner tid : Tid} {answers}
    (mi : MachineInv s)
    (kind : ∀ t e w, s.external.task? owner = some t → t.phase = .blocked e w →
      owner = tid ∧ (w = .pause ∨ ∃ f b n done, w = .pipeWrite f b n done) ∧ WaitReader s.external w)
    (step : Engine.step P s (.resume owner answers) = .next u es) :
    ConditionalStep L tid s.external u.external := by
  obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨v, last, body, kernel⟩ := Resume.run_value ran
  change ConditionalStep L tid s.external r.kernel
  rw [kernel]
  unfold Syscalls.resume at body
  refine Installs.retry_fields
    (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g ∧ g.openFiles = s.external.openFiles ∧
      g.pipes = s.external.pipes)
    (Q := ConditionalStep L tid s.external) (fun g id start count perm bk held => ?_)
    (fun held run => ?_) ⟨.refl _, mi.sockets, rfl, rfl⟩ body
  · refine ⟨held.1.trans (Quiet.grow g id start count perm bk), ?_,
      (grow_openFiles g id start count perm bk).trans held.2.2.1, (grow_pipes g id start count perm bk).trans held.2.2.2⟩
    unfold StackGrowth.grow
    split <;> exact held.2.1
  · unfold withDriverReleaseOnCompletion at run
    have tail := Transfers.run_get_bind run
    split at tail
    rotate_left
    · cases tail
    obtain ⟨value, mid, act, tail⟩ := run_bind_ok tail
    have prior : ConditionalStep L tid s.external _ := ConditionalStep.tables held.1.tasks held.1.processes
    have safe := (Handled.of_quiet held.1).ready ready
    have waits := facts.waits.of_tasks held.1.tasks
    obtain ⟨t, e, w, found, phase, _, _, trace⟩ := Resume.resumeStep_trace safe held.2.1 (waits owner) act
    have found' : s.external.task? owner = some t := by
      simpa only [KernelData.task?, held.1.tasks] using found
    obtain ⟨rfl, kd, rd⟩ := kind t e w found' phase
    have done_ := traced_good prior safe held.2.1 found phase (waits _ _ _ _ found phase) kd
      (WaitReader.congr held.2.2.1 held.2.2.2 rd) trace
    have tail := Transfers.run_get_bind tail
    split at tail
    · obtain ⟨_, c, sweep, fin⟩ := run_bind_ok tail
      cases fin
      have quiet := Resume.Quiets.driver _ sweep
      exact done_.trans (ConditionalStep.tables quiet.tasks quiet.processes)
    · cases tail; exact done_

/-- Every resume edge keeps the child's statuses. -/
theorem resume_status_when {voluntary} (writer : ChildWriteReader) : StatusForWhen voluntary fun d => ∃ t a, d = .resume t a := by
  intro h s w d u es tid L which inv src other gate dom step noFork permit good
  obtain ⟨o, a, rfl⟩ := which
  by_cases one : o = pid1
  · subst one
    exact resume_pid1_status_when ⟨a, rfl⟩ inv src other gate dom step noFork permit good
  have mi := src.machine
  obtain ⟨_, facts⟩ := mi.procs
  have quiet := (resume_kill mi (fun t hit => facts.leaders tid t hit) step).2
  have gs : ∀ L' : ExitConditions, ConditionalStep L' tid s.external u.external := by
    intro L'
    refine resume_child_good mi (fun t e wt found blocked => ?_) step
    have who : o = tid := by
      rcases dom.task o (Std.TreeMap.mem_iff_isSome_getElem?.mpr
          (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
            Option.isSome_of_eq_some found)) with p | child
      · exact absurd p one
      · exact Option.some.inj child
    subst who
    have notEngine := gate (by simp [Extra.taskResume?, found, blocked])
    refine ⟨rfl, ?_, ?_⟩
    · rcases Extra.ChildTrack.childWait_of_blocked src.extra.childTrack
        inv.endpoint.refined.lifetime.domain other notEngine found blocked with ⟨_, pz⟩ | ⟨_, pw⟩
      · exact .inl pz
      · exact .inr pw
    · intro f b n done eq file id got target
      subst eq
      exact (writer inv src other notEngine).2 t e f b n done file id found blocked got target
  exact StatusEdge.of_step (gs _) good (fun st mem => absurd mem (quiet _ st))
    (fun l => (not_loader_of (fun a' d => by cases d) l).elim)

theorem resume_status (writer : ChildWriteReader) : StatusFor fun d => ∃ t a, d = .resume t a :=
  StatusForWhen.unrestricted (resume_status_when writer)

/-- The five accepted decisions preserve the exit conditions at a held source. -/
theorem statusStep_when {voluntary} (noTrap : PreExecNoTrap) (writer : ChildWriteReader) :
    StatusForWhen voluntary (fun _ => True) := by
  intro h s w d u es tid L _ inv src other gate dom step noFork permit good
  cases d with
  | run i => exact run_status_when noTrap ⟨i,rfl⟩ inv src other gate dom step noFork permit good
  | reply a =>
    exact reply_status_when (handlerFamily_when writer) exitStageFamily_when
      ⟨a,rfl⟩ inv src other gate dom step noFork permit good
  | resume t a => exact resume_status_when writer ⟨t,a,rfl⟩ inv src other gate dom step noFork permit good
  | schedule t => exact schedule_status_when ⟨t,rfl⟩ inv src other gate dom step noFork permit good
  | network id ev => exact network_status_when ⟨id,ev,rfl⟩ inv src other gate dom step noFork permit good
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers src.machine.timers.unarmed] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_, facts⟩ := src.machine.procs
    rw [reapExternal_rejected facts.parents src.machine.pid1.pid1Process] at step
    contradiction

/-- `StatusStep`, from the hypotheses on the child before its exec. -/
theorem statusStep (noTrap : PreExecNoTrap) (writer : ChildWriteReader) : StatusStep :=
  statusStep_of (run_status noTrap) (reply_status (handlerFamily writer) exitStageFamily)
    (resume_status writer) schedule_status network_status

end ProvableZdr.Gate.Proof.KfSigkill
