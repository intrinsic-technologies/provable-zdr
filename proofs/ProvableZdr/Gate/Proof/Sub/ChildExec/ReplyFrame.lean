import ProvableZdr.Gate.Proof.Sub.ChildExec.ExitFrame
import ProvableZdr.Gate.Proof.Machine.ChildOpen
import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth

/-!
# The task frame of a reply edge: `ReplyTaskFrame`

On a reply edge other than a completed PID-1 `fork` and `tid`'s committed exec, no task appears
at `tid`, and a surviving task keeps its executable, or is in exit with its address space
released. The edge is the handler (or exit stage, or clone start) followed by the completion:
* the completion keeps every executable and task space (`Completion.child : ChildKept`) and keeps
  exit work (`ScheduleRows.Kept.queues`);
* closed handlers leave `ChildReplied`; the device handlers (`dup2`, `socket`, `pipe2`,
  `arch_prctl`) and `open` change no space and no task space;
* an exit stage and `exit_group` leave `Departs`, whose released-table disjunct records the
  released executable;
* `fork` is excluded: at a pending `fork` only PID 1 exists, and its reply is a completed fork;
* `execve` is the open fact `ExecReplyFrame` (the exec walk);
* a clone start leaves `Handled`, then sets the starting task to user mode and delivers signals.
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ReplyFrames
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-! ## Executables and task spaces kept -/

/-- Every address space keeps its executable, and each task present after was present before
with the same address space. -/
structure ExeTasks (k u : KernelData) : Prop where
  exe : ∀ id, (u.space? id).bind (·.executable) = (k.space? id).bind (·.executable)
  tasks : ∀ tid new, u.task? tid = some new → ∃ old, k.task? tid = some old ∧ new.space = old.space

namespace ExeTasks

theorem refl (k : KernelData) : ExeTasks k k := ⟨fun _ => rfl, fun _ t found => ⟨t, found, rfl⟩⟩

theorem trans {a b c : KernelData} (ab : ExeTasks a b) (bc : ExeTasks b c) : ExeTasks a c := by
  refine ⟨fun id => (bc.exe id).trans (ab.exe id), fun tid new found => ?_⟩
  obtain ⟨mid, was, space2⟩ := bc.tasks tid new found
  obtain ⟨old, prior, space1⟩ := ab.tasks tid mid was
  exact ⟨old, prior, space2.trans space1⟩

theorem of_tables {k u : KernelData} (spaces : u.spaces = k.spaces) (tasks : u.tasks = k.tasks) :
    ExeTasks k u :=
  ⟨fun id => by simp only [KernelData.space?, spaces],
    fun _ new found => ⟨new, by simpa only [KernelData.task?, tasks] using found, rfl⟩⟩

theorem of_quiet {k u : KernelData} (quiet : Quiet k u) : ExeTasks k u :=
  ⟨quiet.exe, fun _ new found => ⟨new, by simpa only [KernelData.task?, quiet.tasks] using found, rfl⟩⟩

theorem of_replied {k u : KernelData} (replied : ChildReplied k u) : ExeTasks k u := by
  refine ⟨replied.exe, fun tid new found => ?_⟩
  obtain ⟨old, was, space, _⟩ := replied.tasks tid new found
  exact ⟨old, was, space⟩

theorem of_kept {k u : KernelData} (kept : ChildKept k u) : ExeTasks k u := of_replied kept.replied

/-- A task edit that keeps the task's address space. -/
theorem modifyTask (k : KernelData) (tid : Tid) (f : Task → Task) (space : ∀ t, (f t).space = t.space) :
    ExeTasks k (k.modifyTask tid f) := by
  refine ⟨fun id => rfl, fun other new found => ?_⟩
  rw [task?_modifyTask] at found
  split at found
  · rename_i eq; subst eq
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨old, was, space old⟩
  · exact ⟨new, found, rfl⟩

theorem modifyFileTable (k : KernelData) (id : FileTableId) (f : FileTable → FileTable) :
    ExeTasks k (k.modifyFileTable id f) := .of_tables rfl rfl

/-- A task replaced by a copy with the same address space. -/
theorem setTask {k : KernelData} {tid : Tid} {task new : Task} (found : k.task? tid = some task)
    (space : new.space = task.space) : ExeTasks k (k.setTask tid new) := by
  refine ⟨fun id => rfl, fun other t got => ?_⟩
  rw [task?_setTask] at got
  split at got
  · rename_i same
    cases got
    subst same
    exact ⟨task, found, space⟩
  · exact ⟨t, got, rfl⟩

end ExeTasks

/-! ## The frame at `tid` -/

/-- The kernel-level `TaskFrame`: no task appears at `tid`, and a surviving task keeps its
executable or is in exit without inode 4. -/
def Frame (k u : KernelData) (tid : Tid) : Prop :=
  ∀ t, u.task? tid = some t → ∃ old, k.task? tid = some old ∧
    ((u.space? t.space).bind (·.executable) = (k.space? old.space).bind (·.executable) ∨
      (∃ w, t.phase = .exiting w) ∧ (u.space? t.space).bind (·.executable) ≠ some 4)

namespace Frame

theorem of_exeTasks {k u : KernelData} {tid} (kept : ExeTasks k u) : Frame k u tid := by
  intro t found
  obtain ⟨old, was, space⟩ := kept.tasks tid t found
  exact ⟨old, was, .inl (by rw [space]; exact kept.exe old.space)⟩

theorem of_departs {k u : KernelData} {tid} (departs : Departs k u) : Frame k u tid := by
  intro t found
  obtain ⟨old, was, _, _, _, _, _, _, _, kind⟩ := departs.tasks tid t found
  refine ⟨old, was, ?_⟩
  rcases kind with same | ⟨_, exiting, blank⟩
  · exact .inl same
  · exact .inr ⟨exiting, by rw [blank]; nofun⟩

/-- The completion keeps executables, task spaces and exit work. -/
theorem complete {k r u : KernelData} {tid} (frame : Frame k r tid) (kept : ChildKept r u)
    (queues : ScheduleRows.ActiveQueues r u) : Frame k u tid := by
  intro t found
  obtain ⟨mid, was, space, _⟩ := kept.tasks tid t found
  obtain ⟨old, prior, held⟩ := frame mid was
  have exe : (u.space? t.space).bind (·.executable) = (r.space? mid.space).bind (·.executable) := by
    rw [space]; exact kept.exe mid.space
  refine ⟨old, prior, ?_⟩
  rcases held with same | ⟨⟨w, phase⟩, not4⟩
  · exact .inl (exe.trans same)
  · refine .inr ⟨?_, by rw [exe]; exact not4⟩
    cases work : t.exitWork with
    | some next => exact ⟨next, ExitFrames.exiting_of_exitWork work⟩
    | none =>
      obtain ⟨b, wasB, queue⟩ := queues.tasks tid t found
      cases Option.some.inj (was.symm.trans wasB)
      have live := (queue work).1
      simp [Task.exitWork, phase] at live

theorem taskFrame {s u : KernelState} {d es tid} (frame : Frame s.external u.external tid) :
    ImageParts.TaskFrame ⟨s, d, u, es⟩ tid := by
  intro t found
  change u.external.task? tid = some t at found
  obtain ⟨old, was, held⟩ := frame t found
  refine ⟨old, was, ?_⟩
  change (((u.external.task? tid).bind (fun t => u.external.space? t.space)).bind (·.executable) =
      ((s.external.task? tid).bind (fun t => s.external.space? t.space)).bind (·.executable)) ∨
    (∃ w, t.phase = .exiting w) ∧
      ((u.external.task? tid).bind (fun t => u.external.space? t.space)).bind (·.executable) ≠ some 4
  rw [found, was]
  exact held

end Frame

/-! ## Handlers -/

/-- `dup2`, `socket`, `pipe2` and `arch_prctl` change no address space and no task's space. -/
theorem device_exe {nr a k u} (sockets : OnlyVsockSockets k) (device : KernelFrame.Device nr a k u) :
    ExeTasks k u := by
  obtain ⟨v, w, growth, body, tail⟩ := device
  suffices mid : ExeTasks v w from ((ExeTasks.of_quiet growth.quiet).trans mid).trans (.of_quiet tail)
  cases body with
  | dup edits =>
    have net : OnlyVsockSockets v := growth.induct_state sockets (by
      intro g id st n region hit h; unfold StackGrowth.grow; split <;> exact h)
    rcases edits with rfl | ⟨_, caller, d, _, _, _, placed | ⟨fd, es, released⟩⟩
    · exact .refl _
    · subst placed; exact .of_tables rfl rfl
    · have q := Quiet.releaseChecked (by exact fun id sock h => net id sock h) released
      exact (ExeTasks.modifyFileTable v _ _).trans (.of_quiet q)
  | socket edits =>
    rcases edits with steady | ⟨mid, caller, fd, file, allocated, steady, _, placed⟩
    · exact .of_replied steady.handled.replied
    · subst placed; exact (ExeTasks.of_replied steady.handled.replied).trans (.of_tables rfl rfl)
  | pipe edits =>
    rcases edits with quiet | ⟨mid, caller, fd1, fd2, f1, f2, pipes, q, _, placed⟩
    · exact .of_quiet quiet
    · subst placed; exact (ExeTasks.of_quiet q).trans (.of_tables rfl rfl)
  | arch edits =>
    rcases edits with handled | ⟨tid, task, entry, _, found, placed⟩
    · exact .of_replied handled.replied
    · subst placed; exact .setTask found rfl

/-- `open` changes no address space and no task: its effect is quiet up to one installed
description. -/
theorem open_exe {k raw answers cpu r} (ran : Syscalls.execute k 2 raw answers cpu = .ok r) :
    ExeTasks k r.kernel := by
  refine (Walk.dispatch_rel (R := fun g => ExeTasks k g) (post := Walk.NoRestore)
    (handler := Syscalls.Handler.returning fun raw =>
      Syscalls.growingStacks (Syscalls.Files.Open.execute (Syscalls.Files.Open.Arguments.decode raw)))
    rfl (fun body => ?_)
    (fun held quiet => held.trans (.of_quiet quiet)) ran).1
  obtain ⟨v, inner, good⟩ := Walk.returning_run body
  refine ⟨?_, good⟩
  refine Installs.retry_fields (P := fun g => ExeTasks k g) (Q := fun g => ExeTasks k g)
    (fun g id first count permissions kind held =>
      held.trans (.of_quiet (Quiet.grow g id first count permissions kind)))
    (fun {ctx l w} held ran' => ?_) (.refl k) inner
  obtain ⟨rs, choice, _, actual, _⟩ :=
    Files.open_run_effect (request := (Syscalls.Files.Open.Arguments.decode raw).toRequest) ran'
  rw [actual]
  rcases Opens.effect_shape choice with quiet | ⟨between, fd, target, quiet, eq⟩
  · exact held.trans (.of_quiet quiet)
  · rw [eq]
    exact (held.trans (.of_quiet quiet)).trans (.of_tables rfl rfl)

/-- OPEN (the exec walk): a reply to the gate child's `execve` creates no other task, and one
that does not commit the new image keeps every executable and task space. -/
def ExecReplyFrame : Prop :=
  ∀ {s : KernelState} {answers : List Syscalls.Answer} {t : Tid} {r : Syscalls.Result}
    (call : KernelData.PendingSyscall s.external t), MachineInv s →
    s.external.pendingSyscall? t = some call → Engine.syscallNumber call.entry.context = 59 →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    (∀ tid new, tid ≠ t → r.kernel.task? tid = some new → ∃ old, s.external.task? tid = some old) ∧
    ((∀ ip sp, r.outcome ≠ .executes ip sp) → ExeTasks s.external r.kernel)

/-! ## The part -/

/-- `ReplyTaskFrame`, from the exec walk's `ExecReplyFrame`. -/
theorem replyTaskFrame (execs : ExecReplyFrame) : ImageParts.ReplyTaskFrame := by
  intro h s w u es answers tid inv mi other step noFork notExec
  apply Frame.taskFrame
  obtain ⟨index, facts⟩ := mi.procs
  have dom {id : Tid} {task : Task} (ne : id ≠ pid1) (atTask : s.external.task? id = some task) :
      some id = index :=
    (facts.domain.task id (Std.TreeMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_of_eq_some atTask))).resolve_left ne
  cases KernelFrame.reply mi step with
  | @syscall caller call r pending ran done_ allowed kept ready noRestore init common fork openRows
      ordinaryStorage devices metadata writerSettings stored timers exec exitGroup after =>
    refine Frame.complete ?_ after.child after.rows.queues
    obtain ⟨current, callerAt, callerPhase⟩ := pendingSyscall_lookup call
    have cases : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers ∨
        (Engine.syscallNumber call.entry.context).toNat ∈ fieldReplyNumbers ∨
        (Engine.syscallNumber call.entry.context).toNat = 2 ∨
        (Engine.syscallNumber call.entry.context).toNat = 57 ∨
        (Engine.syscallNumber call.entry.context).toNat = 59 ∨
        (Engine.syscallNumber call.entry.context).toNat = 231 := by
      revert allowed
      generalize (Engine.syscallNumber call.entry.context).toNat = n
      intro allowed
      simp only [childReplyNumbers, closedReplyNumbers, fieldReplyNumbers, List.mem_cons,
        List.not_mem_nil, or_false] at allowed ⊢
      omega
    rcases cases with n | n | n | n | n | n
    · exact .of_exeTasks (.of_replied (common n).replied)
    · exact .of_exeTasks (device_exe mi.sockets (devices n))
    · rw [show Engine.syscallNumber call.entry.context = 2 from BitVec.eq_of_toNat_eq n] at ran
      exact .of_exeTasks (open_exe ran)
    · have nr : Engine.syscallNumber call.entry.context = 57 := BitVec.eq_of_toNat_eq n
      have isInit : caller = pid1 := by
        apply Classical.byContradiction
        intro child
        have listed := mi.childCalls.pending_number child call
        rw [nr] at listed
        exact absurd listed (by decide)
      subst isInit
      obtain ⟨v, _, _, _, seen, _⟩ := Extra.ChildTrack.fork_return_rows inv mi pending nr step
      exact (noFork _ _ seen rfl rfl rfl).elim
    · have nr : Engine.syscallNumber call.entry.context = 59 := BitVec.eq_of_toNat_eq n
      obtain ⟨others, quiet⟩ := execs call mi pending nr ran
      by_cases same : caller = tid
      · subst same
        refine .of_exeTasks (quiet fun ip sp out => ?_)
        have hit : executed ⟨s, .reply answers, u, es⟩ caller = true := by
          have ran59 : Syscalls.execute s.external (59#64) (Engine.syscallArguments call.entry.context)
              answers (Engine.cpuInfo P) = .ok r := by
            rw [nr] at ran; exact ran
          simp [executed, Id.run, current, callerAt, callerPhase, pending, nr, ran59, out]
          rfl
        rw [hit] at notExec
        cases notExec
      · have callerNe : caller ≠ pid1 := by
          rintro rfl
          obtain ⟨_, _, regs⟩ := mi.pid1Ctx.pending callerAt callerPhase
          have listed := regs.1.allowed
          rw [nr] at listed
          exact absurd listed (by decide)
        intro t found
        obtain ⟨old, was⟩ := others tid t (Ne.symm same) found
        exact (same (Option.some.inj ((dom callerNe callerAt).trans (dom other was).symm))).elim
    · exact .of_departs (exitGroup (BitVec.eq_of_toNat_eq n))
  | @exit caller task' work' r current found phase' ran done_ stage release notify stored timers
      outcome after =>
    exact (Frame.of_departs stage).complete after.child after.rows.queues
  | @start caller task' ctx addr r current found phase' ran done_ stores noStore started tasks groups
      stored timers rows =>
    have readyR := started.ready (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
    have readyM : Files.DeliveryReady (r.kernel.modifyTask caller fun t => {t with phase := .user}) := by
      refine ⟨readyR.root, ?_, readyR.actions⟩
      rw [task?_modifyTask]
      split
      · rename_i eq; subst eq
        simpa [Option.map_map, Function.comp_def] using readyR.init
      · exact readyR.init
    have delivered : ChildKept (r.kernel.modifyTask caller fun t => {t with phase := .user})
        u.external := ChildKept.default_delivery readyM done_
    exact .of_exeTasks (((ExeTasks.of_replied started.replied).trans
      (ExeTasks.modifyTask r.kernel caller (fun t => {t with phase := .user}) fun _ => rfl)).trans
      (.of_kept delivered))

end ProvableZdr.Gate.Proof.Sub.ChildExec.ReplyFrames
