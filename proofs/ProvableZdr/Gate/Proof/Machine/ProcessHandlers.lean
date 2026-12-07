import ProvableZdr.Gate.Proof.Machine.ProcessMemory
import ProvableZdr.Gate.Proof.Machine.ProcessBlock
import ProvableZdr.Gate.Proof.Machine.ChildExecve
import ProvableZdr.Gate.Contracts.Sink.Sleep

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Walk

/-- Process invariants needed between the operations of a returning or blocking syscall. -/
structure HandlerState (child : Option Tid) (k : KernelData) : Prop where
  facts : Facts k child
  noKvm : VM.NoKvm k
  ready : Files.DeliveryReady k
  empty : k.pendingExecs.isEmpty = true

inductive HandlerResult (child : Option Tid) : Outcome → KernelData → Prop where
  | returned {k} (value) : HandlerState child k → HandlerResult child (.returns value) k
  | blocked {k} : Facts {k with current := none} child → HandlerResult child .blocked k

abbrev Handles (child : Option Tid) := Execs.Outcomes (HandlerState child) (HandlerResult child)

theorem HandlerState.of_machine {s : KernelState} {child} (mi : MachineInv s) (old : Facts s.external child) :
    HandlerState child s.external := ⟨old, mi.pid1.noKvm,
  Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions, mi.childCalls.gate.noExec⟩

theorem HandlerState.grow {child k} (h : HandlerState child k) (id addr n perm kind) :
    HandlerState child (StackGrowth.grow k id addr n perm kind) := by
  refine ⟨h.facts.grow .., ?_, ?_, ?_⟩ <;> unfold StackGrowth.grow <;> split <;>
    first | exact ⟨h.noKvm.files, h.noKvm.vms⟩ | exact ⟨h.ready.root, h.ready.init, h.ready.actions⟩ | exact h.empty

theorem HandlerState.time {child k} (h : HandlerState child k) (t : TimeState) :
    HandlerState child {k with time := t} := by
  have f := h.facts
  exact ⟨⟨f.domain.of_domains (fun _ m => m) (fun _ m => m), f.tasks, f.groups, f.fork.of_tables rfl rfl rfl,
    f.parents.of_processes rfl, f.leaders.of_tables rfl, f.noNotification, f.initParent.of_processes rfl,
    f.waits.of_tasks rfl⟩, ⟨h.noKvm.files, h.noKvm.vms⟩, ⟨h.ready.root, h.ready.init, h.ready.actions⟩, h.empty⟩

theorem HandlerState.setTask {child k tid t} (h : HandlerState child k) (found : k.task? tid = some t)
    (new : Task) (view : rowView new = rowView t) (phase : new.phase = t.phase)
    (group : new.process = t.process) : HandlerState child (k.setTask tid new) := by
  refine ⟨h.facts.setTask_view found new view (.inr (congrArg Task.Phase.syscallEntry? phase)),
    ⟨h.noKvm.files, h.noKvm.vms⟩, ⟨h.ready.root, ?_, h.ready.actions⟩, h.empty⟩
  rw [task?_setTask]
  split
  · subst tid
    have init := h.ready.init
    rw [found] at init
    simpa only [Option.map_some, group] using init
  · exact h.ready.init

abbrev StateAction (child : Option Tid) {α : Type} := Files.WriteActions.KernelKeeps (HandlerState child) (α := α)

theorem HandlerState.memory {k u : KernelData} {child} (h : HandlerState child k) (frame : MemoryFrame k u) :
    HandlerState child u := by
  refine ⟨frame.holds h.facts, ?_, ?_, ?_⟩ <;> cases frame <;>
    first | exact ⟨h.noKvm.files, h.noKvm.vms⟩ | exact ⟨h.ready.root, h.ready.init, h.ready.actions⟩ | exact h.empty

theorem StateAction.growing {child} {α : Type} {op : SysM α} (keep : StateAction child op) :
    StateAction child (growingStacks op) :=
  fun h ran => Installs.retry_fields (fun _ id addr n perm kind prior => prior.grow id addr n perm kind) keep h ran

theorem action_inspect {S : KernelData → Prop} {α : Type} (f : Context → SysM α)
    (rest : ∀ c, S c.kernel → Files.WriteActions.KernelKeeps S (f c)) :
    Files.WriteActions.KernelKeeps S (get >>= f) :=
  fun {ctx _ _} h ran => rest ctx h h (Transfers.run_get_bind ran)

theorem action_read {S : KernelData → Prop} {α : Type} {op : SysM α} (reads : Reads op) :
    Files.WriteActions.KernelKeeps S op := fun held ran => reads ran ▸ held

theorem StateAction.modifyTask {child} (edit : Task → Task)
    (view : ∀ t, rowView (edit t) = rowView t) (phase : ∀ t, (edit t).phase = t.phase)
    (group : ∀ t, (edit t).process = t.process) : StateAction child (modifyCurrentTask edit) := by
  intro ctx last val old ran
  obtain ⟨_, task, _, found, kernel⟩ := run_modifyCurrentTask ran
  exact kernel ▸ old.setTask found _ (view task) (phase task) (group task)

namespace Handles

theorem returning {child} {body : RawArguments → SysM (BitVec 64)} {raw}
    (keep : StateAction child (body raw)) : Handles child (Handler.returning body raw) := by
  intro ctx last out held ran
  unfold Handler.returning at ran
  rw [StateT.run_map] at ran
  cases inner : (body raw).run ctx with
  | error stop => rw [inner] at ran; contradiction
  | ok pair =>
    obtain ⟨v, mid⟩ := pair
    rw [inner] at ran
    cases ran
    exact .returned v (keep held inner)

theorem growing {child op} (keep : Handles child op) : Handles child (growingStacks op) :=
  fun h ran => Walk.retry_exit (fun _ id addr n perm kind old => old.grow id addr n perm kind) keep h ran

theorem blocking {child} (w : Wait) (gate : GateWait w)
    (valid : ∀ k, HandlerState child k → k.taskWaitValid w = true) : Handles child (block w) := by
  intro ctx last out held ran
  obtain ⟨rfl, facts⟩ := block_body held.facts (valid _ held) gate ran
  exact .blocked facts

theorem dispatchAt {child k nr raw answers cpu r handler}
    (which : catalog.lookup nr = some handler) (keep : ∀ {out mid}, (handler raw).run ⟨k, answers, [], none, cpu⟩ = .ok (out, mid) →
      HandlerResult child out mid.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : HandlerResult child r.outcome r.kernel := by
  unfold Syscalls.execute at ran
  rw [which] at ran
  obtain ⟨last, whole, kernel⟩ := Walk.runOutcome_ok ran
  rw [kernel]
  unfold withDriverReleaseOnReturn at whole
  obtain ⟨out, mid, body, tail⟩ := run_bind_ok whole
  cases keep body with
  | returned value facts =>
    change (getCurrentTask >>= fun t => Driver.releaseUnheld t.space >>= fun _ =>
      pure (Outcome.returns value)).run mid = .ok (r.outcome, last) at tail
    obtain ⟨task, c1, got, afterGet⟩ := run_bind_ok (a := getCurrentTask)
      (f := fun t => Driver.releaseUnheld t.space >>= fun _ => pure (Outcome.returns value)) tail
    rw [(run_getCurrentTask got).1] at afterGet
    obtain ⟨_, c2, release, afterRelease⟩ := run_bind_ok (a := Driver.releaseUnheld task.space)
      (f := fun _ => pure (Outcome.returns value)) afterGet
    change Kvm.releaseUnheld task.space _ = .ok (_, _) at release
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ facts.noKvm.allKvmReferenced] at release
    obtain ⟨rfl, same⟩ := Prod.mk.inj (Except.ok.inj release)
    rw [← same] at afterRelease
    obtain ⟨outcome, rfl⟩ := Prod.mk.inj (Except.ok.inj afterRelease)
    rw [← outcome]
    exact .returned value facts
  | blocked facts =>
    change Except.ok (Outcome.blocked, mid) = Except.ok (r.outcome, last) at tail
    obtain ⟨outcome, rfl⟩ := Prod.mk.inj (Except.ok.inj tail)
    rw [← outcome]
    exact .blocked facts

theorem dispatch {child k nr raw answers cpu r handler} (old : HandlerState child k)
    (which : catalog.lookup nr = some handler) (keep : Handles child (handler raw))
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : HandlerResult child r.outcome r.kernel :=
  dispatchAt which (fun body => keep old body) ran

end Handles

theorem HandlerResult.complete {s u : KernelState} {tid r es child}
    (result : HandlerResult child r.outcome r.kernel)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  generalize out : r.outcome = o at result
  cases result with
  | returned v h => exact complete_returning h.facts h.empty h.ready out done_
  | blocked h => exact complete_blocked h out done_

private theorem reads_timer (clock : Int) (absolute : Bool) : Reads
    ((privconst% LinuxUser.Syscalls.Time.Nanosleep LinuxUser.Syscalls.Time.Nanosleep.timerClock) clock absolute) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Time.Nanosleep `LinuxUser.Syscalls.Time.Nanosleep.timerClock))))
  repeat' reads_step

private theorem reads_stamp (addr : BitVec 64) : Reads (readUserTimeSpec addr) := by
  unfold readUserTimeSpec
  repeat' first | with_reducible apply Reads.readBytes | reads_step

/-- A nanosleep only clears restart state, samples time or blocks on its computed deadline. -/
theorem sleep_outcomes {S : KernelData → Prop} {T : Outcome → KernelData → Prop}
    (args : Time.Nanosleep.Arguments) (returns : ∀ v k, S k → T (.returns v) k)
    (clearRestart : Files.WriteActions.KernelKeeps S (modifyCurrentTask fun t => {t with restartBlock := none}))
    (observe : ∀ clock, Files.WriteActions.KernelKeeps S (Time.readTime clock))
    (blocks : ∀ timer, Execs.Outcomes S T (block (.sleep timer))) :
    Execs.Outcomes S T (Time.Nanosleep.execute args) := by
  have bindKeeps {α : Type} {a : SysM α} {f : α → SysM Outcome}
      (keep : Files.WriteActions.KernelKeeps S a) (rest : ∀ x, Execs.Outcomes S T (f x)) :
      Execs.Outcomes S T (a >>= f) := by
    intro ctx last out old ran
    obtain ⟨x, mid, act, tail⟩ := run_bind_ok ran
    exact rest x (keep old act) tail
  unfold Time.Nanosleep.execute
  dsimp only
  refine fun {ctx last out} => Execs.Outcomes.reads_bind (S := S) (T := T)
    (reads_timer _ _) ?_ (ctx := ctx) (last := last) (out := out)
  intro choice
  cases choice with
  | none => exact Execs.Outcomes.ret (returns _)
  | some clock =>
    refine fun {ctx last out} => Execs.Outcomes.reads_bind (S := S) (T := T)
      (reads_stamp _) ?_ (ctx := ctx) (last := last) (out := out)
    intro sample
    cases sample with
    | none => exact Execs.Outcomes.ret (returns _)
    | some stamp =>
      dsimp only
      split
      · exact Execs.Outcomes.ret (returns _)
      apply bindKeeps clearRestart
      intro _
      split
      · exact blocks _
      unfold Time.deadlineIn
      rw [bind_assoc]
      apply bindKeeps (observe _)
      intro now
      dsimp only
      split
      · exact Execs.Outcomes.stop_bind _ _
      · simp only [pure_bind]
        refine Execs.Outcomes.reads_bind (S := S) (T := T) Reads.task ?_
        intro t
        exact blocks _

private theorem sleepHandler (child : Option Tid) (args : Time.Nanosleep.Arguments) :
    Handles child (Time.Nanosleep.execute args) := by
  refine sleep_outcomes (S := HandlerState child) (T := HandlerResult child)
    args (fun v _ h => .returned v h)
    (StateAction.modifyTask (fun t => {t with restartBlock := none}) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)) ?_ ?_
  · intro clock ctx last v h ran
    obtain ⟨time, kernel⟩ := Contracts.Sink.read_time_kernel ran
    exact kernel ▸ h.time time
  · exact fun timer => Handles.blocking (.sleep timer) trivial (fun _ _ => rfl)

/-- Both sleep entry points can return a validation error, or install a valid
timer after optional clock observation and stack growth. -/
theorem sleep_completed {s u : KernelState} {tid nr raw answers r es child}
    (mi : MachineInv s) (old : Facts s.external child) (number : nr = 35 ∨ nr = 230)
    (ran : Syscalls.execute s.external nr raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  have h := HandlerState.of_machine mi old
  apply HandlerResult.complete _ done_
  rcases number with rfl | rfl
  · exact Handles.dispatch (handler := fun raw => growingStacks (Time.Nanosleep.execute
      (Time.Nanosleep.Arguments.nanosleep raw))) h rfl (Handles.growing (sleepHandler child _)) ran
  · exact Handles.dispatch (handler := fun raw => growingStacks (Time.Nanosleep.execute
      (Time.Nanosleep.Arguments.decode raw))) h rfl (Handles.growing (sleepHandler child _)) ran

end ProvableZdr.Gate.Proof.Procs
