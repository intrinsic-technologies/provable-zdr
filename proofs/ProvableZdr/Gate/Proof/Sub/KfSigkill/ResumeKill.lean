import ProvableZdr.Gate.Proof.Faithful.ResumePublication
import ProvableZdr.Gate.Proof.Sub.KfSigkill.Transition
import ProvableZdr.Gate.Proof.Machine.Pid1Init
import ProvableZdr.Gate.Contracts.Reply.PipeWriteEvents
import ProvableZdr.Gate.Contracts.Reply.WaitEvents

/-! # The child's kill fields across a resume

`ResumeKillStep tid k u` says that, between two kernels, the child `tid` gains no liveness, no SIGKILL
commitment and no process record, and keeps a committed SIGKILL group exit while its process
remains. Resume bodies change the child's fields only by a staged non-SIGKILL group exit (a fatal
SIGPIPE) or by reaping a process; every other step keeps the fields. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Walk

set_option quotPrecheck false
local notation "KillCall" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.killCall
local notation "Exits" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.exits
local notation "Alive" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.stillAlive
local notation "DyingK" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.dyingOfKill

/-- Whether an exit status is a SIGKILL death. -/
def killedSig (st : ExitStatus) : Bool :=
  match st with
  | .killed sig _ => sig == Signal.SIGKILL
  | _ => false

/-- `stillAlive` on a kernel. -/
def aliveK (tid : Tid) (k : KernelData) : Bool :=
  (k.task? tid).any (fun t => t.exitWork.isNone) &&
    (k.process? tid.toProcessId).any (fun p => p.groupExit.isNone && p.exitStatus.isNone && p.leaderExitStatus.isNone)

/-- `dyingOfKill` on a kernel. -/
def dyingK (tid : Tid) (k : KernelData) : Bool :=
  (k.process? tid.toProcessId).any (fun p => p.groupExit.any killedSig || p.exitStatus.any killedSig) ||
    (k.task? tid).any (fun t => t.exitWork.any (fun w => killedSig w.status))

theorem alive_def (tid : Tid) (s : KernelState) : Alive tid s = aliveK tid s.external := rfl
theorem dying_def (tid : Tid) (s : KernelState) : DyingK tid s = dyingK tid s.external := rfl

/-- The child's fields between two kernels of one edge. -/
structure ResumeKillStep (tid : Tid) (k u : KernelData) : Prop where
  present : (u.process? tid.toProcessId).isSome → (k.process? tid.toProcessId).isSome
  task : ∀ t, u.task? tid = some t → ∃ old, k.task? tid = some old ∧ old.process = t.process
  alive : aliveK tid u = true → aliveK tid k = true
  dying : dyingK tid u = true → dyingK tid k = true
  persists : ∀ core, (k.process? tid.toProcessId).bind Process.groupExit = some (.killed Signal.SIGKILL core) →
    (u.process? tid.toProcessId).isSome →
    (u.process? tid.toProcessId).bind Process.groupExit = some (.killed Signal.SIGKILL core)

namespace ResumeKillStep

theorem refl (tid : Tid) (k : KernelData) : ResumeKillStep tid k k :=
  ⟨id, fun t found => ⟨t, found, rfl⟩, id, id, fun _ group _ => group⟩

theorem trans {tid : Tid} {a b c : KernelData} (ab : ResumeKillStep tid a b) (bc : ResumeKillStep tid b c) :
    ResumeKillStep tid a c := by
  refine ⟨fun h => ab.present (bc.present h), ?_, fun h => ab.alive (bc.alive h),
    fun h => ab.dying (bc.dying h), fun core g hc => bc.persists core (ab.persists core g (bc.present hc)) hc⟩
  intro t found
  obtain ⟨mid, was, same⟩ := bc.task t found
  obtain ⟨old, first, same'⟩ := ab.task mid was
  exact ⟨old, first, same'.trans same⟩

/-- Equal group exit and leader status for the child's process, and equal process and exit work
for its task, keep every field. -/
theorem of_views {tid : Tid} {k u : KernelData}
    (procs : ∀ p, u.process? tid.toProcessId = some p → ∃ old, k.process? tid.toProcessId = some old ∧
      old.groupExit = p.groupExit ∧ old.leaderExitStatus = p.leaderExitStatus)
    (tasks : (u.task? tid).map (fun t => (t.process, t.exitWork)) =
      (k.task? tid).map (fun t => (t.process, t.exitWork))) : ResumeKillStep tid k u := by
  have work : (u.task? tid).map Task.exitWork = (k.task? tid).map Task.exitWork := by
    have := congrArg (Option.map Prod.snd) tasks
    simpa only [Option.map_map, Function.comp_def] using this
  have taskAny (f : Option Task.ExitWork → Bool) :
      (u.task? tid).any (fun t => f t.exitWork) = (k.task? tid).any (fun t => f t.exitWork) := by
    cases hu : u.task? tid <;> cases hk : k.task? tid <;> simp_all
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro present
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp present
    obtain ⟨old, was, _⟩ := procs p hp
    simp [was]
  · intro t found
    have := tasks
    rw [found] at this
    cases hk : k.task? tid with
    | none => simp [hk] at this
    | some old =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
      exact ⟨old, rfl, this.1.symm⟩
  · intro alive
    unfold aliveK at alive ⊢
    rw [taskAny (fun w => w.isNone)] at alive
    cases hu : u.process? tid.toProcessId with
    | none => simp [hu] at alive
    | some p =>
      obtain ⟨old, was, group, leader⟩ := procs p hu
      simp only [hu, was, Option.any_some, Process.exitStatus, group, leader] at alive ⊢
      exact alive
  · intro dying
    unfold dyingK at dying ⊢
    rw [taskAny (fun w => w.any (fun w => killedSig w.status))] at dying
    cases hu : u.process? tid.toProcessId with
    | none => simp only [hu, Option.any_none, Bool.false_or] at dying; simp [dying]
    | some p =>
      obtain ⟨old, was, group, leader⟩ := procs p hu
      simp only [hu, was, Option.any_some, Process.exitStatus, group, leader] at dying ⊢
      exact dying
  · intro core group present
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp present
    obtain ⟨old, was, same, _⟩ := procs p hp
    simpa only [hp, was, Option.bind_some, same] using group

theorem tables {tid : Tid} {k u : KernelData} (tasks : u.tasks = k.tasks) (groups : u.processes = k.processes) :
    ResumeKillStep tid k u :=
  of_views (fun p hit => ⟨p, by simpa only [KernelData.process?, groups] using hit, rfl, rfl⟩)
    (by simp only [KernelData.task?, tasks])

theorem setter {tid : Tid} {k u : KernelData} (fr : SetterFrame k u) : ResumeKillStep tid k u := by
  apply of_views
  · intro p hit
    obtain ⟨old, was, _, group, leader⟩ := fr.retained hit
    exact ⟨old, was, group, leader⟩
  · have same := congrArg (Option.map (fun row => (row.1, row.2.1))) (fr.tasks tid)
    simpa only [Option.map_map, Function.comp_def, taskSignalView] using same

theorem set {tid q : Tid} {k : KernelData} {t : Task} (hit : k.task? q = some t) (next : Task)
    (proc : next.process = t.process) (work : next.exitWork = t.exitWork) :
    ResumeKillStep tid k (k.setTask q next) := by
  refine of_views (k := k) (u := k.setTask q next) (fun p found => ⟨p, found, rfl, rfl⟩) ?_
  rw [task?_setTask]
  by_cases same : q = tid
  · subst tid; simp [hit, proc, work]
  · simp [same]

/-- A staged group exit leaves the exit work of a task outside the staged process. -/
theorem staged_work_other {k : KernelData} {pid : ProcessId} {proc : Process} {status : ExitStatus} {tid : Tid}
    (notMember : ∀ x ∈ k.threadsInOrder pid, x.1 ≠ tid) :
    ((startGroupExitMembers k pid proc status (k.threadsInOrder pid)).task? tid).bind Task.exitWork =
      (k.task? tid).bind Task.exitWork := by
  have fold : ∀ (xs : List (Tid × Task)) (v : KernelData), (∀ x ∈ xs, x.1 ≠ tid) →
      ((xs.foldl (fun k (id, member) => Exit.beginThread k id member (proc.groupExit.getD status) false) v).task?
        tid).bind Task.exitWork = (v.task? tid).bind Task.exitWork := by
    intro xs
    induction xs with
    | nil => intro v _; rfl
    | cons x xs ih =>
      intro v other
      rw [List.foldl_cons, ih _ (fun y mem => other y (List.mem_cons_of_mem _ mem))]
      have ne := other x List.mem_cons_self
      have retarget := (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.retarget_exitWork)
        v x.1 tid x.2 (~~~x.2.blockedSignals)
      unfold Exit.beginThread
      simp only [Id.run]
      split
      · rfl
      · have key : ∀ (m : KernelData) (c : Bool) (q : ProcessId) (g : Process → Process),
            KernelData.task? (if (!c) = true then (pure m : Id KernelData) else (pure (m.modifyProcess q g) : Id KernelData)) tid =
              m.task? tid := by
          intro m c q g; cases c <;> rfl
        rw [key, task?_modifyTask, ite_eq_right ne]
        exact retarget
  unfold startGroupExitMembers
  exact fold _ _ notMember

/-- Staging a group exit that is not a SIGKILL. The child's task is in its own process. -/
theorem staged {tid : Tid} {k : KernelData} {pid : ProcessId} {proc : Process} {status : ExitStatus}
    (found : k.process? pid = some proc) (notKill : killedSig status = false)
    (leader : ∀ t, k.task? tid = some t → t.process = tid.toProcessId) :
    ResumeKillStep tid k (startGroupExitMembers k pid proc status (k.threadsInOrder pid)) := by
  have frame := ScheduleRows.group_exit k pid proc status (k.threadsInOrder pid)
  have rowTask := frame.tasks tid
  have rowGroup := frame.groups tid.toProcessId
  have origin : ∀ work, ((startGroupExitMembers k pid proc status (k.threadsInOrder pid)).task? tid).bind
      Task.exitWork = some work → (k.task? tid).bind Task.exitWork = some work ∨
        work.status = proc.groupExit.getD status :=
    fun _ seen => startGroupExit_work_origin k pid proc status _ tid seen
  have commits := startGroupExit_commits k found status (k.threadsInOrder pid)
  have leaderEq := startGroupExit_leader k pid tid.toProcessId proc status (k.threadsInOrder pid)
  have other : compare pid tid.toProcessId ≠ .eq →
      (startGroupExitMembers k pid proc status (k.threadsInOrder pid)).process? tid.toProcessId =
        k.process? tid.toProcessId :=
    fun ne => (startGroupExit_other k pid tid.toProcessId proc status ne).1
  have notMember : compare pid tid.toProcessId ≠ .eq → ∀ x ∈ k.threadsInOrder pid, x.1 ≠ tid := by
    intro ne x mem eq
    obtain ⟨hit, proc'⟩ := InitSame.threadsInOrder_mem mem
    rw [eq] at hit
    have := leader _ hit
    rw [proc'] at this
    exact ne (by rw [this]; exact Std.ReflCmp.compare_self)
  have workOther : compare pid tid.toProcessId ≠ .eq →
      ((startGroupExitMembers k pid proc status (k.threadsInOrder pid)).task? tid).bind Task.exitWork =
        (k.task? tid).bind Task.exitWork :=
    fun ne => staged_work_other (notMember ne)
  generalize startGroupExitMembers k pid proc status (k.threadsInOrder pid) = u at *
  have taskBack : ∀ t, u.task? tid = some t → ∃ old, k.task? tid = some old ∧ old.process = t.process := by
    intro t hit
    rw [hit] at rowTask
    cases hk : k.task? tid with
    | none => simp [hk] at rowTask
    | some old =>
      simp only [hk, Option.map_some, Option.some.injEq, ScheduleRows.taskRow, Prod.mk.injEq] at rowTask
      exact ⟨old, rfl, rowTask.1.symm⟩
  have presentBack : (u.process? tid.toProcessId).isSome → (k.process? tid.toProcessId).isSome := by
    intro present
    cases hu : u.process? tid.toProcessId with
    | none => simp [hu] at present
    | some p => rw [hu] at rowGroup; cases hk : k.process? tid.toProcessId <;> simp_all
  by_cases same : compare pid tid.toProcessId = .eq
  · obtain rfl := Std.LawfulEqOrd.eq_of_compare same
    refine ⟨presentBack, taskBack, ?_, ?_, ?_⟩
    · intro alive
      unfold aliveK at alive
      cases hu : u.process? tid.toProcessId with
      | none => simp [hu] at alive
      | some p =>
        have g : p.groupExit = some (proc.groupExit.getD status) := by simpa [hu] using commits
        simp [hu, g] at alive
    · intro dying
      by_cases kill0 : killedSig (proc.groupExit.getD status) = true
      · cases g0 : proc.groupExit with
        | none => simp [g0, notKill] at kill0
        | some st0 =>
          have k0 : killedSig st0 = true := by simpa [g0] using kill0
          unfold dyingK
          simp [found, g0, k0]
      · have clean : killedSig (proc.groupExit.getD status) = false := by simpa using kill0
        unfold dyingK at dying
        rcases Bool.or_eq_true_iff.mp dying with procPart | taskPart
        · exfalso
          cases hu : u.process? tid.toProcessId with
          | none => simp [hu] at procPart
          | some p =>
            have g : p.groupExit = some (proc.groupExit.getD status) := by simpa [hu] using commits
            rw [hu] at procPart
            cases pub : p.leaderExitStatus <;> simp [Process.exitStatus, g, pub, clean] at procPart
        · cases hu : u.task? tid with
          | none => simp [hu] at taskPart
          | some t =>
            cases w : t.exitWork with
            | none => simp [hu, w] at taskPart
            | some work =>
              have kw : killedSig work.status = true := by simpa [hu, w] using taskPart
              rcases origin work (by simp [hu, w]) with old | new
              · cases prev : k.task? tid with
                | none => simp [prev] at old
                | some t0 =>
                  have w0 : t0.exitWork = some work := by simpa [prev] using old
                  unfold dyingK
                  simp [prev, w0, kw]
              · rw [new, clean] at kw; contradiction
    · intro core group present
      rw [found] at group
      have g0 : proc.groupExit = some (.killed Signal.SIGKILL core) := by simpa using group
      rw [commits, g0]; rfl
  · have procs := other same
    have work := workOther same
    refine of_views (fun p hit => ⟨p, procs ▸ hit, rfl, rfl⟩) ?_
    cases hu : u.task? tid with
    | none =>
      have hk : k.task? tid = none := by
        rw [hu] at rowTask
        cases hk : k.task? tid <;> simp_all
      simp [hk]
    | some t =>
      obtain ⟨old, hk, proc0⟩ := taskBack t hu
      rw [hu, hk] at work
      simp only [Option.bind_some] at work
      simp [hk, proc0, work]

end ResumeKillStep

/-! ## The walk over a resume body -/

/-- No exit event. -/
def NoExits (es : List Event) : Prop := ∀ pid st, Event.exit pid st ∉ es

theorem NoExits.append {xs ys : List Event} (a : NoExits xs) (b : NoExits ys) : NoExits (xs ++ ys) := by
  intro pid st mem
  rcases List.mem_append.mp mem with l | r
  · exact a pid st l
  · exact b pid st r

/-- The kernel facts carried by the walk. -/
abbrev KernelHold (tid : Tid) (base k : KernelData) : Prop := ResumeKillStep tid base k ∧ MaskSteps.ReadyRows k

/-- A step keeps the child's fields and the mask rows, and appends no exit event. The child's task
is in its own process at the start of the edge. -/
def Safe (tid : Tid) (base : KernelData) {α : Type} (op : SysM α) : Prop :=
  (∀ t, base.task? tid = some t → t.process = tid.toProcessId) →
    ∀ {c next v}, KernelHold tid base c.kernel → op.run c = .ok (v,next) →
      KernelHold tid base next.kernel ∧ (NoExits c.events → NoExits next.events)

theorem leader_of {tid : Tid} {base k : KernelData} (kill : ResumeKillStep tid base k)
    (lead : ∀ t, base.task? tid = some t → t.process = tid.toProcessId) :
    ∀ t, k.task? tid = some t → t.process = tid.toProcessId := by
  intro t hit
  obtain ⟨old, was, same⟩ := kill.task t hit
  exact same ▸ lead old was

namespace Safe
variable {tid : Tid} {base : KernelData}
open Contracts.Reply.HandlerEvents Files.WriteActions

theorem of_keeps {α : Type} {op : SysM α} (keeps : KernelKeeps (KernelHold tid base) op) (events : KeepsEvents op) :
    Safe tid base op :=
  fun _ _ _ _ h ran => ⟨keeps h ran, fun old => (events ran) ▸ old⟩

theorem of_step {α : Type} {op : SysM α}
    (kernel : ∀ {c next v}, op.run c = .ok (v,next) → ResumeKillStep tid c.kernel next.kernel)
    (mask : MaskSteps.Safe op) (events : KeepsEvents op) : Safe tid base op :=
  fun _ _ _ _ h ran => ⟨⟨h.1.trans (kernel ran), mask h.2 ran⟩, fun old => (events ran) ▸ old⟩

theorem setter {α : Type} {op : SysM α} (mask : MaskSteps.Safe op) (frame : SetterFrame.Action op)
    (events : KeepsEvents op) : Safe tid base op :=
  of_step (fun ran => ResumeKillStep.setter (frame ran)) mask events

theorem ret {α : Type} (x : α) : Safe tid base (pure x : SysM α) := by
  rintro _ _ _ _ h ⟨⟩; exact ⟨h, id⟩

theorem stop {α : Type} (err : Stop) : Safe tid base (throw err : SysM α) := by
  rintro _ _ _ _ _ ⟨⟩

theorem seq {α β : Type} {act : SysM α} {f : α → SysM β} (head : Safe tid base act)
    (tail : ∀ a, Safe tid base (f a)) : Safe tid base (act >>= f) := by
  intro lead c next v h ran
  obtain ⟨a, mid, first, second⟩ := run_bind_ok ran
  obtain ⟨h1, e1⟩ := head lead h first
  obtain ⟨h2, e2⟩ := tail a lead h1 second
  exact ⟨h2, fun old => e2 (e1 old)⟩

theorem branch (c : Prop) [Decidable c] {α : Type} (yes no : SysM α) (left : Safe tid base yes)
    (right : Safe tid base no) : Safe tid base (if c then yes else no) := by
  split <;> assumption

theorem getState : Safe tid base (get : SysM Context) := of_keeps KernelKeeps.getState keepGet
theorem answer : Safe tid base readAnswer := of_keeps KernelKeeps.answer keepAnswer
theorem task : Safe tid base getCurrentTask :=
  of_keeps KernelKeeps.task (by unfold getCurrentTask; repeat' handler_event_step)
theorem current : Safe tid base getCurrent :=
  of_keeps KernelKeeps.current (by unfold getCurrent; repeat' handler_event_step)
theorem succeeds (err) : Safe tid base (readSucceedsOr err) :=
  of_keeps (KernelKeeps.succeeds err) (by unfold readSucceedsOr; repeat' handler_event_step)

theorem errors (es) : Safe tid base (readErrorAnswer? es) := by
  refine of_keeps ?_ (by unfold readErrorAnswer?; repeat' handler_event_step)
  intro c next v h ran
  exact (Reads.errors es ran) ▸ h

theorem listLoop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, Safe tid base (f x a)) : Safe tid base (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact ret z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply seq (each x z)
    rintro (_ | _) <;> first | exact ret _ | exact ih _

theorem rangeLoop {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, Safe tid base (f i a)) : Safe tid base (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact listLoop _ z f each

end Safe

/-! ## Primitives of the resume bodies -/

namespace Safe
variable {tid : Tid} {base : KernelData}
open Contracts.Reply.HandlerEvents Files.WriteActions LinuxUser.Syscalls.Socket

local macro "unfold_priv " mod:ident name:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore mod.getId.eraseMacroScopes name.getId.eraseMacroScopes)))

/-- A fatal SIGPIPE stages a non-SIGKILL group exit and emits nothing. -/
theorem fatal {c last : Context} {caller : Task} {status : ExitStatus} {value}
    (notKill : killedSig status = false) (lead : ∀ t, c.kernel.task? tid = some t → t.process = tid.toProcessId)
    (ready : Files.DeliveryReady c.kernel)
    (ran : (Exit.fatal caller.process status).run c = .ok (value,last)) :
    ResumeKillStep tid c.kernel last.kernel ∧ last.events = c.events := by
  by_cases init : caller.process = .namespaceInit
  · unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, init, ready.root] at ran
    contradiction
  have ok : caller.process.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit,init]
  cases grp : c.kernel.process? caller.process with
  | none =>
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ok, liftRequire,
      StateT.run_pure, Files.commit_group_eq, grp] at ran
    contradiction
  | some p =>
    obtain ⟨t,present,identity⟩ := Option.map_eq_some_iff.mp ready.init
    have peer := ChildKept.fewer_threads present (fun eq => init (eq.symm.trans identity))
    rw [fatal_run_with_peer status grp (Nat.ne_of_lt peer) ok] at ran
    cases ran
    exact ⟨ResumeKillStep.staged grp notKill lead, rfl⟩

theorem signal (target : Tid) (receiver : Task) :
    Safe tid base (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro lead c last out h ran
  have mask := MaskSteps.Safe.signal target receiver h.2 ran
  unfold Tkill.send at ran
  obtain ⟨delivery,mid,prep,tail⟩ := run_bind_ok ran
  obtain ⟨kernel, events⟩ := (privconst% ProvableZdr.Gate.Contracts.Reply.PipeSignalEvents
    ProvableZdr.Gate.Contracts.Reply.PipeSignalEvents.prepare) target receiver prep
  have prior : ResumeKillStep tid base mid.kernel := kernel.symm ▸ h.1
  cases delivery with
  | dropped result => cases tail; exact ⟨⟨prior, mask⟩, fun old => events.symm ▸ old⟩
  | queued info =>
    obtain ⟨_,next,queued,done_⟩ := run_bind_ok tail
    cases done_; cases queued
    refine ⟨⟨prior.trans (ResumeKillStep.of_views (fun p found => ⟨p, found, rfl, rfl⟩) ?_), mask⟩,
      fun old => events.symm ▸ old⟩
    rw [task?_modifyTask]
    split
    · rename_i same; subst same; simp only [Option.map_map, Function.comp_def]; rfl
    · rfl
  | fatal =>
    obtain ⟨caller,next,read,body⟩ := run_bind_ok tail
    obtain ⟨rfl,hit⟩ := run_getCurrentTask read
    unfold SendSignal.killCaller at body
    have ready : Files.DeliveryReady next.kernel := kernel.symm ▸ h.2.2
    obtain ⟨kill, same⟩ := fatal (by decide) (leader_of prior lead) ready body
    exact ⟨⟨prior.trans kill, mask⟩, fun old => same.symm ▸ events.symm ▸ old⟩

theorem sameTables {α} {op : SysM α} (mask : MaskSteps.Safe op)
    (frame : ∀ {c l value}, op.run c = .ok (value,l) →
      l.kernel.tasks = c.kernel.tasks ∧ l.kernel.processes = c.kernel.processes)
    (events : KeepsEvents op) : Safe tid base op :=
  of_step (fun ran => ResumeKillStep.tables (frame ran).1 (frame ran).2) mask events

theorem readBuffers (buffers n fault) : Safe tid base (LinuxUser.Syscalls.Files.readBuffers buffers n fault) :=
  setter (MaskSteps.Safe.readBuffers _ _ _) (SetterFrame.PipeIO.gather _ _ _)
    ((privconst% ProvableZdr.Gate.Contracts.Reply.PipeWriteEvents
      ProvableZdr.Gate.Contracts.Reply.PipeWriteEvents.read) _ _ _)

theorem scatterCount (buffers bytes count) : Safe tid base (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) :=
  setter (MaskSteps.Safe.scatterCount _ _ _) (SetterFrame.PipeIO.scatter _ _ _)
    (Contracts.Reply.TransferEvents.scatter _ _ _)

theorem socketHeld (file) : Safe tid base
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) :=
  setter (MaskSteps.Safe.socketHeld _)
    (SetterFrame.VsockCall.held _)
    (Contracts.Reply.TransferEvents.vsockHeld _)

theorem getPipe (file) : Safe tid base
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) file) := by
  refine setter (MaskSteps.Safe.getPipe _)
    ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.SetterFrame.PipeIO.held) _) ?_
  unfold_priv LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe
  repeat' handler_event_step

theorem pipeOf (id) : Safe tid base
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  refine setter (MaskSteps.Safe.pipeOf _)
    ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.SetterFrame.PipeIO.lookup) _) ?_
  unfold_priv LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf
  repeat' handler_event_step

theorem block (w) : Safe tid base (LinuxUser.Syscalls.block w) :=
  setter (MaskSteps.Safe.block _) (SetterFrame.blocking _) (Contracts.Reply.TransferEvents.blocking _)

theorem notifyAfterWrite (id first) : Safe tid base
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) :=
  setter (MaskSteps.Safe.notifyAfterWrite _ _)
    ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.SetterFrame.PipeIO.notify_after_write) _ _)
    ((privconst% ProvableZdr.Gate.Contracts.Reply.PipeWriteEvents ProvableZdr.Gate.Contracts.Reply.PipeWriteEvents.notify) _ _)

theorem setVsock (id : SocketId) (st : LinuxUser.Socket.VsockState) : Safe tid base
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) :=
  sameTables (MaskSteps.Safe.setVsock id st) (by rintro _ _ _ ⟨⟩; exact ⟨rfl,rfl⟩)
    ((privconst% ProvableZdr.Gate.Contracts.Reply.TransferEvents ProvableZdr.Gate.Contracts.Reply.TransferEvents.vsockSet) _ _)

theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) : Safe tid base
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  refine sameTables (MaskSteps.Safe.setPipe id p) (by rintro _ _ _ ⟨⟩; exact ⟨rfl,rfl⟩) ?_
  unfold_priv LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe
  unfold modifyKernel
  repeat' handler_event_step

theorem notifyReaders (id : PipeId) : Safe tid base
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  refine sameTables (MaskSteps.Safe.notifyReaders id) (by rintro _ _ _ ⟨⟩; exact ⟨rfl,rfl⟩) ?_
  unfold_priv LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders
  unfold modifyKernel
  repeat' handler_event_step

/-- A stream send appends one socket output event. -/
theorem emit (id : SocketId) (out) : Safe tid base (Network.emit id out) := by
  rintro _ ⟨k,answers,es,g,cpu⟩ _ _ h ⟨⟩
  refine ⟨h, fun old => NoExits.append old ?_⟩
  intro pid st mem
  simp at mem

end Safe

/-! ## The resume bodies of the gate's waits -/

namespace Safe
variable {tid : Tid} {base : KernelData}
open Contracts.Reply.HandlerEvents Files.WriteActions LinuxUser.Syscalls.Socket

local macro "kill_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Safe.getState
  | with_reducible exact Safe.task
  | with_reducible exact Safe.current
  | with_reducible exact Safe.answer
  | with_reducible apply Safe.succeeds
  | with_reducible apply Safe.errors
  | with_reducible apply Safe.readBuffers
  | with_reducible apply Safe.scatterCount
  | with_reducible apply Safe.socketHeld
  | with_reducible apply Safe.getPipe
  | with_reducible apply Safe.pipeOf
  | with_reducible apply Safe.block
  | with_reducible apply Safe.notifyAfterWrite
  | with_reducible apply Safe.signal
  | with_reducible apply Safe.setVsock
  | with_reducible apply Safe.setPipe
  | with_reducible apply Safe.notifyReaders
  | with_reducible apply Safe.emit
  | with_reducible apply Safe.ret
  | with_reducible apply Safe.stop
  | with_reducible apply Safe.branch
  | with_reducible refine Safe.seq ?_ (fun _ => ?_)
  | with_reducible refine Safe.listLoop _ _ _ (fun _ _ => ?_)
  | with_reducible refine Safe.rangeLoop _ _ _ (fun _ _ => ?_)
  | split)

theorem socketWait (it : SocketTransfer) (wait : VsockWait) : Safe tid base
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' kill_walk

/-- The reply passes (lean-x86): the reply's count, its bound, a discarded copy,
the answers ahead, and the pipe write pass's failure choice. -/
private theorem pipeCount : Safe tid base readCount := by unfold readCount; repeat' kill_walk

private theorem pipeDrop {α : Type} {op : SysM α} (keeps : Safe tid base op) : Safe tid base (discard op) := by
  show Safe tid base (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | kill_walk

private theorem pipeOfCount (available n : Nat) : Safe tid base (LinuxUser.Syscalls.Pipe.ReadChoice.ofCount available n) := by
  unfold LinuxUser.Syscalls.Pipe.ReadChoice.ofCount; repeat' kill_walk

private theorem pipePeek (n : Nat) : Safe tid base (peekAnswers n) := by unfold peekAnswers; repeat' kill_walk

private theorem pipeWriteChoice (chunks : Nat) : Safe tid base (LinuxUser.Syscalls.Pipe.WriteChoice.read chunks) := by
  unfold LinuxUser.Syscalls.Pipe.WriteChoice.read
  repeat' first | with_reducible exact pipePeek _ | with_reducible apply pipeDrop | kill_walk

theorem resumeReceive (it : SocketTransfer) (intr : Bool) :
    Safe tid base (Vsock.resumeTransfer it false intr) := by
  have receive : Safe tid base (Vsock.receive it true) := by
    unfold Vsock.receive
    repeat' first | with_reducible apply socketWait | with_reducible exact pipeCount | kill_walk
  unfold Vsock.resumeTransfer
  simp only [Bool.false_eq_true, ite_false]
  repeat' first | with_reducible exact receive | kill_walk

theorem resumeSend (it : SocketTransfer) (intr : Bool) :
    Safe tid base (Vsock.resumeTransfer it true intr) := by
  have broken (n flags) : Safe tid base (Stream.brokenPipe n flags) := by
    unfold Stream.brokenPipe
    repeat' kill_walk
  have gather (buffers n) : Safe tid base (Message.gather buffers n) := by
    unfold Message.gather
    repeat' first | with_reducible exact pipePeek _ | with_reducible apply pipeDrop | kill_walk
  have send : Safe tid base (Vsock.send it) := by
    unfold Vsock.send
    repeat' first | with_reducible apply broken | with_reducible apply gather
                  | with_reducible apply socketWait | kill_walk
  unfold Vsock.resumeTransfer
  simp only [ite_true]
  repeat' first | with_reducible exact send | kill_walk

set_option maxHeartbeats 1500000 in
theorem resumePipeWrite (file : OpenFileId) (buffers : List UserBuffer) (n written : Nat) :
    Safe tid base (Pipe.resumeWrite file buffers n written) := by
  have discardAnswer : Safe tid base (discard readAnswer) := by
    rintro _ ⟨k,answers,ev,g,cpu⟩ _ _ h run
    cases answers <;> cases run; exact ⟨h, id⟩
  have pass (opened id first) : Safe tid base ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers n written first) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
    repeat' first | with_reducible exact pipeCount | with_reducible apply pipeOfCount | with_reducible apply pipeWriteChoice | with_reducible apply pipeDrop | with_reducible exact discardAnswer | kill_walk
  unfold Pipe.resumeWrite
  repeat' first | with_reducible apply pass | kill_walk

theorem interruptRead (file : OpenFileId) : Safe tid base (Pipe.interruptRead file) := by
  unfold Pipe.interruptRead
  repeat' kill_walk

theorem interruptWrite (file : OpenFileId) (written : Nat) : Safe tid base (Pipe.interruptWrite file written) := by
  unfold Pipe.interruptWrite
  repeat' kill_walk

end Safe

/-! ## One chosen body -/

section Body
open Contracts.Reply.HandlerEvents Files.WriteActions LinuxUser.Syscalls.Socket

theorem keepDiscard {α : Type} {x : SysM α} (k : KeepsEvents x) : KeepsEvents (discard x) := by
  intro ctx v last ran
  have eq : (discard x).run ctx = (fun p => (PUnit.unit, p.2)) <$> x.run ctx := rfl
  rw [eq] at ran
  cases h : x.run ctx with
  | error e => rw [h] at ran; cases ran
  | ok p => rw [h] at ran; cases ran; exact k h

theorem memory_kill {tid : Tid} {k u : KernelData} (frame : Procs.MemoryFrame k u) : ResumeKillStep tid k u := by
  cases frame
  exact ResumeKillStep.tables rfl rfl

theorem sleep_events (sl : Sleep) : KeepsEvents (Time.Nanosleep.resume sl) ∧ KeepsEvents (Time.Nanosleep.interrupt sl) := by
  have time (clock) : KeepsEvents (Time.readTime clock) := by
    unfold Time.readTime setTime modifyKernel
    repeat' handler_event_step
  constructor
  · unfold Time.Nanosleep.resume Time.readExpiry
    repeat' first | apply time | (apply keepDiscard; unfold Time.readAtOrAfter) | handler_event_step
  · unfold Time.Nanosleep.interrupt
    repeat' first | apply time | apply keepWrite | handler_event_step

theorem wait_kill {tid : Tid} {c last : Context} {target status usage out}
    (ran : (Wait4.resume target status usage).run c = .ok (out,last)) : ResumeKillStep tid c.kernel last.kernel := by
  cases Procs.WaitCall.scan ran with
  | unchanged v same => rw [same]; exact .refl _ _
  | parked blockRun => exact ResumeKillStep.setter (SetterFrame.blocking _ blockRun)
  | reaped v caller pid g usage _ _ _ _ copies =>
    let accounted := (c.kernel.reapProcess pid).modifyProcess caller.process
      (fun p => {p with reapedUsage := p.reapedUsage.add usage})
    have kept : ResumeKillStep tid c.kernel accounted := by
      apply ResumeKillStep.of_views
      · intro p hit
        obtain ⟨old,was,_,group,leader⟩ := wait4_retained_signals _ _ _ _ _ hit
        exact ⟨old,was,group,leader⟩
      · have eq := congrArg (Option.map (fun v => (v.1, v.2.1))) (reap_task_signalView c.kernel pid tid)
        have same : accounted.task? tid = (c.kernel.reapProcess pid).task? tid := rfl
        rw [same]
        simpa only [Option.map_map,Function.comp_def,taskSignalView] using eq
    exact kept.trans (memory_kill copies)

/-- The chosen body of a gate wait keeps the child's kill fields and emits no exit event. -/
theorem body_kill {tid owner : Tid} {base : KernelData} {t e wait body} {c mid : Context} {out}
    (lead : ∀ t, base.task? tid = some t → t.process = tid.toProcessId)
    (gate : GateWait wait) (pick : Resume.ChosenBody owner t e wait body)
    (prior : ResumeKillStep tid base c.kernel) (ready : MaskSteps.ReadyRows c.kernel)
    (ran : body.run c = .ok (out,mid)) :
    ResumeKillStep tid base mid.kernel ∧ (NoExits c.events → NoExits mid.events) := by
  have viaSafe {op : SysM Outcome} (safe : Safe tid base op) (ran : op.run c = .ok (out,mid)) :
      ResumeKillStep tid base mid.kernel ∧ (NoExits c.events → NoExits mid.events) :=
    let r := safe lead ⟨prior, ready⟩ ran
    ⟨r.1.1, r.2⟩
  have viaSetter {op : SysM Outcome} (fr : SetterFrame.Action op) (ev : KeepsEvents op)
      (ran : op.run c = .ok (out,mid)) :
      ResumeKillStep tid base mid.kernel ∧ (NoExits c.events → NoExits mid.events) :=
    ⟨prior.trans (ResumeKillStep.setter (fr ran)), fun old => (ev ran) ▸ old⟩
  cases wait <;> try exact False.elim gate
  case socket w =>
    cases w <;> try exact False.elim gate
    rename_i w
    cases w with
    | connect =>
      cases pick <;> rename_i eq <;> cases eq <;>
        exact viaSetter (SetterFrame.VsockCall.resume _ _) (Contracts.Reply.TransferEvents.vsockConnectResume _ _) ran
    | send => cases pick <;> rename_i eq <;> cases eq <;> exact viaSafe (Safe.resumeSend _ _) ran
    | receive => cases pick <;> rename_i eq <;> cases eq <;> exact viaSafe (Safe.resumeReceive _ _) ran
  case pipeRead | pipeReadv =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact viaSafe (Safe.interruptRead _) ran
    | retry eq =>
      cases eq
      exact viaSetter (SetterFrame.PipeIO.resume_read _ _ _) (Contracts.Reply.TransferEvents.pipeReadResume _ _ _) ran
  case pipeWrite | pipeWritev =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact viaSafe (Safe.interruptWrite _ _) ran
    | retry eq => cases eq; exact viaSafe (Safe.resumePipeWrite _ _ _ _) ran
  case child =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; cases ran; exact ⟨prior, id⟩
    | retry eq =>
      cases eq
      exact ⟨prior.trans (wait_kill ran), fun old => (Contracts.Reply.wait_resume_events _ _ _ ran) ▸ old⟩
  case pause => cases pick <;> rename_i eq <;> cases eq <;> cases ran <;> exact ⟨prior, id⟩
  case sleep =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact viaSetter (SetterFrame.ClockRead.sleep_interrupt _) (sleep_events _).2 ran
    | retry eq => cases eq; exact viaSetter (SetterFrame.ClockRead.sleep_resume _) (sleep_events _).1 ran

end Body

end ProvableZdr.Gate.Proof.KfSigkill
