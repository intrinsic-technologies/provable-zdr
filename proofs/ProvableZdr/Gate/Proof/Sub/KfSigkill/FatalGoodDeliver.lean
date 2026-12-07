import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalGood
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentDeliver
import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillDeliver

/-! # The child's status fields through delivery and completion

`ConditionalStep` through `deliverSignals` under `Files.DeliveryReady`, the delivery loop of the parent's
`ReplyCurrentDeliver.lean` (copied, `ConditionalStep` in place of `ResumeKillStep`):

* a dequeue keeps every exit field and only drops queue entries (`dequeue_good`);
* a fatal default action on the child's group is a staged group exit (`staged_good_when`): the delivering
  task is the child itself (`LeaderT`), and its signal came from the child's queues, which hold only
  SIGKILL while the child is good;
* the namespace-init group never takes a fatal action (`Files.fatal_init`).

Completion (`completeSyscall_good`) takes `Procs.TaskLeaders` at the handler's kernel. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM

/-! ## Single updates -/

theorem ConditionalStep.modify {L : ExitConditions} {tid q : Tid} (k : KernelData) (f : Task → Task)
    (work : ∀ t, (f t).exitWork = t.exitWork) (pend : ∀ t, (f t).pendingSignals = t.pendingSignals) :
    ConditionalStep L tid k (k.modifyTask q f) := by
  refine ConditionalStep.of_views (fun p found => ⟨p, found, rfl, rfl, fun _ m => .inl m⟩) ?_
  intro t hit
  rw [task?_modifyTask] at hit
  split at hit
  · rename_i eq
    subst eq
    cases hk : k.task? q with
    | none => simp [hk] at hit
    | some old =>
      simp only [hk, Option.map_some, Option.some.injEq] at hit
      subst hit
      exact ⟨old, rfl, (work old).symm, fun _ m => .inl ((pend old) ▸ m)⟩
  · exact ⟨t, hit, rfl, fun _ m => .inl m⟩

theorem dequeue_task_other {k : KernelData} {o q : Tid} {task : Task} (info : Signal.Info) (ne : o ≠ q) :
    (dequeueSignal k o task info).task? q = k.task? q := by
  unfold dequeueSignal
  split
  · change (KernelData.modifyTask _ o _).task? q = _
    simp only [task?_modifyTask, task?_setTask, ne, ite_false]
  · change (KernelData.modifyTask _ o _).task? q = _
    simp only [task?_modifyTask, ne, ite_false]
    rfl

theorem dequeue_good {L : ExitConditions} {tid o : Tid} {k : KernelData} {task : Task} (found : k.task? o = some task)
    (info : Signal.Info) : ConditionalStep L tid k (dequeueSignal k o task info) := by
  obtain ⟨procs, tasks, pend⟩ := dequeue_views found info
  apply ConditionalStep.of_views
  · intro p hit
    obtain ⟨old, was, g, l, sh⟩ := procs _ p hit
    exact ⟨old, was, g, l, fun i m => .inl (sh i m)⟩
  · intro t hit
    have row := tasks tid
    rw [hit] at row
    cases hk : k.task? tid with
    | none => simp [hk] at row
    | some old =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at row
      refine ⟨old, rfl, row.2.symm, fun i m => .inl ?_⟩
      by_cases same : o = tid
      · subst same
        rw [found] at hk
        cases hk
        exact pend t hit i m
      · rw [dequeue_task_other info same, hk] at hit
        cases hit
        exact m

/-! ## A staged group exit -/

/-- Staging a group exit. On the child's group, the committed status is good when the group had none,
and the child's task is then present, so no leader status was published. -/
theorem staged_good_when {L : ExitConditions} {tid : Tid} {k : KernelData} {pid : ProcessId} {proc : Process}
    {status : ExitStatus} (other : tid ≠ pid1) (found : k.process? pid = some proc)
    (lead : LeaderT tid k)
    (statusGood : pid = tid.toProcessId → proc.groupExit = none → ConditionalStatus L status)
    (present : pid = tid.toProcessId → proc.groupExit = none → (k.task? tid).isSome = true) :
    ConditionalStep L tid k (startGroupExitMembers k pid proc status (k.threadsInOrder pid)) := by
  have core := (startGroup_sig (owner := pid1) k pid proc status (k.threadsInOrder pid) found
    (fun m mem => (InitSame.threadsInOrder_mem mem).2)).1
  have origin : ∀ work, ((startGroupExitMembers k pid proc status (k.threadsInOrder pid)).task? tid).bind
      Task.exitWork = some work → (k.task? tid).bind Task.exitWork = some work ∨
        work.status = proc.groupExit.getD status :=
    fun _ seen => startGroupExit_work_origin k pid proc status _ tid seen
  have commits := startGroupExit_commits k found status (k.threadsInOrder pid)
  have leaderRow := startGroupExit_leader k pid tid.toProcessId proc status (k.threadsInOrder pid)
  have otherGroup : pid ≠ tid.toProcessId →
      (startGroupExitMembers k pid proc status (k.threadsInOrder pid)).process? tid.toProcessId =
        k.process? tid.toProcessId := by
    intro ne
    refine (startGroupExit_other k pid tid.toProcessId proc status ?_).1
    intro c
    exact ne (Std.LawfulEqOrd.eq_of_compare c)
  have notMember : pid ≠ tid.toProcessId → ∀ x ∈ k.threadsInOrder pid, x.1 ≠ tid := by
    intro ne x mem eq
    obtain ⟨hit, proc'⟩ := InitSame.threadsInOrder_mem mem
    rw [eq] at hit
    have := lead _ hit
    rw [proc'] at this
    exact ne this
  have workOther : pid ≠ tid.toProcessId →
      ((startGroupExitMembers k pid proc status (k.threadsInOrder pid)).task? tid).bind Task.exitWork =
        (k.task? tid).bind Task.exitWork :=
    fun ne => ResumeKillStep.staged_work_other (notMember ne)
  have ne1 : tid.toProcessId ≠ .namespaceInit := toProcessId_ne other
  generalize startGroupExitMembers k pid proc status (k.threadsInOrder pid) = u at *
  -- the committed status of the child's group is good
  have fresh : ∀ g : Good L tid k, pid = tid.toProcessId → ConditionalStatus L (proc.groupExit.getD status) := by
    intro g same
    cases g0 : proc.groupExit with
    | none => exact statusGood same g0
    | some x =>
      subst same
      exact g.group proc x found g0
  -- the child's group keeps its leader status
  have leaderBack : ∀ p, u.process? tid.toProcessId = some p → ∃ old,
      k.process? tid.toProcessId = some old ∧ old.leaderExitStatus = p.leaderExitStatus := by
    intro p hit
    rw [hit] at leaderRow
    cases hk : k.process? tid.toProcessId with
    | none => simp [hk] at leaderRow
    | some old =>
      simp only [hk, Option.map_some, Option.some.injEq] at leaderRow
      exact ⟨old, rfl, leaderRow.symm⟩
  refine ConditionalStep.cond fun g =>
    ⟨fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · -- group
    intro p st hit ex
    by_cases same : pid = tid.toProcessId
    · have c := commits
      subst same
      rw [hit] at c
      simp only [Option.bind_some, ex, Option.some.injEq] at c
      rw [c]
      exact fresh g rfl
    · rw [otherGroup same] at hit
      exact g.group p st hit ex
  · -- leader
    intro p st hit ex
    obtain ⟨old, was, l⟩ := leaderBack p hit
    exact g.leader old st was (l.trans ex)
  · -- work
    intro t w hit ex
    rcases origin w (by simp [hit, ex]) with old | new
    · cases hk : k.task? tid with
      | none => simp [hk] at old
      | some t0 =>
        have w0 : t0.exitWork = some w := by simpa [hk] using old
        exact g.work t0 w hk w0
    · by_cases same : pid = tid.toProcessId
      · rw [new]; exact fresh g same
      · have wo := workOther same
        rw [hit] at wo
        simp only [Option.bind_some, ex] at wo
        cases hk : k.task? tid with
        | none => simp [hk] at wo
        | some t0 =>
          have w0 : t0.exitWork = some w := by simpa [hk] using wo.symm
          exact g.work t0 w hk w0
  · -- pending
    intro t hit i mem
    rcases core.pending tid t other hit i mem with ⟨old, was, m⟩ | ⟨kill, _⟩ | ⟨bad, _⟩
    · exact g.pending old was i m
    -- loadinit's SigCore states the kill alternative as `i = Info.unqueued SIGKILL`; `Good` keeps the number.
    · first | exact kill | exact congrArg Signal.Info.number kill
    · exact absurd bad other
  · -- shared
    intro p hit i mem
    rcases core.shared _ p ne1 hit i mem with ⟨old, was, m⟩ | ⟨kill, _⟩
    · exact g.shared old was i m
    · first | exact kill | exact congrArg Signal.Info.number kill
  · -- zombie
    intro p st hit ex
    obtain ⟨old, was, l⟩ := leaderBack p hit
    have gone := g.zombie old st was (l.trans ex)
    cases hu : u.task? tid with
    | none => rfl
    | some t =>
      have back := core.back tid (by simp [hu])
      rw [gone] at back
      cases back
  · -- published
    intro st pub present'
    by_cases same : pid = tid.toProcessId
    · subst same
      cases g0 : proc.groupExit with
      | none =>
        exfalso
        have alive := present rfl g0
        rw [found] at pub
        simp only [Option.bind_some, Process.exitStatus] at pub
        obtain ⟨l, hl, _⟩ := Option.map_eq_some_iff.mp pub
        have gone := g.zombie proc l found hl
        rw [gone] at alive
        cases alive
      | some x =>
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp present'
        have c := commits
        rw [hp] at c
        simp only [Option.bind_some, g0, Option.getD_some] at c
        obtain ⟨old, was, l⟩ := leaderBack p hp
        rw [found] at was
        cases was
        rw [found] at pub
        rw [hp]
        simp only [Option.bind_some, Process.exitStatus] at pub ⊢
        rw [c, ← l]
        rw [g0] at pub
        exact pub
    · rw [otherGroup same]
      exact pub
  · -- group presence
    intro present'
    exact core.backGroup _ present'
  · -- exiting
    intro ex t hit
    have back := core.back tid (by simp [hit])
    obtain ⟨old, was⟩ := Option.isSome_iff_exists.mp back
    obtain ⟨w, ph⟩ := ex old was
    have keep := core.exiting tid t old hit was (by simp [work_of_exiting ph])
    obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp keep
    exact ⟨w', exiting_of_work hw'⟩
  · -- task presence
    exact core.back tid

/-! ## Return to user mode -/

theorem refresh_good {L : ExitConditions} {tid q : Tid} {k u : KernelData} (refreshed : Rseq.refresh k q = .ok u) :
    ConditionalStep L tid k u := by
  have view (x) := rseq_refresh_view (q := x) refreshed
  have distinct : q ≠ (⟨q.val+1⟩ : Tid) := by
    intro eq
    have bad := congrArg Tid.val eq
    change q.val = q.val+1 at bad
    omega
  have procs : u.processes = k.processes := congrArg Prod.fst (rseq_refresh_other distinct refreshed).1
  exact ConditionalStep.setter ⟨fun x => by
    simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map Prod.snd) (view x),
    fun x => by simp only [KernelData.process?, procs]⟩

theorem onUserReturn_good {L : ExitConditions} {tid : Tid} {result : Step.Result} {u : KernelState} {q : Tid} {es}
    (done : Rseq.onUserReturn q result = .next u es) :
    ∃ mid, result = .next mid es ∧ ConditionalStep L tid mid.external u.external := by
  cases result <;> try contradiction
  rename_i mid events
  simp only [Rseq.onUserReturn] at done
  cases ref : Rseq.refreshIfNotified mid.external q with
  | error stop => rw [ref] at done; cases stop <;> contradiction
  | ok k =>
    rw [ref] at done
    cases done
    refine ⟨mid, rfl, ?_⟩
    unfold Rseq.refreshIfNotified at ref
    split at ref
    · exact refresh_good ref
    · cases ref; exact .refl _

/-! ## The delivery loop -/

theorem deliverZero_good {L : ExitConditions} {s u : KernelState} {tid o : Tid} {events after interrupted growths}
    (step : Engine.deliverSignalsUpTo P 0 s o events interrupted growths = .next u after) :
    ConditionalStep L tid s.external u.external := by
  let cleared := s.external.modifyTask o fun t => {t with sharedSignalWake := false}
  let next := if (s.external.task? o).any (·.sharedSignalWake) then cleared else s.external
  have ext : u.external = next := by
    change (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := next} events interrupted = .next u after at step
    cases interrupted with
    | none => cases step; rfl
    | some pair => obtain ⟨number, code⟩ := pair; cases step; rfl
  rw [ext]; dsimp only [next]; split
  · exact ConditionalStep.modify _ _ (fun _ => rfl) (fun _ => rfl)
  · exact .refl _

/-- The delivery loop of a task in its own group under `DeliveryReady`. -/
theorem deliverUpTo_good (fuel : Nat) {L : ExitConditions} {s u : KernelState} {tid o : Tid} (other : tid ≠ pid1)
    (ready : Files.DeliveryReady s.external) (leadO : LeaderT o s.external) (lead : LeaderT tid s.external)
    {events interrupted growths es}
    (edge : Engine.deliverSignalsUpTo P fuel s o events interrupted growths = .next u es) :
    ConditionalStep L tid s.external u.external := by
  induction fuel generalizing s with
  | zero => exact deliverZero_good edge
  | succ fuel ih =>
    cases found : s.external.task? o with
    | none =>
      have same : Engine.deliverSignalsUpTo P (fuel+1) s o events interrupted growths =
          Engine.deliverSignalsUpTo P 0 s o events interrupted growths := by
        simp [Engine.deliverSignalsUpTo, found]
      rw [same] at edge
      exact deliverZero_good edge
    | some task =>
    cases chosen : task.nextSignal? <|> task.nextSignal? (s.external.sharedForDelivery task) with
    | none => rw [delivery_no_candidate found chosen] at edge; exact deliverZero_good edge
    | some info =>
    cases group : s.external.process? task.process with
    | none => simp [Engine.deliverSignalsUpTo, found, chosen, group] at edge
    | some proc =>
    let mid : KernelState := {s with external := dequeueSignal s.external o task info}
    have deq : ConditionalStep L tid s.external mid.external := dequeue_good found info
    have readyMid : Files.DeliveryReady mid.external := (Files.dequeue_signal_frame (info := info) ready found).2
    have leadOMid : LeaderT o mid.external := dequeue_leader found info leadO
    have leadMid : LeaderT tid mid.external := dequeue_leader found info lead
    cases ignored : (proc.action info.number).ignores info.number with
    | true =>
      rw [(delivery_ignored_branch found group chosen ignored fuel events interrupted growths).1] at edge
      exact deq.trans (ih readyMid leadOMid leadMid edge)
    | false =>
      have defaulted : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases ready.actions _ _ group info.number with d | ig
        · exact d
        · simp [Signal.Action.ignores, ig] at ignored
      rw [delivery_default_branch found group chosen ignored defaulted fuel events interrupted growths] at edge
      by_cases dropped : (mid.external.unkillable task.process && !Signal.unblockable info.number) = true
      · rw [if_pos dropped] at edge
        exact deq.trans (ih readyMid leadOMid leadMid edge)
      · rw [if_neg dropped] at edge
        cases action : Signal.defaultAction info.number with
        | ignore | stop => rw [action] at edge; cases edge
        | terminate core =>
          rw [action] at edge
          obtain ⟨t, p, ht, hp, ident, _, _, _⟩ := dequeue_queue_origin found group info
          by_cases init : task.process = .namespaceInit
          · rw [init] at edge
            exact ((privconst% ProvableZdr.Gate.Proof.Files.CreateRun ProvableZdr.Gate.Proof.Files.fatal_init)
              readyMid.root edge).elim
          obtain ⟨ue, _⟩ := child_fatal_ready (s := mid) readyMid init hp _ _ _ edge
          rw [ue]
          -- the delivering task is the child when the group is the child's
          have isChild : task.process = tid.toProcessId → o = tid := by
            intro same
            refine Classical.byContradiction fun ne => ?_
            exact toProcessId_ne ne ((leadO task found).symm.trans same)
          refine ConditionalStep.cond fun g => deq.trans (staged_good_when other hp leadMid ?_ ?_)
          · intro same _
            obtain rfl := isChild same
            have num : info.number = Signal.SIGKILL := by
              obtain priv | ⟨g', lookup, sh⟩ := delivery_queue_origin s.external task chosen
              · exact g.pending task found info priv
              · rw [same] at lookup
                exact g.shared g' lookup info sh
            show ConditionalStatus L (.killed info.number core)
            exact .inl num
          · intro same _
            obtain rfl := isChild same
            rw [ht]
            rfl

/-- `deliverSignals` of a task in its own group under `DeliveryReady`. -/
theorem deliverSignals_good {L : ExitConditions} {s u : KernelState} {tid o : Tid} (other : tid ≠ pid1)
    (ready : Files.DeliveryReady s.external) (leadO : LeaderT o s.external) (lead : LeaderT tid s.external)
    {events interrupted growths es}
    (edge : Engine.deliverSignals P s o events interrupted growths = .next u es) :
    ConditionalStep L tid s.external u.external := by
  unfold Engine.deliverSignals at edge
  obtain ⟨mid, scan, ret⟩ := onUserReturn_good (L := L) (tid := tid) edge
  refine ConditionalStep.trans ?_ ret
  split at scan
  · split at scan
    · exact deliverUpTo_good _ other ready leadO lead scan
    · have same : mid.external = s.external := KernelFrame.finish_external scan
      rw [same]; exact .refl _
  · have same : mid.external = s.external := KernelFrame.finish_external scan
    rw [same]; exact .refl _

/-! ## Completion -/

/-- Completing a syscall: the caller returns to user mode and takes its signals, or is deselected. -/
theorem completeSyscall_good {L : ExitConditions} {s u : KernelState} {tid o : Tid} {r : Result} {es}
    (other : tid ≠ pid1) (ready : Files.DeliveryReady r.kernel)
    (leaders : Procs.TaskLeaders r.kernel)
    (noRestore : ∀ c f, r.outcome ≠ .restores c f)
    (completed : Engine.completeSyscall P s o r = .next u es) :
    ConditionalStep L tid r.kernel u.external := by
  have lead : LeaderT tid r.kernel := fun t hit => leaders tid t hit
  cases out : r.outcome with
  | returns v =>
    obtain ⟨call, _, resumed, exitNone, delivery⟩ := completeSyscall_return_delivery out completed
    have hit : r.kernel.task? o = some call.task := Option.eq_some_of_isSome call.present
    let next : Task := {call.task with phase := .user}
    have nextWork : next.exitWork = call.task.exitWork := by
      rw [exitNone]; simp [next, Task.exitWork]
    have step1 : ConditionalStep L tid r.kernel (r.kernel.setTask o next) :=
      ConditionalStep.set hit next nextWork rfl
    have leadO : LeaderT o r.kernel := fun t h => leaders o t h
    refine step1.trans (deliverSignals_good other ?_ (LeaderT.setTask hit next rfl leadO)
      (LeaderT.setTask hit next rfl lead) delivery)
    refine ⟨ready.root, ?_, ready.actions⟩
    change ((r.kernel.setTask o next).task? pid1).map _ = _
    rw [LinuxUserProofs.task?_setTask]
    split
    · rename_i eq
      subst eq
      have old := ready.init
      rw [hit] at old
      exact old
    · exact ready.init
  | executes e sp =>
    simp only [Engine.completeSyscall, Rseq.guardTransition, out] at completed
    split at completed
    · split at completed
      · rename_i x caller before cur ct bt
        split at completed
        · contradiction
        · exact deliverSignals_good other ready (fun t h => leaders x t h) lead completed
      · contradiction
    · contradiction
  | restores c f => exact absurd out (noRestore c f)
  | blocked =>
    simp only [Engine.completeSyscall, Rseq.guardTransition, out] at completed
    repeat' (first | contradiction | split at completed)
    all_goals cases completed
    · exact ConditionalStep.tables rfl rfl
    · exact (ConditionalStep.modify (q := o) r.kernel Rseq.scheduleRefresh (fun _ => rfl) (fun _ => rfl)).trans
        (ConditionalStep.tables rfl rfl)
  | exits =>
    simp only [Engine.completeSyscall, Rseq.guardTransition, out] at completed
    repeat' (first | contradiction | split at completed)
    cases completed; exact .refl _

end ProvableZdr.Gate.Proof.KfSigkill
