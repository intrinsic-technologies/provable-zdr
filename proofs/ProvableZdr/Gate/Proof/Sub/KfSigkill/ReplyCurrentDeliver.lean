import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentBase

/-! # The child's kill fields through delivery and completion

`ResumeKillStep` through `deliverSignals` under `Files.DeliveryReady` and `KillReady`, the delivery loop of
`SigReady.lean` with `ResumeKillStep` in place of `SigStep`:

* a dequeue keeps every exit field (`dequeue_kill`) and `KillReady` (`dequeue_ready`);
* a fatal default action on the child's group is a staged group exit (`staged_gen`): its status is a
  SIGKILL only when a SIGKILL was queued, and `KillReady` makes the child already dying then;
* the namespace-init group never takes a fatal action (`Files.fatal_init`).

Completion (`completeSyscall_kill`) takes the main proof's `MaskSteps.Rows` and `Procs.TaskLeaders` at the
handler's kernel: the task that delivers runs in its own group with no exit work, so `KillReady`
holds for it. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM

/-! ## Single updates -/

theorem ResumeKillStep.modify {tid q : Tid} (k : KernelData) (f : Task → Task)
    (proc : ∀ t, (f t).process = t.process) (work : ∀ t, (f t).exitWork = t.exitWork) :
    ResumeKillStep tid k (k.modifyTask q f) := by
  refine ResumeKillStep.of_views (fun p found => ⟨p, found, rfl, rfl⟩) ?_
  rw [task?_modifyTask]
  split
  · rename_i eq
    subst eq
    cases k.task? q <;> simp [proc, work]
  · rfl

theorem dyingK_setTask {tid q : Tid} {k : KernelData} {t : Task} (hit : k.task? q = some t) (next : Task)
    (work : next.exitWork = t.exitWork) : dyingK tid (k.setTask q next) = dyingK tid k := by
  unfold dyingK
  have procs : (k.setTask q next).process? tid.toProcessId = k.process? tid.toProcessId := rfl
  rw [procs, task?_setTask]
  split
  · rename_i eq
    subst eq
    simp [hit, work]
  · rfl

theorem KillReady.setTask {tid o : Tid} {k : KernelData} {t : Task} (hit : k.task? o = some t) (next : Task)
    (proc : next.process = t.process) (pend : next.pendingSignals = t.pendingSignals)
    (work : next.exitWork = t.exitWork) (ready : KillReady tid o k) : KillReady tid o (k.setTask o next) := by
  intro t' p ht member hp fresh i queued num
  rw [dyingK_setTask hit next work]
  rw [task?_setTask] at ht
  simp only [ite_true, Option.some.injEq] at ht
  subst ht
  exact ready t p hit (proc ▸ member) hp fresh i (pend ▸ queued) num

theorem LeaderT.setTask {tid q : Tid} {k : KernelData} {t : Task} (hit : k.task? q = some t) (next : Task)
    (proc : next.process = t.process) (lead : LeaderT tid k) : LeaderT tid (k.setTask q next) := by
  intro t' found
  rw [task?_setTask] at found
  split at found
  · rename_i eq
    subst eq
    cases found
    rw [proc]
    exact lead t hit
  · exact lead t' found

theorem refresh_kill {tid q : Tid} {k u : KernelData} (refreshed : Rseq.refresh k q = .ok u) :
    ResumeKillStep tid k u := by
  have view (x) := rseq_refresh_view (q := x) refreshed
  have distinct : q ≠ (⟨q.val+1⟩ : Tid) := by
    intro eq
    have bad := congrArg Tid.val eq
    change q.val = q.val+1 at bad
    omega
  have procs : u.processes = k.processes := congrArg Prod.fst (rseq_refresh_other distinct refreshed).1
  exact ResumeKillStep.setter ⟨fun x => by
    simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map Prod.snd) (view x),
    fun x => by simp only [KernelData.process?, procs]⟩

theorem onUserReturn_kill {tid : Tid} {result : Step.Result} {u : KernelState} {q : Tid} {es}
    (done : Rseq.onUserReturn q result = .next u es) :
    ∃ mid, result = .next mid es ∧ ResumeKillStep tid mid.external u.external := by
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
    · exact refresh_kill ref
    · cases ref; exact .refl _ _

/-! ## The delivery loop -/

theorem deliverZero_kill {s u : KernelState} {tid o : Tid} {events after interrupted growths}
    (step : Engine.deliverSignalsUpTo P 0 s o events interrupted growths = .next u after) :
    ResumeKillStep tid s.external u.external := by
  let cleared := s.external.modifyTask o fun t => {t with sharedSignalWake := false}
  let next := if (s.external.task? o).any (·.sharedSignalWake) then cleared else s.external
  have ext : u.external = next := by
    change (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := next} events interrupted = .next u after at step
    cases interrupted with
    | none => cases step; rfl
    | some pair => obtain ⟨number, code⟩ := pair; cases step; rfl
  rw [ext]; dsimp only [next]; split
  · exact ResumeKillStep.modify _ _ (fun _ => rfl) (fun _ => rfl)
  · exact .refl _ _

/-- The delivery loop of any task under `DeliveryReady` and `KillReady`. -/
theorem deliverUpTo_kill (fuel : Nat) {s u : KernelState} {tid o : Tid}
    (ready : Files.DeliveryReady s.external) (kr : KillReady tid o s.external) (lead : LeaderT tid s.external)
    {events interrupted growths es}
    (edge : Engine.deliverSignalsUpTo P fuel s o events interrupted growths = .next u es) :
    ResumeKillStep tid s.external u.external := by
  induction fuel generalizing s with
  | zero => exact deliverZero_kill edge
  | succ fuel ih =>
    cases found : s.external.task? o with
    | none =>
      have same : Engine.deliverSignalsUpTo P (fuel+1) s o events interrupted growths =
          Engine.deliverSignalsUpTo P 0 s o events interrupted growths := by
        simp [Engine.deliverSignalsUpTo, found]
      rw [same] at edge
      exact deliverZero_kill edge
    | some task =>
    cases chosen : task.nextSignal? <|> task.nextSignal? (s.external.sharedForDelivery task) with
    | none => rw [delivery_no_candidate found chosen] at edge; exact deliverZero_kill edge
    | some info =>
    cases group : s.external.process? task.process with
    | none => simp [Engine.deliverSignalsUpTo, found, chosen, group] at edge
    | some proc =>
    let mid : KernelState := {s with external := dequeueSignal s.external o task info}
    have deq : ResumeKillStep tid s.external mid.external := dequeue_kill found info
    have readyMid : Files.DeliveryReady mid.external := (Files.dequeue_signal_frame (info := info) ready found).2
    have krMid : KillReady tid o mid.external := dequeue_ready found info kr
    have leadMid : LeaderT tid mid.external := dequeue_leader found info lead
    cases ignored : (proc.action info.number).ignores info.number with
    | true =>
      rw [(delivery_ignored_branch found group chosen ignored fuel events interrupted growths).1] at edge
      exact deq.trans (ih readyMid krMid leadMid edge)
    | false =>
      have defaulted : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases ready.actions _ _ group info.number with d | ig
        · exact d
        · simp [Signal.Action.ignores, ig] at ignored
      rw [delivery_default_branch found group chosen ignored defaulted fuel events interrupted growths] at edge
      by_cases dropped : (mid.external.unkillable task.process && !Signal.unblockable info.number) = true
      · rw [if_pos dropped] at edge
        exact deq.trans (ih readyMid krMid leadMid edge)
      · rw [if_neg dropped] at edge
        cases action : Signal.defaultAction info.number with
        | ignore | stop => rw [action] at edge; cases edge
        | terminate core =>
          rw [action] at edge
          obtain ⟨t, p, ht, hp, ident, actions, _, _⟩ := dequeue_queue_origin found group info
          by_cases init : task.process = .namespaceInit
          · rw [init] at edge
            exact ((privconst% ProvableZdr.Gate.Proof.Files.CreateRun ProvableZdr.Gate.Proof.Files.fatal_init)
              readyMid.root edge).elim
          obtain ⟨ue, _⟩ := child_fatal_ready (s := mid) readyMid init hp _ _ _ edge
          rw [ue]
          refine deq.trans (staged_gen hp ?_ leadMid)
          intro same fresh ks
          have num : info.number = Signal.SIGKILL := by
            simpa [killedSig] using ks
          obtain ⟨old, was, g, _, _⟩ := (dequeue_views found info).1 _ p hp
          rw [group] at was
          obtain rfl : proc = old := Option.some.inj was
          show dyingK tid (dequeueSignal s.external o task info) = true
          rw [dequeue_dying found info]
          have groupTid : s.external.process? tid.toProcessId = some proc := by rw [← same]; exact group
          refine kr task proc found same groupTid (g ▸ fresh) info ?_ num
          obtain priv | ⟨g', lookup, sh⟩ := delivery_queue_origin s.external task chosen
          · exact .inl priv
          · rw [group] at lookup
            cases lookup
            exact .inr sh

/-- `deliverSignals` of any task under `DeliveryReady` and `KillReady`. -/
theorem deliverSignals_kill {s u : KernelState} {tid o : Tid}
    (ready : Files.DeliveryReady s.external) (kr : KillReady tid o s.external) (lead : LeaderT tid s.external)
    {events interrupted growths es}
    (edge : Engine.deliverSignals P s o events interrupted growths = .next u es) :
    ResumeKillStep tid s.external u.external := by
  unfold Engine.deliverSignals at edge
  obtain ⟨mid, scan, ret⟩ := onUserReturn_kill (tid := tid) edge
  refine ResumeKillStep.trans ?_ ret
  split at scan
  · split at scan
    · exact deliverUpTo_kill _ ready kr lead scan
    · have same : mid.external = s.external := KernelFrame.finish_external scan
      rw [same]; exact .refl _ _
  · have same : mid.external = s.external := KernelFrame.finish_external scan
    rw [same]; exact .refl _ _

/-! ## Completion -/

/-- `KillReady` for a task in its own group with no exit work, from the main proof's rows. -/
theorem KillReady.of_leaders {tid o : Tid} {k : KernelData} (rows : MaskSteps.Rows k)
    (leaders : Procs.TaskLeaders k) (work : ∀ t, k.task? o = some t → t.exitWork = none) :
    KillReady tid o k :=
  KillReady.of_rows rows (fun t hit => ⟨leaders o t hit, work t hit⟩)

/-- Completing a syscall: the caller returns to user mode and takes its signals, or is deselected. -/
theorem completeSyscall_kill {s u : KernelState} {tid o : Tid} {r : Result} {es}
    (ready : Files.DeliveryReady r.kernel) (rows : MaskSteps.Rows r.kernel)
    (leaders : Procs.TaskLeaders r.kernel)
    (noRestore : ∀ c f, r.outcome ≠ .restores c f)
    (completed : Engine.completeSyscall P s o r = .next u es) :
    ResumeKillStep tid r.kernel u.external := by
  have lead : LeaderT tid r.kernel := fun t hit => leaders tid t hit
  cases out : r.outcome with
  | returns v =>
    obtain ⟨call, _, resumed, exitNone, delivery⟩ := completeSyscall_return_delivery out completed
    have hit : r.kernel.task? o = some call.task := Option.eq_some_of_isSome call.present
    let next : Task := {call.task with phase := .user}
    have nextWork : next.exitWork = call.task.exitWork := by
      rw [exitNone]; simp [next, Task.exitWork]
    have step1 : ResumeKillStep tid r.kernel (r.kernel.setTask o next) :=
      ResumeKillStep.set hit next rfl nextWork
    have kr : KillReady tid o r.kernel :=
      KillReady.of_leaders rows leaders (fun t h => by rw [hit] at h; cases h; exact exitNone)
    refine step1.trans (deliverSignals_kill ?_ (kr.setTask hit next rfl rfl nextWork)
      (lead.setTask hit next rfl) delivery)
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
        · rename_i agree
          have userPhase : caller.phase.isUser = true := by
            cases h : caller.phase.isUser
            · simp [h] at agree
            · rfl
          have callerAt : r.kernel.task? x = some caller := by
            simpa [KernelData.currentTask?, cur] using ct
          have callerWork : caller.exitWork = none := by
            unfold Task.exitWork
            cases h : caller.phase <;> simp_all [Task.Phase.isUser]
          have kr : KillReady tid x r.kernel :=
            KillReady.of_leaders rows leaders (fun t h => by rw [callerAt] at h; cases h; exact callerWork)
          exact deliverSignals_kill ready kr lead completed
      · contradiction
    · contradiction
  | restores c f => exact absurd out (noRestore c f)
  | blocked =>
    simp only [Engine.completeSyscall, Rseq.guardTransition, out] at completed
    repeat' (first | contradiction | split at completed)
    all_goals cases completed
    · exact ResumeKillStep.tables rfl rfl
    · exact (ResumeKillStep.modify (q := o) r.kernel Rseq.scheduleRefresh (fun _ => rfl) (fun _ => rfl)).trans
        (ResumeKillStep.tables rfl rfl)
  | exits =>
    simp only [Engine.completeSyscall, Rseq.guardTransition, out] at completed
    repeat' (first | contradiction | split at completed)
    cases completed; exact .refl _ _

end ProvableZdr.Gate.Proof.KfSigkill
