import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillStep
import ProvableZdr.Gate.Proof.Sub.KfSigkill.GateDrain
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigReady

/-! # Delivery is a `KillKeep` step (`deliver_killKeep`)

`Engine.deliverSignals P s c es intr growths` for any task `c`, seen from a child `t`.

* `c ≠ t`: with every task its group's leader (`Procs.TaskLeaders`), `c`'s dequeues and the
  staged exit of `c`'s group touch neither `t`'s task nor `t`'s group (`RowKept`).
* `c = t`: under `Files.DeliveryReady` (default or ignored dispositions) each pass of the scan
  removes one entry. A marked `t` keeps its SIGKILL until the scan takes it, since SIGKILL is never
  blocked (`KillUnblocked`) and keeps its default action (`KillDefault`); taking it, or any fatal
  default signal, stages the group exit, which gives `t` exit work. A scan that ends without a
  fatal signal keeps every group exit.

The rseq refresh on the return to user mode is a `SetterFrame`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Extra.ChildTrack

/-! ## Hypotheses and small tools -/

/-- Task `t` is absent or exiting. -/
def KillExiting (k : KernelData) (t : Tid) : Prop :=
  ∀ task, k.task? t = some task → task.exitWork ≠ none

/-- `t`'s task does not block SIGKILL (main proof: `held.1.masks.1 t`). -/
def KillUnblocked (k : KernelData) (t : Tid) : Prop :=
  ∀ task, k.task? t = some task → Signal.member task.blockedSignals Signal.SIGKILL = false

/-- SIGKILL keeps its default disposition in `t`'s group. -/
def KillDefault (k : KernelData) (t : Tid) : Prop :=
  ∀ p, k.process? t.toProcessId = some p → (p.action Signal.SIGKILL).handler = Signal.SIG_DFL

theorem Marked.of_exiting {k : KernelData} {t : Tid} (h : KillExiting k t) : Marked k t :=
  fun task found live => absurd live (h task found)

theorem KillKeep.of_exiting {k u : KernelData} {t : Tid} (h : KillExiting u t) : KillKeep k u t :=
  ⟨fun _ => Marked.of_exiting h, fun _ _ => Marked.of_exiting h⟩

theorem toProcessId_ne {c t : Tid} (ne : c ≠ t) : c.toProcessId ≠ t.toProcessId := by
  intro eq
  apply ne
  cases c
  cases t
  simp only [Tid.toProcessId, ProcessId.mk.injEq] at eq
  rw [eq]

theorem task?_modifyProcess'' (k : KernelData) (pid : ProcessId) (f : Process → Process) (q : Tid) :
    (k.modifyProcess pid f).task? q = k.task? q := rfl

/-- `t`'s task and the process record of its leader id are unchanged. -/
structure RowKept (k u : KernelData) (t : Tid) : Prop where
  task : u.task? t = k.task? t
  group : u.process? t.toProcessId = k.process? t.toProcessId

theorem RowKept.refl (k : KernelData) (t : Tid) : RowKept k k t := ⟨rfl, rfl⟩

theorem RowKept.trans {k m u : KernelData} {t : Tid} (a : RowKept k m t) (b : RowKept m u t) :
    RowKept k u t := ⟨b.task.trans a.task, b.group.trans a.group⟩

theorem KillKeep.of_row {k u : KernelData} {t : Tid} (leaders : Procs.TaskLeaders k)
    (row : RowKept k u t) : KillKeep k u t where
  marked old task found live := by
    rw [row.task] at found
    obtain ⟨w, p, at_, i, mem, kill⟩ := old task found live
    refine ⟨w, p, ?_, i, mem, kill⟩
    rw [leaders t task found] at at_ ⊢
    rw [row.group]
    exact at_
  commit none_ some_ := by
    unfold groupExitOf at none_ some_
    rw [row.group, none_] at some_
    cases some_

theorem row_modifyTask {k : KernelData} {c t : Tid} (ne : c ≠ t) (f : Task → Task) :
    RowKept k (k.modifyTask c f) t :=
  ⟨by rw [task?_modifyTask, if_neg ne], rfl⟩

theorem row_setTask {k : KernelData} {c t : Tid} (ne : c ≠ t) (x : Task) :
    RowKept k (k.setTask c x) t :=
  ⟨by rw [task?_setTask, if_neg ne], rfl⟩

theorem row_modifyProcess {k : KernelData} {pid : ProcessId} {t : Tid} (ne : pid ≠ t.toProcessId)
    (f : Process → Process) : RowKept k (k.modifyProcess pid f) t :=
  ⟨rfl, by rw [SigStep.process?_modifyProcess', if_neg ne]⟩

/-! ## Dequeue -/

theorem dequeue_row {k : KernelData} {c t : Tid} {task : Task} (ne : c ≠ t)
    (apart : task.process ≠ t.toProcessId) (info : Signal.Info) :
    RowKept k (dequeueSignal k c task info) t := by
  unfold dequeueSignal
  dsimp only
  split
  · exact (row_setTask ne _).trans (row_modifyTask ne _)
  · exact (row_modifyProcess apart _).trans (row_modifyTask ne _)

/-- The dequeued task keeps its group, phase and mask. -/
theorem dequeue_task {k : KernelData} {t : Tid} {task : Task} (found : k.task? t = some task)
    (info : Signal.Info) :
    ∃ t', (dequeueSignal k t task info).task? t = some t' ∧ t'.process = task.process ∧
      t'.phase = task.phase ∧ t'.blockedSignals = task.blockedSignals := by
  unfold dequeueSignal
  dsimp only
  split
  · rw [task?_modifyTask, if_pos rfl, task?_setTask, if_pos rfl, Option.map_some]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · rw [task?_modifyTask, if_pos rfl, task?_modifyProcess'', found, Option.map_some]
    exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- A dequeue keeps every group's dispositions and committed exit. -/
theorem dequeue_groups {k : KernelData} {t : Tid} {task : Task} (info : Signal.Info) (pid : ProcessId) :
    ((dequeueSignal k t task info).process? pid).map (fun p => (p.signalActions, p.groupExit)) =
      (k.process? pid).map (fun p => (p.signalActions, p.groupExit)) := by
  unfold dequeueSignal
  dsimp only
  split
  · rfl
  · show ((k.modifyProcess task.process _).process? pid).map _ = _
    rw [SigStep.process?_modifyProcess']
    split
    · rename_i same
      subst same
      cases k.process? task.process <;> rfl
    · rfl

theorem dequeue_groupExit {k : KernelData} {t : Tid} {task : Task} (info : Signal.Info) (q : Tid) :
    groupExitOf (dequeueSignal k t task info) q = groupExitOf k q := by
  have same := dequeue_groups (k := k) (t := t) (task := task) info q.toProcessId
  unfold groupExitOf
  cases hu : (dequeueSignal k t task info).process? q.toProcessId <;>
    cases hk : k.process? q.toProcessId <;> simp_all

theorem dequeue_default {k : KernelData} {t : Tid} {task : Task} (info : Signal.Info)
    (dfl : KillDefault k t) : KillDefault (dequeueSignal k t task info) t := by
  intro p hit
  have same := dequeue_groups (k := k) (t := t) (task := task) info t.toProcessId
  rw [hit] at same
  cases hk : k.process? t.toProcessId with
  | none => simp [hk] at same
  | some p0 =>
    rw [hk] at same
    have acts : p.signalActions = p0.signalActions := by
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at same
      exact same.1
    simpa only [Process.action, acts] using dfl p0 hk

/-- An unblocked SIGKILL entry in a queue makes the recomputed wake flag true. -/
theorem wake_of_kill {x : Task} {xs : List Signal.Info} {i : Signal.Info} (mem : i ∈ xs)
    (kill : i.number = Signal.SIGKILL) (unb : Signal.member x.blockedSignals Signal.SIGKILL = false) :
    (!(x.unblockedSignals xs).isEmpty) = true := by
  have hit : i ∈ x.unblockedSignals xs := by
    unfold Task.unblockedSignals
    exact List.mem_filter.mpr ⟨mem, by rw [kill, unb]; rfl⟩
  cases h : x.unblockedSignals xs with
  | nil => rw [h] at hit; cases hit
  | cons _ _ => rfl

/-- A dequeue of an entry other than SIGKILL keeps a marked task marked. -/
theorem dequeue_marked {k : KernelData} {t : Tid} {task : Task} {info : Signal.Info}
    (found : k.task? t = some task) (unb : Signal.member task.blockedSignals Signal.SIGKILL = false)
    (other : info.number ≠ Signal.SIGKILL) (m : Marked k t) : Marked (dequeueSignal k t task info) t := by
  intro t' at' live
  unfold dequeueSignal at at' ⊢
  dsimp only at at' ⊢
  split at at'
  · rw [task?_modifyTask, if_pos rfl, task?_setTask, if_pos rfl] at at'
    cases at'
    obtain ⟨_, p, at_, i, mem, kill⟩ := m task found live
    refine ⟨?_, p, ?_, i, mem, kill⟩
    · have shared : (k.setTask t {task with pendingSignals := task.pendingSignals.erase info}).sharedPending
          {task with pendingSignals := task.pendingSignals.erase info} = p.sharedPending := by
        unfold KernelData.sharedPending
        show ((k.process? task.process).map _).getD [] = _
        rw [at_]
        rfl
      simp only [shared]
      exact wake_of_kill mem kill unb
    · rw [if_pos (by assumption)]
      exact at_
  · rw [task?_modifyTask, if_pos rfl, task?_modifyProcess'', found] at at'
    cases at'
    obtain ⟨_, p, at_, i, mem, kill⟩ := m task found live
    have ne : i ≠ info := fun eq => other (eq ▸ kill)
    have mem' : i ∈ p.sharedPending.erase info := (List.mem_erase_of_ne ne).mpr mem
    have group : (k.modifyProcess task.process fun p => {p with sharedPending := p.sharedPending.erase info}).process?
        task.process = some {p with sharedPending := p.sharedPending.erase info} := by
      rw [SigStep.process?_modifyProcess', if_pos rfl, at_]
      rfl
    refine ⟨?_, {p with sharedPending := p.sharedPending.erase info}, ?_, i, mem', kill⟩
    · have shared : (k.modifyProcess task.process fun p => {p with sharedPending := p.sharedPending.erase info}).sharedPending
          task = p.sharedPending.erase info := by
        unfold KernelData.sharedPending
        rw [group]
        rfl
      simp only [shared]
      exact wake_of_kill mem' kill unb
    · rw [if_neg (by assumption)]
      exact group

/-! ## Staged group exit of a lone task -/

theorem lone_retarget {k : KernelData} {c : Tid} {task : Task}
    (members : k.threadsInOrder task.process = [(c, task)]) (mask : BitVec 64) :
    k.retargetSignals c task mask = k :=
  (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.retargetSignals_lone)
    (k := k) (task := task) (t := c) (member := task) members mask

theorem begin_row {k : KernelData} {c t : Tid} {task : Task} (ne : c ≠ t) (apart : task.process ≠ t.toProcessId)
    (members : k.threadsInOrder task.process = [(c, task)]) (status : ExitStatus) (pf : Bool) :
    RowKept k (Exit.beginThread k c task status pf) t := by
  unfold Exit.beginThread
  simp only [Id.run, lone_retarget members]
  repeat' split
  all_goals first
    | exact .refl _ _
    | exact row_modifyTask ne _
    | exact (row_modifyTask ne _).trans (row_modifyProcess apart _)

theorem exiting_of_tasks {k : KernelData} {c : Tid} {task : Task} (found : k.task? c = some task)
    (f : Task → Task) (work : (f task).exitWork ≠ none) (u : KernelData)
    (tasks : u.tasks = (k.modifyTask c f).tasks) : KillExiting u c := by
  intro t' at'
  have hit : (k.modifyTask c f).task? c = some t' := by
    simpa only [KernelData.task?, tasks] using at'
  rw [task?_modifyTask, if_pos rfl, found, Option.map_some, Option.some.injEq] at hit
  subst hit
  exact work

theorem begin_exiting {k : KernelData} {c : Tid} {task : Task} (found : k.task? c = some task)
    (members : k.threadsInOrder task.process = [(c, task)]) (status : ExitStatus) (pf : Bool) :
    KillExiting (Exit.beginThread k c task status pf) c := by
  unfold Exit.beginThread
  simp only [Id.run, lone_retarget members]
  repeat' split
  · rename_i some_
    intro t' at' none_
    have hit : k.task? c = some t' := at'
    rw [found] at hit
    cases hit
    rw [none_] at some_
    cases some_
  all_goals exact exiting_of_tasks found _ (by simp [Rseq.clear, Task.exitWork]) _ rfl

theorem KillExiting.current {x : KernelData} {c : Tid} (v : Option Tid) (h : KillExiting x c) :
    KillExiting {x with current := v} c := h

theorem RowKept.current {k x : KernelData} {t : Tid} (v : Option Tid) (h : RowKept k x t) :
    RowKept k {x with current := v} t := ⟨h.task, h.group⟩

theorem staged_exiting {k : KernelData} {c : Tid} {task : Task} (leaders : Procs.TaskLeaders k)
    (found : k.task? c = some task) (proc : Process) (status : ExitStatus) :
    KillExiting (startGroupExitMembers k task.process proc status (k.threadsInOrder task.process)) c := by
  have members := Procs.ExitGroupCall.members leaders found
  rw [members]
  unfold startGroupExitMembers
  simp only [List.foldl_cons, List.foldl_nil]
  apply KillExiting.current
  apply begin_exiting
  · exact found
  · exact members

theorem staged_row {k : KernelData} {c t : Tid} {task : Task} (leaders : Procs.TaskLeaders k)
    (found : k.task? c = some task) (ne : c ≠ t) (apart : task.process ≠ t.toProcessId)
    (proc : Process) (status : ExitStatus) :
    RowKept k (startGroupExitMembers k task.process proc status (k.threadsInOrder task.process)) t := by
  have members := Procs.ExitGroupCall.members leaders found
  rw [members]
  unfold startGroupExitMembers
  simp only [List.foldl_cons, List.foldl_nil]
  apply RowKept.current
  refine RowKept.trans ?_ (begin_row ne apart ?_ _ _)
  · exact ⟨rfl, by rw [SigStep.process?_modifyProcess', if_neg apart]; rfl⟩
  · exact members

/-! ## The finishing step -/

/-- The finishing step clears only the wake flag of the delivered task. -/
theorem zero_rows {s u : KernelState} {c : Tid} {events after interrupted growths}
    (step : Engine.deliverSignalsUpTo P 0 s c events interrupted growths = .next u after) :
    (∀ t, c ≠ t → RowKept s.external u.external t) ∧ groupExitOf u.external c = groupExitOf s.external c ∧
      ∀ t', u.external.task? c = some t' → ∃ t0, s.external.task? c = some t0 ∧ t'.exitWork = t0.exitWork := by
  let cleared := s.external.modifyTask c fun t => {t with sharedSignalWake := false}
  let next := if (s.external.task? c).any (·.sharedSignalWake) then cleared else s.external
  have ext : u.external = next := by
    change (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := next} events interrupted = .next u after at step
    cases interrupted with
    | none => cases step; rfl
    | some pair => obtain ⟨number, code⟩ := pair; cases step; rfl
  rw [ext]
  dsimp only [next]
  split
  · refine ⟨fun t ne => row_modifyTask ne _, rfl, fun t' at' => ?_⟩
    rw [task?_modifyTask, if_pos rfl] at at'
    obtain ⟨t0, was, rfl⟩ := Option.map_eq_some_iff.mp at'
    exact ⟨t0, was, rfl⟩
  · exact ⟨fun t _ => .refl _ _, rfl, fun t' at' => ⟨t', at', rfl⟩⟩

/-! ## Delivery of another task -/

theorem scan_other (fuel : Nat) {s u : KernelState} {c t : Tid} {es out intr growths}
    (ready : Files.DeliveryReady s.external) (leaders : Procs.TaskLeaders s.external) (ne : c ≠ t)
    (ran : Engine.deliverSignalsUpTo P fuel s c es intr growths = .next u out) :
    RowKept s.external u.external t := by
  induction fuel generalizing s with
  | zero => exact (zero_rows ran).1 t ne
  | succ fuel ih =>
    cases found : s.external.task? c with
    | none =>
      have same : Engine.deliverSignalsUpTo P (fuel+1) s c es intr growths =
          Engine.deliverSignalsUpTo P 0 s c es intr growths := by
        simp [Engine.deliverSignalsUpTo, found]
      rw [same] at ran
      exact (zero_rows ran).1 t ne
    | some task =>
    have apart : task.process ≠ t.toProcessId := by
      rw [leaders c task found]
      exact toProcessId_ne ne
    cases chosen : task.nextSignal? <|> task.nextSignal? (s.external.sharedForDelivery task) with
    | none => rw [delivery_no_candidate found chosen] at ran; exact (zero_rows ran).1 t ne
    | some info =>
    cases group : s.external.process? task.process with
    | none => simp [Engine.deliverSignalsUpTo, found, chosen, group] at ran
    | some proc =>
    let mid : KernelState := {s with external := dequeueSignal s.external c task info}
    have deq : RowKept s.external mid.external t := dequeue_row ne apart info
    have readyMid : Files.DeliveryReady mid.external :=
      (Files.dequeue_signal_frame (info := info) ready found).2
    have leadersMid : Procs.TaskLeaders mid.external := (ReturnFrame.dequeue found info).leaders leaders
    cases ignored : (proc.action info.number).ignores info.number with
    | true =>
      rw [(delivery_ignored_branch found group chosen ignored fuel es intr growths).1] at ran
      exact deq.trans (ih readyMid leadersMid ran)
    | false =>
      have defaulted : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases ready.actions _ _ group info.number with d | ig
        · exact d
        · simp [Signal.Action.ignores, ig] at ignored
      rw [delivery_default_branch found group chosen ignored defaulted fuel es intr growths] at ran
      by_cases dropped : (mid.external.unkillable task.process && !Signal.unblockable info.number) = true
      · rw [if_pos dropped] at ran
        exact deq.trans (ih readyMid leadersMid ran)
      · rw [if_neg dropped] at ran
        cases action : Signal.defaultAction info.number with
        | ignore | stop => rw [action] at ran; cases ran
        | terminate core =>
          rw [action] at ran
          obtain ⟨t', p, ht, hp, ident, _, _, _⟩ := dequeue_queue_origin found group info
          by_cases init : task.process = .namespaceInit
          · rw [init] at ran
            exact ((privconst% ProvableZdr.Gate.Proof.Files.CreateRun ProvableZdr.Gate.Proof.Files.fatal_init)
              readyMid.root ran).elim
          obtain ⟨ue, _⟩ := child_fatal_ready (s := mid) readyMid init hp _ _ _ ran
          have staged := staged_row (k := mid.external) leadersMid ht ne (by rw [ident]; exact apart) p
            (.killed info.number core)
          rw [ident] at staged
          rw [ue]
          exact deq.trans staged

/-! ## Delivery of the child itself -/

/-- What the scan of `t` leaves: `t` absent or exiting, or every committed exit of `t`'s group
kept and a marked `t` still marked. -/
def OwnScan (k u : KernelData) (t : Tid) : Prop :=
  KillExiting u t ∨ (groupExitOf u t = groupExitOf k t ∧ (Marked k t → Marked u t))

theorem OwnScan.keep {k u : KernelData} {t : Tid} (h : OwnScan k u t) : KillKeep k u t := by
  rcases h with ex | ⟨g, m⟩
  · exact KillKeep.of_exiting ex
  · refine ⟨m, fun none_ some_ => ?_⟩
    rw [g, none_] at some_
    cases some_

theorem OwnScan.back {k m u : KernelData} {t : Tid} (g : groupExitOf m t = groupExitOf k t)
    (mk : Marked k t → Marked m t) (h : OwnScan m u t) : OwnScan k u t := by
  rcases h with ex | ⟨g', m'⟩
  · exact .inl ex
  · exact .inr ⟨g'.trans g, fun old => m' (mk old)⟩

/-- A marked live task has an unblocked SIGKILL among the entries delivery can take. -/
theorem marked_candidate {k : KernelData} {t : Tid} {task : Task} (found : k.task? t = some task)
    (live : task.exitWork = none) (m : Marked k t)
    (unb : Signal.member task.blockedSignals Signal.SIGKILL = false) :
    (∃ i, i ∈ task.unblockedSignals (k.sharedForDelivery task) ∧ i.number = Signal.SIGKILL) ∧
      0 < (k.sharedPending task).length := by
  obtain ⟨w, p, at_, i, mem, kill⟩ := m task found live
  have shared : k.sharedPending task = p.sharedPending := by
    unfold KernelData.sharedPending
    rw [at_]
    rfl
  refine ⟨⟨i, ?_, kill⟩, by rw [shared]; exact List.length_pos_of_mem mem⟩
  have pending : task.signalPending = true := by simp [Task.signalPending, w]
  unfold KernelData.sharedForDelivery
  rw [if_pos pending, shared]
  unfold Task.unblockedSignals
  exact List.mem_filter.mpr ⟨mem, by rw [kill, unb]; rfl⟩

/-- The finishing step from a source with no live marked `t`. -/
theorem zero_own {s u : KernelState} {t : Tid} {task : Task} (found : s.external.task? t = some task)
    (quiet : task.exitWork = none → Marked s.external t → False) {events after interrupted growths}
    (step : Engine.deliverSignalsUpTo P 0 s t events interrupted growths = .next u after) :
    OwnScan s.external u.external t := by
  obtain ⟨_, g, rows⟩ := zero_rows step
  refine .inr ⟨g, fun old t' at' live => ?_⟩
  obtain ⟨t0, was, work⟩ := rows t' at'
  rw [found] at was
  cases was
  exact (quiet (work ▸ live) old).elim

theorem scan_own (fuel : Nat) {s u : KernelState} {t : Tid} {task : Task} {es out intr growths}
    (ready : Files.DeliveryReady s.external) (leaders : Procs.TaskLeaders s.external)
    (unblocked : KillUnblocked s.external t) (dfl : KillDefault s.external t)
    (found : s.external.task? t = some task) (count : queued s.external task ≤ fuel)
    (ran : Engine.deliverSignalsUpTo P fuel s t es intr growths = .next u out) :
    OwnScan s.external u.external t := by
  induction fuel generalizing s task with
  | zero =>
    refine zero_own found (fun live m => ?_) ran
    have pos := (marked_candidate found live m (unblocked task found)).2
    unfold queued at count
    omega
  | succ fuel ih =>
    have unb := unblocked task found
    cases chosen : task.nextSignal? <|> task.nextSignal? (s.external.sharedForDelivery task) with
    | none =>
      rw [delivery_no_candidate found chosen] at ran
      refine zero_own found (fun live m => ?_) ran
      obtain ⟨⟨i, mem, _⟩, _⟩ := marked_candidate found live m unb
      have shared : task.nextSignal? (s.external.sharedForDelivery task) = none := by
        cases h : task.nextSignal? (s.external.sharedForDelivery task) with
        | none => rfl
        | some x =>
          rw [h] at chosen
          cases hp : task.nextSignal? with
          | none => rw [hp] at chosen; cases chosen
          | some y => rw [hp] at chosen; cases chosen
      rw [nextSignal_none shared] at mem
      cases mem
    | some info =>
    cases group : s.external.process? task.process with
    | none => simp [Engine.deliverSignalsUpTo, found, chosen, group] at ran
    | some proc =>
    have lead : task.process = t.toProcessId := leaders t task found
    have killDfl : (proc.action Signal.SIGKILL).handler = Signal.SIG_DFL := dfl proc (lead ▸ group)
    let mid : KernelState := {s with external := dequeueSignal s.external t task info}
    have readyMid : Files.DeliveryReady mid.external :=
      (Files.dequeue_signal_frame (info := info) ready found).2
    have leadersMid : Procs.TaskLeaders mid.external := (ReturnFrame.dequeue found info).leaders leaders
    obtain ⟨t', ht', proc', phase', blocked'⟩ := dequeue_task (k := s.external) found info
    obtain ⟨t'', ht'', _, _, _, _, _, fewer⟩ :=
      dequeue_queued (k := s.external) found (delivery_queue_origin s.external task chosen)
    have same : t'' = t' := Option.some.inj (ht''.symm.trans ht')
    subst same
    have unblockedMid : KillUnblocked mid.external t := by
      intro x hx
      change (dequeueSignal s.external t task info).task? t = some x at hx
      rw [ht'] at hx
      cases hx
      rw [blocked']
      exact unb
    have dflMid : KillDefault mid.external t := dequeue_default info dfl
    have gMid : groupExitOf mid.external t = groupExitOf s.external t := dequeue_groupExit info t
    have countMid : queued mid.external t'' ≤ fuel := by
      have : queued (Files.dequeueSignal s.external t task info) t'' + 1 ≤ queued s.external task := fewer
      change queued (Files.dequeueSignal s.external t task info) t'' ≤ fuel
      omega
    have retry (other : info.number ≠ Signal.SIGKILL)
        (run : Engine.deliverSignalsUpTo P fuel mid t es intr growths = .next u out) :
        OwnScan s.external u.external t :=
      OwnScan.back gMid (dequeue_marked found unb other)
        (ih readyMid leadersMid unblockedMid dflMid ht' countMid run)
    cases ignored : (proc.action info.number).ignores info.number with
    | true =>
      rw [(delivery_ignored_branch found group chosen ignored fuel es intr growths).1] at ran
      refine retry (fun kill => ?_) ran
      rw [kill, Signal.Action.ignores, killDfl] at ignored
      revert ignored
      decide
    | false =>
      have defaulted : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases ready.actions _ _ group info.number with d | ig
        · exact d
        · simp [Signal.Action.ignores, ig] at ignored
      rw [delivery_default_branch found group chosen ignored defaulted fuel es intr growths] at ran
      by_cases dropped : (mid.external.unkillable task.process && !Signal.unblockable info.number) = true
      · rw [if_pos dropped] at ran
        refine retry (fun kill => ?_) ran
        rw [kill] at dropped
        revert dropped
        simp [Signal.unblockable]
      · rw [if_neg dropped] at ran
        cases action : Signal.defaultAction info.number with
        | ignore | stop => rw [action] at ran; cases ran
        | terminate core =>
          rw [action] at ran
          obtain ⟨_, p, _, hp, _, _, _, _⟩ := dequeue_queue_origin found group info
          by_cases init : task.process = .namespaceInit
          · rw [init] at ran
            exact ((privconst% ProvableZdr.Gate.Proof.Files.CreateRun ProvableZdr.Gate.Proof.Files.fatal_init)
              readyMid.root ran).elim
          obtain ⟨ue, _⟩ := child_fatal_ready (s := mid) readyMid init hp _ _ _ ran
          have staged := staged_exiting (k := mid.external) leadersMid ht' p (.killed info.number core)
          rw [proc'] at staged
          rw [ue]
          exact .inl staged

/-! ## The three forms -/

/-- `deliverSignalsUpTo` with fuel for every queued entry of the delivered task. -/
theorem deliverUpTo_killKeep (fuel : Nat) {s u : KernelState} {c t : Tid} {es out intr growths}
    (ready : Files.DeliveryReady s.external) (leaders : Procs.TaskLeaders s.external)
    (unblocked : KillUnblocked s.external t) (dfl : KillDefault s.external t)
    (count : ∀ task, s.external.task? c = some task → queued s.external task ≤ fuel)
    (ran : Engine.deliverSignalsUpTo P fuel s c es intr growths = .next u out) :
    KillKeep s.external u.external t := by
  by_cases same : c = t
  · subst same
    cases found : s.external.task? c with
    | some task => exact (scan_own fuel ready leaders unblocked dfl found (count task found) ran).keep
    | none =>
      have zero : Engine.deliverSignalsUpTo P 0 s c es intr growths = .next u out := by
        cases fuel with
        | zero => exact ran
        | succ fuel =>
          have eq : Engine.deliverSignalsUpTo P (fuel+1) s c es intr growths =
              Engine.deliverSignalsUpTo P 0 s c es intr growths := by
            simp [Engine.deliverSignalsUpTo, found]
          rw [← eq]
          exact ran
      refine KillKeep.of_exiting fun t' at' => ?_
      obtain ⟨t0, was, _⟩ := (zero_rows zero).2.2 t' at'
      rw [found] at was
      cases was
  · exact KillKeep.of_row leaders (scan_other fuel ready leaders same ran)

/-- The rseq refresh on the return to user mode keeps every signal view. -/
theorem onUserReturn_setter {result : Step.Result} {u : KernelState} {tid : Tid} {es}
    (done : Rseq.onUserReturn tid result = .next u es) :
    ∃ mid, result = .next mid es ∧ SetterFrame mid.external u.external := by
  cases result <;> try contradiction
  rename_i mid events
  simp only [Rseq.onUserReturn] at done
  cases ref : Rseq.refreshIfNotified mid.external tid with
  | error stop => rw [ref] at done; cases stop <;> contradiction
  | ok k =>
    rw [ref] at done
    cases done
    refine ⟨mid, rfl, ?_⟩
    unfold Rseq.refreshIfNotified at ref
    split at ref
    · have view (q) := rseq_refresh_view (q := q) ref
      have distinct : tid ≠ (⟨tid.val+1⟩ : Tid) := by
        intro eq
        have bad := congrArg Tid.val eq
        change tid.val = tid.val+1 at bad
        omega
      have procs : k.processes = mid.external.processes :=
        congrArg Prod.fst (rseq_refresh_other distinct ref).1
      refine ⟨fun q => ?_, fun q => by simp only [KernelData.process?, procs]⟩
      simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map Prod.snd) (view q)
    · cases ref
      exact .refl _

/-- `deliverSignals` of any task `c`, seen from the child `t`. -/
theorem deliver_killKeep {s u : KernelState} {c t : Tid} {es out intr growths}
    (ready : Files.DeliveryReady s.external) (leaders : Procs.TaskLeaders s.external)
    (unblocked : KillUnblocked s.external t) (dfl : KillDefault s.external t)
    (ran : Engine.deliverSignals P s c es intr growths = .next u out) :
    KillKeep s.external u.external t := by
  unfold Engine.deliverSignals at ran
  obtain ⟨mid, scan, ret⟩ := onUserReturn_setter ran
  refine KillKeep.trans ?_ (KillKeep.of_setter ret)
  split at scan
  · rename_i task found
    split at scan
    · exact deliverUpTo_killKeep _ ready leaders unblocked dfl
        (fun x hit => by rw [found] at hit; cases hit; exact Nat.le_refl _) scan
    · rw [KernelFrame.finish_external scan]; exact .refl _ _
  · rw [KernelFrame.finish_external scan]; exact .refl _ _

end ProvableZdr.Gate.Proof.KfSigkill
