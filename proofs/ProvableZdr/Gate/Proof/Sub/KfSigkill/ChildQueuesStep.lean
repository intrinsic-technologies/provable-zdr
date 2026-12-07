import ProvableZdr.Gate.Proof.Sub.KfSigkill.ExitRanged
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildOutside
import ProvableZdr.Gate.Proof.Machine.Extra.JointFacts

/-! # A pre-exec child's signal queues across one edge (`childQueues_step`)

`Extra.ChildQueues s`: every entry of the private queue of a task other than PID 1 that is neither the
engine nor exiting, and of its group's shared queue, is `Signal.Info.unqueued Signal.SIGKILL`
(a copy of `Extra.ChildQueues`, `Machine/Extra/JointFacts.lean`, with the
`t.exitWork = none` premise; it feeds setresuid's queued-signal check).

The step:
* a task in scope at the end was in scope at the source (`Sub.SealSite.ChildGate.outsideKept`: an
  exiting or exec'd child stays so), or is the task a fork adds (empty queues in a new group);
* `QStep owner`: the queue part of the strengthened `SigCore` (an entry is old, the unqueued SIGKILL,
  or a signal other than SIGKILL on the owner), with the owner's own queue kept while the owner is a
  pre-exec child (`OwnerKeeps`);
* `QueueSub`: queues only shrink (delivery, completion, a staged group exit, a setter frame).

The decision split: run, schedule and the environment decisions are `QueueSub` edges; a reply is a
handler step, then completion (`QueueSub`); a resume is `ResumeQueues`. The per-handler facts are
the premises `HandlerQueues`, `ForkQueues` and `ResumeQueues`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM

namespace ChildQueues

theorem phase_of_exitWork {t : Task} {w : Task.ExitWork} (h : t.exitWork = some w) :
    t.phase = .exiting w := by
  unfold Task.exitWork at h
  split at h <;> simp_all

/-! ## Queues that only shrink -/

/-- Every queue entry after the update was in the same queue before; every surviving task keeps
its mask and no task is added. -/
structure QueueSub (k u : KernelData) : Prop where
  pending : ∀ q t, u.task? q = some t → ∀ i ∈ t.pendingSignals,
    ∃ old, k.task? q = some old ∧ i ∈ old.pendingSignals
  shared : ∀ pid p, u.process? pid = some p → ∀ i ∈ p.sharedPending,
    ∃ old, k.process? pid = some old ∧ i ∈ old.sharedPending
  mask : ∀ q t old, u.task? q = some t → k.task? q = some old → t.blockedSignals = old.blockedSignals
  back : ∀ q, (u.task? q).isSome → (k.task? q).isSome

namespace QueueSub

theorem refl (k : KernelData) : QueueSub k k :=
  ⟨fun _ t found _ m => ⟨t, found, m⟩, fun _ p found _ m => ⟨p, found, m⟩,
    fun _ t old found was => by rw [found] at was; cases was; rfl, fun _ h => h⟩

theorem trans {a b c : KernelData} (ab : QueueSub a b) (bc : QueueSub b c) : QueueSub a c := by
  refine ⟨fun q t found i m => ?_, fun pid p found i m => ?_, fun q t old found was => ?_,
    fun q h => ab.back q (bc.back q h)⟩
  · obtain ⟨o, fo, mo⟩ := bc.pending q t found i m
    exact ab.pending q o fo i mo
  · obtain ⟨o, fo, mo⟩ := bc.shared pid p found i m
    exact ab.shared pid o fo i mo
  · obtain ⟨mid, fm⟩ := Option.isSome_iff_exists.mp (bc.back q (by simp [found]))
    exact (bc.mask q t mid found fm).trans (ab.mask q mid old fm was)

theorem of_tables {k u : KernelData} (tasks : u.task? = k.task?) (procs : u.process? = k.process?) :
    QueueSub k u :=
  ⟨fun q t found _ m => ⟨t, (congrFun tasks q).symm.trans found, m⟩,
    fun pid p found _ m => ⟨p, (congrFun procs pid).symm.trans found, m⟩,
    fun q t old found was => by
      rw [congrFun tasks q, was] at found; cases found; rfl,
    fun q h => by rwa [congrFun tasks q] at h⟩

theorem of_eqs {k u : KernelData} (tasks : u.tasks = k.tasks) (procs : u.processes = k.processes) :
    QueueSub k u :=
  of_tables (funext fun q => by simp only [KernelData.task?, tasks])
    (funext fun pid => by simp only [KernelData.process?, procs])

theorem of_setter {k u : KernelData} (fr : SetterFrame k u) : QueueSub k u := by
  refine ⟨fun q t found i m => ?_, fun pid p found i m => ?_, fun q t old found was => ?_, fun q h => ?_⟩
  · obtain ⟨old, was, _, _, pend, _, _⟩ := SigStep.view_back fr found
    exact ⟨old, was, pend ▸ m⟩
  · obtain ⟨old, was, sh, _, _⟩ := fr.retained found
    exact ⟨old, was, sh ▸ m⟩
  · obtain ⟨o, wo, _, _, _, _, msk⟩ := SigStep.view_back fr found
    rw [was] at wo; cases wo; exact msk
  · have same := congrArg Option.isSome (fr.tasks q)
    simp only [Option.isSome_map] at same
    rw [← same]; exact h

/-- A task update that keeps or shrinks the private queue and keeps the mask. -/
theorem modifyTask (k : KernelData) (q : Tid) (f : Task → Task)
    (pend : ∀ t, ∀ i ∈ (f t).pendingSignals, i ∈ t.pendingSignals)
    (mask : ∀ t, (f t).blockedSignals = t.blockedSignals := by intro; rfl) :
    QueueSub k (k.modifyTask q f) := by
  refine ⟨fun x t found i m => ?_, fun pid p found _ m => ⟨p, found, m⟩, fun x t old found was => ?_,
    fun x h => ?_⟩
  · rw [task?_modifyTask] at found
    split at found
    · rename_i same
      subst same
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
      exact ⟨old, was, pend old i m⟩
    · exact ⟨t, found, m⟩
  · rw [task?_modifyTask] at found
    split at found
    · rename_i same
      subst same
      obtain ⟨o, wo, rfl⟩ := Option.map_eq_some_iff.mp found
      rw [wo] at was; cases was; exact mask _
    · rw [found] at was; cases was; rfl
  · rw [task?_modifyTask] at h
    split at h
    · rename_i same
      subst same
      simpa using h
    · exact h

theorem setTask {k : KernelData} {q : Tid} {t : Task} (hit : k.task? q = some t) (next : Task)
    (pend : ∀ i ∈ next.pendingSignals, i ∈ t.pendingSignals)
    (mask : next.blockedSignals = t.blockedSignals := by rfl) : QueueSub k (k.setTask q next) := by
  refine ⟨fun x t' found i m => ?_, fun pid p found _ m => ⟨p, found, m⟩, fun x t' old found was => ?_,
    fun x h => ?_⟩
  · rw [LinuxUserProofs.task?_setTask] at found
    split at found
    · rename_i same
      subst same
      cases found
      exact ⟨t, hit, pend i m⟩
    · exact ⟨t', found, m⟩
  · rw [LinuxUserProofs.task?_setTask] at found
    split at found
    · rename_i same
      subst same
      cases found
      rw [hit] at was; cases was; exact mask
    · rw [found] at was; cases was; rfl
  · rw [LinuxUserProofs.task?_setTask] at h
    split at h
    · rename_i same
      subst same
      simp [hit]
    · exact h

/-- A group update that keeps or shrinks the shared queue. -/
theorem modifyProcess (k : KernelData) (pid : ProcessId) (g : Process → Process)
    (shared : ∀ p, ∀ i ∈ (g p).sharedPending, i ∈ p.sharedPending) :
    QueueSub k (k.modifyProcess pid g) := by
  refine ⟨fun x t found _ m => ⟨t, found, m⟩, fun x p found i m => ?_, fun x t old found was => ?_,
    fun x h => h⟩
  · rw [SigStep.process?_modifyProcess'] at found
    split at found
    · rename_i same
      subst same
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
      exact ⟨old, was, shared old i m⟩
    · exact ⟨p, found, m⟩
  · have found' : k.task? x = some t := found
    rw [found'] at was; cases was; rfl

/-- Every private queue, every mask and every group kept. -/
theorem of_rows {k u : KernelData} (procs : u.processes = k.processes)
    (rows : ∀ x, (u.task? x).map (fun t => (t.pendingSignals, t.blockedSignals)) =
      (k.task? x).map (fun t => (t.pendingSignals, t.blockedSignals))) :
    QueueSub k u := by
  refine ⟨fun x t found i m => ?_, fun pid p found i m => ⟨p, ?_, m⟩, fun x t old found was => ?_,
    fun x h => ?_⟩
  · have row := rows x
    rw [found] at row
    cases hk : k.task? x with
    | none => rw [hk] at row; cases row
    | some old =>
      rw [hk] at row
      have eq : t.pendingSignals = old.pendingSignals := congrArg Prod.fst (Option.some.inj row)
      exact ⟨old, rfl, eq ▸ m⟩
  · simpa only [KernelData.process?, procs] using found
  · have row := rows x
    rw [found, was] at row
    exact congrArg Prod.snd (Option.some.inj row)
  · have row := congrArg Option.isSome (rows x)
    simp only [Option.isSome_map] at row
    rw [← row]; exact h

/-- Retargeting raises wake flags only: queues and groups stay. -/
theorem retarget (k : KernelData) (tid : Tid) (task : Task) (mask : BitVec 64) :
    QueueSub k (k.retargetSignals tid task mask) := by
  unfold KernelData.retargetSignals
  simp only [Id.run]
  split
  · exact refl _
  · let I := fun (b : BitVec 64 × KernelData) => b.2.processes = k.processes ∧
      ∀ x, (b.2.task? x).map (fun t => (t.pendingSignals, t.blockedSignals)) =
        (k.task? x).map (fun t => (t.pendingSignals, t.blockedSignals))
    have start (b : BitVec 64 × KernelData) (hb : b.2 = k) : I b := by
      subst hb
      exact ⟨rfl, fun _ => rfl⟩
    refine (fun (h : I _) => of_rows h.1 h.2) (forIn_inv I _ _ ?_ _ (start _ rfl))
    · intro a _ b hb
      obtain ⟨id, other⟩ := a
      obtain ⟨bits, kern⟩ := b
      obtain ⟨hp, hr⟩ := hb
      dsimp only at hp hr ⊢
      by_cases noBits : (bits == 0) = true
      · simp only [noBits, ↓reduceIte]; exact ⟨hp, hr⟩
      · simp only [noBits, Bool.false_eq_true, ↓reduceIte]
        by_cases cond : (other.exitWork.isNone && bits &&& ~~~other.blockedSignals != 0) = true
        · simp only [cond, ↓reduceIte]
          have goal : I (bits &&& other.blockedSignals,
              kern.modifyTask id fun t => {t with sharedSignalWake := true}) := by
            refine ⟨hp, fun x => ?_⟩
            rw [task?_modifyTask]
            split
            · subst x; rw [Option.map_map]; exact hr id
            · exact hr x
          exact goal
        · simp only [cond, Bool.false_eq_true, ↓reduceIte]; exact ⟨hp, hr⟩

/-- `Exit.beginThread` empties the member's private queue and queues nothing. -/
theorem beginThread (k : KernelData) (tid : Tid) (task : Task) (status : ExitStatus) (pf : Bool) :
    QueueSub k (Exit.beginThread k tid task status pf) := by
  unfold Exit.beginThread
  simp only [Id.run]
  split
  · exact refl _
  · split <;> split
    all_goals first
      | exact (retarget k tid task _).trans (modifyTask _ tid _ (fun t i m => by simp [Rseq.clear] at m))
      | exact ((retarget k tid task _).trans (modifyTask _ tid _ (fun t i m => by simp [Rseq.clear] at m))).trans
          (modifyProcess _ _ _ (fun _ _ m => m))

theorem fold_begin (status : ExitStatus) (f : KernelData → Tid × Task → KernelData)
    (hf : ∀ m id member, f m (id, member) = Exit.beginThread m id member status false)
    (members : List (Tid × Task)) : ∀ k : KernelData, QueueSub k (members.foldl f k) := by
  induction members with
  | nil => intro k; exact refl _
  | cons m rest ih =>
    intro k
    obtain ⟨id, member⟩ := m
    rw [List.foldl_cons, hf]
    exact (beginThread k id member status false).trans (ih _)

theorem startGroup_shape (k P : KernelData) (pid : ProcessId) (st : ExitStatus)
    (f : KernelData → Tid × Task → KernelData)
    (hf : ∀ m id member, f m (id, member) = Exit.beginThread m id member st false)
    (tasks : P.task? = k.task?) (procs : P.process? = k.process?) (members : List (Tid × Task)) :
    QueueSub k {members.foldl f (P.modifyProcess pid fun p => {p with groupExit := some st}) with current := none} := by
  have h := ((of_tables tasks procs).trans (modifyProcess P pid (fun p => {p with groupExit := some st})
    (fun _ _ m => m))).trans (fold_begin st f hf members _)
  exact ⟨h.pending, h.shared, h.mask, h.back⟩

/-- A staged group exit only drops queue entries. -/
theorem startGroup (k : KernelData) (pid : ProcessId) (proc : Process) (status : ExitStatus)
    (members : List (Tid × Task)) : QueueSub k (startGroupExitMembers k pid proc status members) := by
  unfold startGroupExitMembers
  refine startGroup_shape k _ pid (proc.groupExit.getD status) _ ?_ ?_ ?_ members
  · intro m id member; rfl
  · rfl
  · rfl

end QueueSub

/-! ## Delivery and completion only drop entries -/

theorem dequeue_sub {k : KernelData} {tid : Tid} {task : Task} (found : k.task? tid = some task)
    (info : Signal.Info) : QueueSub k (dequeueSignal k tid task info) := by
  unfold dequeueSignal
  refine QueueSub.trans ?_ (QueueSub.modifyTask _ tid _ (fun _ _ m => m))
  split
  · exact QueueSub.setTask found _ (fun _ m => List.mem_of_mem_erase m)
  · exact QueueSub.modifyProcess k task.process _ (fun _ _ m => List.mem_of_mem_erase m)

theorem deliverZero_sub {s u : KernelState} {tid : Tid} {events after interrupted growths}
    (step : Engine.deliverSignalsUpTo P 0 s tid events interrupted growths = .next u after) :
    QueueSub s.external u.external := by
  let cleared := s.external.modifyTask tid fun t => {t with sharedSignalWake := false}
  let next := if (s.external.task? tid).any (·.sharedSignalWake) then cleared else s.external
  have ext : u.external = next := by
    change (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := next} events interrupted = .next u after at step
    cases interrupted with
    | none => cases step; rfl
    | some pair => obtain ⟨number, code⟩ := pair; cases step; rfl
  rw [ext]; dsimp only [next]; split
  · exact QueueSub.modifyTask _ tid _ (fun _ _ m => m)
  · exact QueueSub.refl _

/-- The delivery loop of any task under `DeliveryReady` (the walk of `deliverUpTo_ready_sig`). -/
theorem deliverUpTo_ready_sub (fuel : Nat) {s u : KernelState} {tid : Tid}
    (ready : Files.DeliveryReady s.external) {events interrupted growths es}
    (edge : Engine.deliverSignalsUpTo P fuel s tid events interrupted growths = .next u es) :
    QueueSub s.external u.external := by
  induction fuel generalizing s with
  | zero => exact deliverZero_sub edge
  | succ fuel ih =>
    cases found : s.external.task? tid with
    | none =>
      have same : Engine.deliverSignalsUpTo P (fuel+1) s tid events interrupted growths =
          Engine.deliverSignalsUpTo P 0 s tid events interrupted growths := by
        simp [Engine.deliverSignalsUpTo, found]
      rw [same] at edge
      exact deliverZero_sub edge
    | some task =>
    cases chosen : task.nextSignal? <|> task.nextSignal? (s.external.sharedForDelivery task) with
    | none => rw [delivery_no_candidate found chosen] at edge; exact deliverZero_sub edge
    | some info =>
    cases group : s.external.process? task.process with
    | none => simp [Engine.deliverSignalsUpTo, found, chosen, group] at edge
    | some proc =>
    let mid : KernelState := {s with external := dequeueSignal s.external tid task info}
    have deq : QueueSub s.external mid.external := dequeue_sub found info
    have readyMid : Files.DeliveryReady mid.external := (Files.dequeue_signal_frame (info := info) ready found).2
    cases ignored : (proc.action info.number).ignores info.number with
    | true =>
      rw [(delivery_ignored_branch found group chosen ignored fuel events interrupted growths).1] at edge
      exact deq.trans (ih readyMid edge)
    | false =>
      have defaulted : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases ready.actions _ _ group info.number with d | ig
        · exact d
        · simp [Signal.Action.ignores, ig] at ignored
      rw [delivery_default_branch found group chosen ignored defaulted fuel events interrupted growths] at edge
      by_cases dropped : (mid.external.unkillable task.process && !Signal.unblockable info.number) = true
      · rw [if_pos dropped] at edge
        exact deq.trans (ih readyMid edge)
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
          exact deq.trans (QueueSub.startGroup _ _ _ _ _)

theorem refresh_sub {k u : KernelData} {tid : Tid} (refreshed : Rseq.refresh k tid = .ok u) :
    QueueSub k u := by
  have view (q) := rseq_refresh_view (q := q) refreshed
  have distinct : tid ≠ (⟨tid.val+1⟩ : Tid) := by
    intro eq
    have bad := congrArg Tid.val eq
    change tid.val = tid.val+1 at bad
    omega
  have procs : u.processes = k.processes := congrArg Prod.fst (rseq_refresh_other distinct refreshed).1
  refine QueueSub.of_setter ⟨fun q => ?_, fun q => by simp only [KernelData.process?, procs]⟩
  simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map Prod.snd) (view q)

theorem onUserReturn_sub {result : Step.Result} {u : KernelState} {tid : Tid} {es}
    (done : Rseq.onUserReturn tid result = .next u es) :
    ∃ mid, result = .next mid es ∧ QueueSub mid.external u.external := by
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
    · exact refresh_sub ref
    · cases ref; exact .refl _

/-- `deliverSignals` of any task under `DeliveryReady`. -/
theorem deliverSignals_ready_sub {s u : KernelState} {tid : Tid}
    (ready : Files.DeliveryReady s.external) {events interrupted growths es}
    (edge : Engine.deliverSignals P s tid events interrupted growths = .next u es) :
    QueueSub s.external u.external := by
  unfold Engine.deliverSignals at edge
  obtain ⟨mid, scan, ret⟩ := onUserReturn_sub edge
  refine QueueSub.trans ?_ ret
  split at scan
  · split at scan
    · exact deliverUpTo_ready_sub _ ready scan
    · have same : mid.external = s.external := KernelFrame.finish_external scan
      rw [same]; exact .refl _
  · have same : mid.external = s.external := KernelFrame.finish_external scan
    rw [same]; exact .refl _

/-- Completing a syscall under `DeliveryReady` at the handler's kernel. -/
theorem completeSyscall_ready_sub {s u : KernelState} {tid : Tid} {r : Result} {es}
    (ready : Files.DeliveryReady r.kernel)
    (noExec : ∀ e sp, r.outcome ≠ .executes e sp) (noRestore : ∀ c f, r.outcome ≠ .restores c f)
    (completed : Engine.completeSyscall P s tid r = .next u es) :
    QueueSub r.kernel u.external := by
  cases out : r.outcome with
  | returns v =>
    obtain ⟨call, _, resumed, exitNone, delivery⟩ := completeSyscall_return_delivery out completed
    have hit : r.kernel.task? tid = some call.task := Option.eq_some_of_isSome call.present
    refine (QueueSub.setTask hit {call.task with phase := .user} (fun _ m => m)).trans
      (deliverSignals_ready_sub ?_ delivery)
    refine ⟨ready.root, ?_, ready.actions⟩
    change ((r.kernel.setTask tid {call.task with phase := .user}).task? pid1).map _ = _
    rw [LinuxUserProofs.task?_setTask]
    split
    · rename_i eq
      subst eq
      have old := ready.init
      rw [hit] at old
      exact old
    · exact ready.init
  | executes e sp => exact absurd out (noExec e sp)
  | restores c f => exact absurd out (noRestore c f)
  | blocked =>
    simp only [Engine.completeSyscall, Rseq.guardTransition, out] at completed
    repeat' (first | contradiction | split at completed)
    all_goals cases completed
    · exact QueueSub.of_eqs rfl rfl
    · exact (QueueSub.modifyTask r.kernel tid Rseq.scheduleRefresh (fun _ _ m => m)).trans
        (QueueSub.of_eqs rfl rfl)
  | exits =>
    simp only [Engine.completeSyscall, Rseq.guardTransition, out] at completed
    repeat' (first | contradiction | split at completed)
    cases completed; exact .refl _

/-- A completed `execve` starts the new image and delivers to the current task. -/
theorem completeSyscall_exec_sub {s u : KernelState} {tid : Tid} {r : Result} {es e sp}
    (ready : Files.DeliveryReady r.kernel) (out : r.outcome = .executes e sp)
    (completed : Engine.completeSyscall P s tid r = .next u es) :
    QueueSub r.kernel u.external := by
  simp only [Engine.completeSyscall, Rseq.guardTransition, out] at completed
  repeat' (first | contradiction | split at completed)
  exact deliverSignals_ready_sub ready completed

/-- Completion, from the handler's kernel: queues only shrink, and the frame of some `SigCore`. -/
theorem completion_queues {s u : KernelState} {t : Tid} {r : Result} {es}
    (ready : Files.DeliveryReady r.kernel) (noRestore : ∀ c f, r.outcome ≠ .restores c f)
    (completed : Engine.completeSyscall P s t r = .next u es) :
    QueueSub r.kernel u.external ∧ ∃ owner, SigCore owner r.kernel u.external := by
  cases out : r.outcome with
  | executes e sp =>
    exact ⟨completeSyscall_exec_sub ready out completed,
      (completeSyscall_exec_sig ready out completed).imp fun _ c => c.core⟩
  | restores c f => exact absurd out (noRestore c f)
  | returns v =>
    have noExec : ∀ e sp, r.outcome ≠ .executes e sp := fun e sp h => by rw [out] at h; cases h
    exact ⟨completeSyscall_ready_sub ready noExec noRestore completed, t,
      (completeSyscall_ready_sig ready noExec noRestore completed).core⟩
  | blocked =>
    have noExec : ∀ e sp, r.outcome ≠ .executes e sp := fun e sp h => by rw [out] at h; cases h
    exact ⟨completeSyscall_ready_sub ready noExec noRestore completed, t,
      (completeSyscall_ready_sig ready noExec noRestore completed).core⟩
  | exits =>
    have noExec : ∀ e sp, r.outcome ≠ .executes e sp := fun e sp h => by rw [out] at h; cases h
    exact ⟨completeSyscall_ready_sub ready noExec noRestore completed, t,
      (completeSyscall_ready_sig ready noExec noRestore completed).core⟩

/-- A child start (`start_sig`'s walk): the TID store keeps the tables, the child enters user mode,
then delivery. -/
theorem start_sub {s u : KernelState} {t : Tid} {task : Task} {ctx address answers result es}
    (mi : MachineInv s) (_found : s.external.task? t = some task)
    (_phase : task.phase = .starting ctx address)
    (ran : Syscalls.run s.external answers (Syscalls.Clone.start address) (Engine.cpuInfo P) = .ok result)
    (done_ : Engine.deliverSignals P {ctx.installUser s with
      external := result.kernel.modifyTask t fun task => {task with phase := .user}} t
      result.events = .next u es) :
    QueueSub s.external u.external := by
  obtain ⟨tasks, groups⟩ := StartFields.tables ran
  have old := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have ready : Files.DeliveryReady result.kernel := (Walk.run_action (Walk.cloneStart address) ran).ready old
  have stored : QueueSub s.external result.kernel := QueueSub.of_eqs tasks groups
  have entered : QueueSub result.kernel (result.kernel.modifyTask t fun task => {task with phase := .user}) :=
    QueueSub.modifyTask _ t _ (fun _ _ m => m)
  exact stored.trans (entered.trans
    (deliverSignals_ready_sub (ready_modifyTask ready t (fun task => {task with phase := .user}) (fun _ => rfl))
      done_))

/-! ## The queue part of `SigCore` -/

/-- The queue part of the strengthened `SigCore`, with the task frame the scope step needs. -/
structure QStep (owner : Tid) (k u : KernelData) : Prop where
  pending : ∀ q t, q ≠ pid1 → u.task? q = some t → ∀ i ∈ t.pendingSignals,
    (∃ old, k.task? q = some old ∧ i ∈ old.pendingSignals) ∨
    i = Signal.Info.unqueued Signal.SIGKILL ∨ (q = owner ∧ i.number ≠ Signal.SIGKILL)
  shared : ∀ pid p, pid ≠ .namespaceInit → u.process? pid = some p → ∀ i ∈ p.sharedPending,
    (∃ old, k.process? pid = some old ∧ i ∈ old.sharedPending) ∨ i = Signal.Info.unqueued Signal.SIGKILL
  process : ∀ q t old, u.task? q = some t → k.task? q = some old → t.process = old.process
  mask : ∀ q t old, q ≠ owner → u.task? q = some t → k.task? q = some old →
    t.blockedSignals = old.blockedSignals
  back : ∀ q, (u.task? q).isSome → (k.task? q).isSome

namespace QStep

theorem ofCore {owner : Tid} {k u : KernelData} (c : SigCore owner k u) : QStep owner k u where
  pending q t ne found i mem := (c.pending q t ne found i mem).imp_right (Or.imp_left And.left)
  shared pid p ne found i mem := (c.shared pid p ne found i mem).imp_right And.left
  process := c.process
  mask := c.mask
  back := c.back

theorem ofSig {owner : Tid} {k u : KernelData} (c : SigStep owner k u) : QStep owner k u := ofCore c.core

/-- Queues that only shrink, with the task frame of any `SigCore`. -/
theorem of_sub {owner other : Tid} {k u : KernelData} (sub : QueueSub k u) (c : SigCore other k u) :
    QStep owner k u where
  pending q t _ found i mem := .inl (sub.pending q t found i mem)
  shared pid p _ found i mem := .inl (sub.shared pid p found i mem)
  process := c.process
  mask q t old _ found was := sub.mask q t old found was
  back := sub.back

theorem of_setter {owner : Tid} {k u : KernelData} (fr : SetterFrame k u) : QStep owner k u where
  pending q t _ found i mem := .inl ((QueueSub.of_setter fr).pending q t found i mem)
  shared pid p _ found i mem := .inl ((QueueSub.of_setter fr).shared pid p found i mem)
  process q t old found was := by
    obtain ⟨old', was', pr, _⟩ := SigStep.view_back fr found
    rw [was] at was'; cases was'; exact pr
  mask q t old _ found was := (QueueSub.of_setter fr).mask q t old found was
  back q h := by
    have same := congrArg Option.isSome (fr.tasks q)
    simp only [Option.isSome_map] at same
    rw [← same]; exact h

theorem of_eqs {owner : Tid} {k u : KernelData} (tasks : u.tasks = k.tasks) (procs : u.processes = k.processes) :
    QStep owner k u := ofSig (SigStep.of_tables tasks procs)

theorem trans {owner : Tid} {a b c : KernelData} (ab : QStep owner a b) (bc : QStep owner b c) :
    QStep owner a c where
  pending q t ne found i mem := by
    rcases bc.pending q t ne found i mem with ⟨mid, was, m⟩ | kill | own
    · exact ab.pending q mid ne was i m
    · exact .inr (.inl kill)
    · exact .inr (.inr own)
  shared pid p ne found i mem := by
    rcases bc.shared pid p ne found i mem with ⟨mid, was, m⟩ | kill
    · exact ab.shared pid mid ne was i m
    · exact .inr kill
  process q t old found was := by
    obtain ⟨m, mid⟩ := Option.isSome_iff_exists.mp (bc.back q (by simp [found]))
    exact (bc.process q t m found mid).trans (ab.process q m old mid was)
  mask q t old ne found was := by
    obtain ⟨m, mid⟩ := Option.isSome_iff_exists.mp (bc.back q (by simp [found]))
    exact (bc.mask q t m ne found mid).trans (ab.mask q m old ne mid was)
  back q h := ab.back q (bc.back q h)

end QStep

/-- While the owner has no exit work, its own private queue gains nothing but the unqueued
SIGKILL, and it keeps its mask. (A task with exit work is outside the scope of
`Extra.ChildQueues`.) -/
def OwnerKeeps (owner : Tid) (k u : KernelData) : Prop :=
  ∀ t, u.task? owner = some t → t.exitWork = none →
    (∀ i ∈ t.pendingSignals,
      (∃ old, k.task? owner = some old ∧ i ∈ old.pendingSignals) ∨ i = Signal.Info.unqueued Signal.SIGKILL) ∧
    ∀ old, k.task? owner = some old → t.blockedSignals = old.blockedSignals

theorem OwnerKeeps.of_sub {owner : Tid} {k u : KernelData} (sub : QueueSub k u) : OwnerKeeps owner k u :=
  fun t found _ => ⟨fun i mem => .inl (sub.pending owner t found i mem),
    fun old was => sub.mask owner t old found was⟩

/-- A tail that only drops entries and never drops exit work. -/
theorem OwnerKeeps.trans_sub {owner other : Tid} {k m u : KernelData} (o : OwnerKeeps owner k m)
    (sub : QueueSub m u) (core : SigCore other m u) : OwnerKeeps owner k u := by
  intro t found active
  obtain ⟨tm, fm⟩ := Option.isSome_iff_exists.mp (sub.back owner (by simp [found]))
  have activeM : tm.exitWork = none := by
    cases work : tm.exitWork with
    | none => rfl
    | some w =>
      have kept := core.exiting owner t tm found fm (by simp [work])
      simp [active] at kept
  obtain ⟨queue, masks⟩ := o tm fm activeM
  refine ⟨fun i mem => ?_, fun old was => (sub.mask owner t tm found fm).trans (masks old was)⟩
  obtain ⟨tm', fm', mm⟩ := sub.pending owner t found i mem
  rw [fm] at fm'; cases fm'
  exact queue i mm

/-- In scope at the source: a task other than PID 1, not the engine, not exiting. -/
def PreExec (s : KernelState) (q : Tid) : Prop :=
  q ≠ pid1 ∧ childExecutable s q ≠ some 4 ∧ ∃ t, s.external.task? q = some t ∧ t.exitWork = none

/-! ## The scope step -/

/-- A task in scope at the end of an edge, present at the source, was in scope there. -/
theorem scope_back {h s w d u es} {tid : Tid} {t t0 : Task} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s d = .next u es) (child : tid ≠ pid1)
    (gate : childExecutable u tid ≠ some 4) (found : u.external.task? tid = some t)
    (active : t.exitWork = none) (was : s.external.task? tid = some t0) :
    childExecutable s tid ≠ some 4 ∧ t0.exitWork = none := by
  have member : tid ∈ s.external.tasks :=
    Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some was)
  have outstanding : outstandingChild h = some tid :=
    ((inv.endpoint.refined.lifetime.domain.task tid member).resolve_left child).symm
  have inside : ¬ Extra.ChildTrack.Outside s tid := by
    intro out
    rcases Sub.SealSite.ChildGate.outsideKept inv src child outstanding step out t found with
      engine | ⟨work, phase⟩
    · exact gate engine
    · simp [Task.exitWork, phase] at active
  refine ⟨fun engine => inside (fun _ _ => .inl engine), ?_⟩
  cases work : t0.exitWork with
  | none => rfl
  | some w =>
    exfalso
    apply inside
    intro t' found'
    rw [was] at found'
    cases found'
    exact .inr ⟨w, phase_of_exitWork work⟩

/-- A task other than PID 1 is in a group outside namespace init. -/
theorem group_outside {s : KernelState} (mi : MachineInv s) {tid : Tid} {t : Task}
    (child : tid ≠ pid1) (found : s.external.task? tid = some t) : t.process ≠ .namespaceInit := by
  obtain ⟨_, facts⟩ := mi.procs
  rw [facts.leaders tid t found]
  exact fun eq => child (congrArg ProcessId.leaderTid eq)

/-- The step, given a `QStep` whose owner keeps its own queue while it is a pre-exec child. -/
theorem transfer {h s w d u es} {owner : Tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : Extra.ChildQueues s) (step : Engine.step P s d = .next u es)
    (q : QStep owner s.external u.external)
    (own : PreExec s owner → OwnerKeeps owner s.external u.external) : Extra.ChildQueues u := by
  intro tid t child gate found active
  obtain ⟨t0, was⟩ := Option.isSome_iff_exists.mp (q.back tid (by simp [found]))
  obtain ⟨gateS, activeS⟩ := scope_back inv src step child gate found active was
  have src0 := old tid t0 child gateS was activeS
  have proc := q.process tid t t0 found was
  refine ⟨fun i mem => ?_, fun p group i mem => ?_, ?_⟩
  · rcases q.pending tid t child found i mem with ⟨o, wo, m⟩ | kill | ⟨same, _⟩
    · rw [was] at wo; cases wo; exact src0.1 i m
    · exact kill
    · subst same
      rcases (own ⟨child, gateS, t0, was, activeS⟩ t found active).1 i mem with ⟨o, wo, m⟩ | kill
      · rw [was] at wo; cases wo; exact src0.1 i m
      · exact kill
  · have ne : t.process ≠ .namespaceInit := by
      rw [proc]; exact group_outside src.machine child was
    rcases q.shared t.process p ne group i mem with ⟨o, wo, m⟩ | kill
    · exact src0.2.1 o (by rw [← proc]; exact wo) i m
    · exact kill
  · by_cases same : tid = owner
    · subst same
      rw [(own ⟨child, gateS, t0, was, activeS⟩ t found active).2 t0 was]
      exact src0.2.2
    · rw [q.mask tid t t0 same found was]
      exact src0.2.2

/-- PID 1's fork: queues of kept tasks only shrink, kept tasks other than PID 1 keep their masks
and groups, and a task it adds has empty queues in a new group and does not block SIGPIPE (it
copies PID 1's mask, which is 0). -/
structure ForkSub (k u : KernelData) : Prop where
  pending : ∀ q t, u.task? q = some t → ∀ i ∈ t.pendingSignals,
    ∃ old, k.task? q = some old ∧ i ∈ old.pendingSignals
  shared : ∀ pid p, u.process? pid = some p → ∀ i ∈ p.sharedPending,
    ∃ old, k.process? pid = some old ∧ i ∈ old.sharedPending
  mask : ∀ q t old, q ≠ pid1 → u.task? q = some t → k.task? q = some old →
    t.blockedSignals = old.blockedSignals
  process : ∀ q t old, u.task? q = some t → k.task? q = some old → t.process = old.process
  fresh : ∀ q t, u.task? q = some t → k.task? q = none →
    t.pendingSignals = [] ∧ (∀ p, u.process? t.process = some p → p.sharedPending = []) ∧
    Signal.member t.blockedSignals Signal.SIGPIPE = false

/-- The step across an edge that may add a task (PID 1's fork): the handler only drops queue
entries of the tasks it keeps, and a task it adds has empty queues in a new group; completion only
drops entries. -/
theorem transfer_fork {h s w d u es} {owner : Tid} {k : KernelData} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (old : Extra.ChildQueues s) (step : Engine.step P s d = .next u es)
    (fork : ForkSub s.external k)
    (tail : QueueSub k u.external) (tailCore : SigCore owner k u.external) : Extra.ChildQueues u := by
  intro tid t child gate found active
  obtain ⟨tk, atK⟩ := Option.isSome_iff_exists.mp (tail.back tid (by simp [found]))
  have procU := tailCore.process tid t tk found atK
  have maskU := tail.mask tid t tk found atK
  cases was : s.external.task? tid with
  | none =>
    obtain ⟨empty, emptyGroup, unblocked⟩ := fork.fresh tid tk atK was
    refine ⟨fun i mem => ?_, fun p group i mem => ?_, by rw [maskU]; exact unblocked⟩
    · obtain ⟨o, fo, mo⟩ := tail.pending tid t found i mem
      rw [atK] at fo; cases fo
      rw [empty] at mo; cases mo
    · obtain ⟨o, fo, mo⟩ := tail.shared t.process p group i mem
      rw [procU] at fo
      rw [emptyGroup o fo] at mo; cases mo
  | some t0 =>
    obtain ⟨gateS, activeS⟩ := scope_back inv src step child gate found active was
    have src0 := old tid t0 child gateS was activeS
    have proc : t.process = t0.process := procU.trans (fork.process tid tk t0 atK was)
    refine ⟨fun i mem => ?_, fun p group i mem => ?_, ?_⟩
    · obtain ⟨o, fo, mo⟩ := tail.pending tid t found i mem
      obtain ⟨o', fo', mo'⟩ := fork.pending tid o fo i mo
      rw [was] at fo'; cases fo'
      exact src0.1 i mo'
    · obtain ⟨o, fo, mo⟩ := tail.shared t.process p group i mem
      obtain ⟨o', fo', mo'⟩ := fork.shared t.process o fo i mo
      exact src0.2.1 o' (by rw [← proc]; exact fo') i mo'
    · rw [maskU, fork.mask tid tk t0 child atK was]
      exact src0.2.2

/-! ## Decisions without a handler -/

/-- An instruction attempt: a completed instruction or a syscall entry keeps every signal view; an
accepted trap stages its group's exit (`ranged_run`'s split). -/
theorem run_q {s u : KernelState} {inputs es} (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) : QStep pid1 s.external u.external := by
  have platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  have attempted {a b : KernelState} {tid} (i : StepInputs) (t : KernelData.UserExecution a.external tid)
      (ran : Attempt.run P a t i = .completed b ∨ Attempt.run P a t i = .syscall b ∨
        ∃ fault, Attempt.run P a t i = .trap fault b) : SetterFrame a.external b.external := by
    have groups := (Files.attempt_processes platform i t ran).2.1
    exact ⟨fun q => (attempt_signalFrame platform.signalFrame q i t ran).symm,
      fun q => by simp only [KernelData.process?, groups]⟩
  have entered {k v : KernelData} {tid} (caller : KernelData.UserExecution v tid) (entry : SyscallEntry)
      (base : SetterFrame k v) : SetterFrame k (v.setTask tid {caller.task with phase := .syscall entry}) := by
    apply base.trans
    apply (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.set_task_from_source)
      (.refl v) (show v.task? tid = some caller.task from Option.get_mem caller.present)
    have ph : caller.task.phase = .user := Procs.user_of_isUser caller.user
    simp [taskSignalView, Task.exitWork, ph]
  rcases Files.run_relation_or_trapped SetterFrame attempted entered step with
    kept | ⟨tid, task, mid, trap, ref, _, _, ran, _, kept, edge⟩
  · exact .of_setter kept
  · obtain ⟨proc, signal, present, _, rfl⟩ := accepted_trap_range mi task ran ref edge
    exact (QStep.of_setter kept).trans (QStep.of_sub (QueueSub.startGroup _ _ _ _ _)
      (startGroup_sig (owner := pid1) mid.external ref.task.process proc (.killed signal true)
        (mid.external.threadsInOrder ref.task.process) present
        (fun m mem => (InitSame.threadsInOrder_mem mem).2)).1)

/-- A schedule keeps the signal views, stages a committed group exit, or delivers signals. -/
theorem schedule_q {s u : KernelState} {t es} (mi : MachineInv s)
    (step : Engine.step P s (.schedule t) = .next u es) : QStep pid1 s.external u.external := by
  cases schedule_step_end mi.pid1.pid1Process step with
  | switched frame => exact .of_setter frame
  | @killed mid next _ pid proc status _ frame parent found committed run tasks groups =>
    by_cases init : pid = .namespaceInit
    · subst init
      exact ((privconst% ProvableZdr.Gate.Proof.Files.CreateRun ProvableZdr.Gate.Proof.Files.fatal_init)
        parent.rootNamespace run).elim
    obtain ⟨staged, _⟩ := child_fatal_step parent init found status [] false run
    have core := (startGroup_sig (owner := pid1) mid.external pid proc status
      (mid.external.threadsInOrder pid) found (fun m mem => (InitSame.threadsInOrder_mem mem).2)).1
    have sub := QueueSub.startGroup mid.external pid proc status (mid.external.threadsInOrder pid)
    rw [← staged] at core sub
    exact (QStep.of_setter frame).trans ((QStep.of_sub sub core).trans (QStep.of_eqs tasks groups))
  | delivered frame parent groups found _ _ run =>
    have ready : Files.DeliveryReady _ := Files.DeliveryReady.of_process parent
      (fun pid p hit => mi.defaultActions pid p (by simpa only [KernelData.process?, groups] using hit))
    exact (QStep.of_setter frame).trans
      (QStep.of_sub (deliverSignals_ready_sub ready run) (deliverSignals_ready_sig ready run).core)

/-- Network events, timer expiry and external reaping keep every task's queues and only remove
groups. -/
theorem environment_q {s u : KernelState} {d es} (step : Engine.step P s d = .next u es)
    (env : (∃ id ev, d = .network id ev) ∨ (∃ file a, d = .trigger file a) ∨ (∃ pid, d = .reapExternal pid)) :
    QStep pid1 s.external u.external := by
  have back {q t} (found : u.external.task? q = some t) :
      ∃ old, s.external.task? q = some old ∧ t.process = old.process ∧
        t.pendingSignals = old.pendingSignals ∧ t.blockedSignals = old.blockedSignals := by
    have v := environment_task_signalView step env q
    rw [found] at v
    cases was : s.external.task? q with
    | none => rw [was] at v; cases v
    | some old =>
      rw [was] at v
      have eq : taskSignalView t = taskSignalView old := Option.some.inj v
      simp only [taskSignalView, Prod.mk.injEq] at eq
      exact ⟨old, rfl, eq.1, eq.2.2.1, eq.2.2.2.2⟩
  refine ⟨fun q t _ found i mem => ?_, fun pid p _ found i mem => ?_, fun q t old found was => ?_,
    fun q t old _ found was => ?_, fun q h => ?_⟩
  · obtain ⟨old, was, _, pend, _⟩ := back found
    exact .inl ⟨old, was, pend ▸ mem⟩
  · exact .inl ⟨p, environment_process_retained step env found, mem⟩
  · obtain ⟨old', was', pr, _⟩ := back found
    rw [was] at was'; cases was'; exact pr
  · obtain ⟨old', was', _, _, msk⟩ := back found
    rw [was] at was'; cases was'; exact msk
  · obtain ⟨t, found⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨old, was, _⟩ := back found
    simp [was]

/-! ## Reply -/

/-- `exit_stage_ranged`'s premises, for `exiting_edge_sig`. -/
theorem exit_stage_sig {s u : KernelState} {answers es} (mi : MachineInv s) {t task work r}
    (current : s.external.current = some t) (found : s.external.task? t = some task)
    (phase : task.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s t r = .next u es) : SigStep t s.external u.external := by
  obtain ⟨_, facts⟩ := mi.procs
  have child : t ≠ pid1 := by
    rintro rfl
    obtain ⟨t0, init, _, alive, _⟩ := mi.pid1.pid1Process.task
    cases Option.some.inj (init.symm.trans found)
    simp [Task.exitWork, phase] at alive
  have lead : task.process = t.toProcessId := facts.leaders t task found
  have outside : t.toProcessId ≠ .namespaceInit := fun eq => child (congrArg ProcessId.leaderTid eq)
  refine exiting_edge_sig mi.sockets current found phase (lead ▸ outside) (fun pid g got same => ?_) ran done_
  by_cases init : pid = .namespaceInit
  · subst init
    rw [facts.initParent g got] at same
    cases same
  · rw [facts.parents pid g got init] at same
    exact child (Option.some.inj same).symm

/-- OPEN (per handler): a permitted handler other than PID 1's fork has a `QStep` on behalf of its
caller, and a pre-exec caller's own queue gains nothing but SIGKILL. -/
def HandlerQueues : Prop :=
  ∀ {h s w answers t r} (_ : Invariant installed h s w) (_ : SourceFacts h s) (_ : Extra.ChildQueues s),
    s.external.current = some t → ∀ (call : KernelData.PendingSyscall s.external t),
    s.external.pendingSyscall? t = some call →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    (Engine.syscallNumber call.entry.context).toNat ≠ 57 →
    QStep t s.external r.kernel ∧ (PreExec s t → OwnerKeeps t s.external r.kernel)

/-- OPEN (PID 1's fork): the handler only drops queue entries of the tasks it keeps, keeps their
groups, and a task it adds has empty queues in a new group. -/
def ForkQueues : Prop :=
  ∀ {h s w answers t r} (_ : Invariant installed h s w) (_ : SourceFacts h s),
    s.external.current = some t → ∀ (call : KernelData.PendingSyscall s.external t),
    s.external.pendingSyscall? t = some call →
    (Engine.syscallNumber call.entry.context).toNat = 57 →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    ForkSub s.external r.kernel

/-- OPEN (resume): a resumed task's retry has a `QStep` on its behalf, and a pre-exec task's own
queue gains nothing but SIGKILL. -/
def ResumeQueues : Prop :=
  ∀ {h s w u es tid answers} (_ : Invariant installed h s w) (_ : SourceFacts h s) (_ : Extra.ChildQueues s),
    Engine.step P s (.resume tid answers) = .next u es →
    QStep tid s.external u.external ∧ (PreExec s tid → OwnerKeeps tid s.external u.external)

theorem reply_queues (handlers : HandlerQueues) (forks : ForkQueues) {h s w u es answers}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (old : Extra.ChildQueues s)
    (step : Engine.step P s (.reply answers) = .next u es) : Extra.ChildQueues u := by
  have mi := src.machine
  rcases reply_cases mi.seccomp step with ⟨_, _, notify, _⟩ | ⟨t, current, cases⟩
  · obtain ⟨_, facts⟩ := mi.procs
    simp [KernelData.notifyParent, facts.noNotification] at notify
  · rcases cases with ⟨call, r, pending, ran, done_⟩ | ⟨task, work, r, found, phase, ran, done_⟩ |
      ⟨task, _, found, phase, _, _⟩ | ⟨task, ctx, addr, r, found, phase, ran, done_⟩
    · obtain ⟨⟨_, ready, noRestore⟩, _⟩ := ChildCases.handlerKept inv mi pending ran
      obtain ⟨tailSub, owner', tailCore⟩ := completion_queues ready noRestore done_
      by_cases fork : (Engine.syscallNumber call.entry.context).toNat = 57
      · exact transfer_fork inv src old step (forks inv src current call pending fork ran) tailSub tailCore
      · obtain ⟨q, own⟩ := handlers inv src old current call pending ran fork
        exact transfer inv src old step (q.trans (QStep.of_sub tailSub tailCore))
          (fun pre => (own pre).trans_sub tailSub tailCore)
    · exact transfer inv src old step (QStep.ofSig (exit_stage_sig mi current found phase ran done_))
        (fun ⟨_, _, t0, f0, a0⟩ => by
          rw [found] at f0; cases f0; simp [Task.exitWork, phase] at a0)
    · exact (ChildCases.noExecPhase mi found phase).elim
    · exact transfer inv src old step (QStep.ofSig (start_sig mi found phase ran done_))
        (fun _ => OwnerKeeps.of_sub (start_sub mi found phase ran done_))

/-- The step from the three open per-handler families. -/
theorem childQueues_step_of (handlers : HandlerQueues) (forks : ForkQueues) (resumes : ResumeQueues)
    {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s) (old : Extra.ChildQueues s)
    (_target : MachineInv u) (accepted : Engine.step P s d = .next u es) : Extra.ChildQueues u := by
  have mi := src.machine
  have init (pre : PreExec s pid1) : False := pre.1 rfl
  cases d with
  | run i => exact transfer inv src old accepted (run_q mi accepted) (fun pre => (init pre).elim)
  | schedule t => exact transfer inv src old accepted (schedule_q mi accepted) (fun pre => (init pre).elim)
  | reply answers => exact reply_queues handlers forks inv src old accepted
  | resume tid answers =>
    obtain ⟨q, own⟩ := resumes inv src old accepted
    exact transfer inv src old accepted q own
  | trigger id answers =>
    exact transfer inv src old accepted (environment_q accepted (.inr (.inl ⟨_, _, rfl⟩)))
      (fun pre => (init pre).elim)
  | network id ev =>
    exact transfer inv src old accepted (environment_q accepted (.inl ⟨_, _, rfl⟩))
      (fun pre => (init pre).elim)
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    exact transfer inv src old accepted (environment_q accepted (.inr (.inr ⟨_, rfl⟩)))
      (fun pre => (init pre).elim)

end ChildQueues

end ProvableZdr.Gate.Proof.KfSigkill
