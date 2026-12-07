import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
import ProvableZdr.Gate.Proof.Files.ResumeSource
import ProvableZdr.Gate.Proof.Files.OpenExecution
import ProvableZdr.Gate.Proof.Files.SocketClose
import ProvableZdr.Gate.Proof.Files.FatalStep
import ProvableZdr.Gate.Proof.Files.MetadataRelease
import ProvableZdr.Gate.LinuxLemmas.Futex
import ProvableZdr.Gate.LinuxLemmas.UserMemory

/-! # Core preservation relation for PID 1's visible context across child kernel steps

Public framework for proving `Receive.Pid1VisibleKept` (and reusable by `Pid1Phase.reply` /
`Pid1Phase.resume`). Tracks `Pid1Keep`: PID 1's `.user`/`.parked` phase, process, and `exitWork`,
together with `hostFacts`, `Files.defaultActions`, `current ≠ some pid1`, and the non-init
process invariant on every non-PID-1 task. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof

/-- Visible-context preservation across a child's `.reply` or `.resume` (from the
`Pid1Phase.reply` / `Pid1Phase.resume` handler walks): when PID 1 has a visible user
context (`Control.scrubContext s = some ctx`), a child's `.reply` or `.resume` keeps PID 1 at
that visible context. -/
def Pid1VisibleKept : Prop :=
  ∀ {h s w d u es ctx}, Invariant installed h s w → MachineInv s →
    ((∃ answers, d = .reply answers) ∨ (∃ tid answers, d = .resume tid answers)) →
    Engine.step P s d = .next u es →
    Control.scrubContext s = some ctx → Control.scrubContext u = some ctx

/-! ## Core state invariant and transition relation -/

structure ChildCtx (k : KernelData) : Prop where
  root : k.hostFacts.nestedPidNamespace = .known false
  init : ∃ t, k.task? pid1 = some t ∧ t.process = .namespaceInit
  actions : Files.defaultActions k
  notCur : k.current ≠ some pid1
  nonInit : ∀ tid task, k.task? tid = some task → tid ≠ pid1 → task.process ≠ .namespaceInit

/-- The saved entry and iterator of a vsock send, if the task is waiting on one. -/
def sendWait? : Task.Phase → Option (SyscallEntry × SocketTransfer)
  | .blocked e (.socket (.vsock (.send it))) => some (e, it)
  | _ => none

structure Pid1Keep (k u : KernelData) : Prop where
  row : ∀ t, k.task? pid1 = some t → ∃ t', u.task? pid1 = some t' ∧
    t'.process = t.process ∧ sendWait? t'.phase = sendWait? t.phase ∧
    ((t.phase = .user ∨ ∃ ctx, t.phase = .parked ctx) → t'.phase = t.phase)
  host : u.hostFacts = k.hostFacts
  actions : Files.defaultActions k → Files.defaultActions u
  notCurrent : k.current ≠ some pid1 → u.current ≠ some pid1
  nonInit : (∀ tid task, k.task? tid = some task → tid ≠ pid1 → task.process ≠ .namespaceInit) →
    (∀ tid task, u.task? tid = some task → tid ≠ pid1 → task.process ≠ .namespaceInit)

namespace Pid1Keep

theorem refl (k : KernelData) : Pid1Keep k k :=
  ⟨fun t found => ⟨t, found, rfl, rfl, fun _ => rfl⟩, rfl, id, id, id⟩

theorem initTask {k u : KernelData} (keep : Pid1Keep k u) (t : Task) (found : k.task? pid1 = some t)
    (vis : t.phase = .user ∨ ∃ ctx, t.phase = .parked ctx) :
    ∃ t', u.task? pid1 = some t' ∧ t'.phase = t.phase ∧ t'.process = t.process ∧
      t'.exitWork = t.exitWork := by
  obtain ⟨t', hit, pr, _, kept⟩ := keep.row t found
  exact ⟨t', hit, kept vis, pr, by simp only [Task.exitWork, kept vis]⟩

theorem trans {a b c : KernelData} (ab : Pid1Keep a b) (bc : Pid1Keep b c) : Pid1Keep a c := by
  refine ⟨?_, bc.host.trans ab.host, fun h => bc.actions (ab.actions h),
    fun h => bc.notCurrent (ab.notCurrent h), fun h => bc.nonInit (ab.nonInit h)⟩
  intro t found
  obtain ⟨t1, f1, pr1, send1, vis1⟩ := ab.row t found
  obtain ⟨t2, f2, pr2, send2, vis2⟩ := bc.row t1 f1
  refine ⟨t2, f2, pr2.trans pr1, send2.trans send1, fun vis => ?_⟩
  exact (vis2 (vis1 vis ▸ vis)).trans (vis1 vis)

theorem ctx {k u : KernelData} (keep : Pid1Keep k u) (hc : ChildCtx k) : ChildCtx u := by
  obtain ⟨t, found, pr⟩ := hc.init
  obtain ⟨t', f', pr', _, _⟩ := keep.row t found
  exact ⟨keep.host ▸ hc.root, ⟨t', f', pr'.trans pr⟩,
    keep.actions hc.actions, keep.notCurrent hc.notCur, keep.nonInit hc.nonInit⟩

theorem deliveryReady {k : KernelData} (hc : ChildCtx k) : Files.DeliveryReady k := by
  obtain ⟨t, found, pr⟩ := hc.init
  exact ⟨hc.root, by rw [found]; simp [pr], hc.actions⟩

theorem _root_.ProvableZdr.Gate.Proof.Receive.ChildCtx.current_nonInit {k : KernelData} (hc : ChildCtx k)
    {tid : Tid} {task : Task} (cur : k.current = some tid) (found : k.task? tid = some task) :
    tid ≠ pid1 ∧ task.process ≠ .namespaceInit := by
  have ne : tid ≠ pid1 := fun eq => hc.notCur (cur.trans (congrArg some eq))
  exact ⟨ne, hc.nonInit tid task found ne⟩

theorem same {k u : KernelData} (tasks : u.tasks = k.tasks := by rfl)
    (processes : u.processes = k.processes := by rfl)
    (host : u.hostFacts = k.hostFacts := by rfl)
    (current : u.current = k.current := by rfl) : Pid1Keep k u := by
  refine ⟨?_, host, ?_, fun h => current ▸ h, ?_⟩
  · intro t found
    exact ⟨t, by simpa only [KernelData.task?, tasks] using found, rfl, rfl, fun _ => rfl⟩
  · intro act pid p got sig
    exact act pid p (by simpa only [KernelData.process?, processes] using got) sig
  · intro ni tid tk got ne
    exact ni tid tk (by simpa only [KernelData.task?, tasks] using got) ne

theorem of_quiet {k u : KernelData} (q : Quiet k u) : Pid1Keep k u :=
  same q.tasks q.processes q.host q.current

theorem current_other (k : KernelData) (c : Option Tid) (ne : c ≠ some pid1) :
    Pid1Keep k { k with current := c } :=
  ⟨fun t found => ⟨t, found, rfl, rfl, fun _ => rfl⟩, rfl, id, fun _ => ne, id⟩

theorem modifyTask_same (k : KernelData) (tid : Tid) (f : Task → Task)
    (hph : ∀ t, (f t).phase = t.phase) (hpr : ∀ t, (f t).process = t.process)
    (_hex : ∀ t, (f t).exitWork = t.exitWork) : Pid1Keep k (k.modifyTask tid f) := by
  refine ⟨?_, rfl, id, id, ?_⟩
  · intro t found
    rw [task?_modifyTask]
    split
    · subst tid; rw [found]; exact ⟨f t, rfl, hpr t, congrArg sendWait? (hph t), fun _ => hph t⟩
    · exact ⟨t, found, rfl, rfl, fun _ => rfl⟩
  · intro ni id tk got ne
    rw [task?_modifyTask] at got
    split at got
    · subst id
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp got
      rw [hpr old]; exact ni tid old was ne
    · exact ni id tk got ne

theorem modifyTask_other (k : KernelData) (tid : Tid) (f : Task → Task) (ne : tid ≠ pid1)
    (hpr : ∀ t, (f t).process = t.process) : Pid1Keep k (k.modifyTask tid f) := by
  refine ⟨?_, rfl, id, id, ?_⟩
  · intro t found
    rw [task?_modifyTask]
    split
    · rename_i eq; exact (ne eq).elim
    · exact ⟨t, found, rfl, rfl, fun _ => rfl⟩
  · intro ni id tk got neId
    rw [task?_modifyTask] at got
    split at got
    · subst id
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp got
      rw [hpr old]; exact ni tid old was neId
    · exact ni id tk got neId

theorem setTask_other (k : KernelData) (tid : Tid) (new : Task) (ne : tid ≠ pid1)
    (pr : new.process ≠ .namespaceInit) : Pid1Keep k (k.setTask tid new) := by
  refine ⟨?_, rfl, id, id, ?_⟩
  · intro t found
    rw [task?_setTask]
    split
    · rename_i eq; exact (ne eq).elim
    · exact ⟨t, found, rfl, rfl, fun _ => rfl⟩
  · intro ni id tk got neId
    rw [task?_setTask] at got
    split at got
    · cases got; exact pr
    · exact ni id tk got neId

theorem eraseTask_other (k : KernelData) (tid : Tid) (ne : tid ≠ pid1) :
    Pid1Keep k { k with tasks := k.tasks.erase tid } := by
  refine ⟨?_, rfl, id, id, ?_⟩
  · intro t found
    refine ⟨t, ?_, rfl, rfl, fun _ => rfl⟩
    simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase]
    split
    · rename_i eq
      have hsame : tid = pid1 := by
        cases tid with
        | mk v =>
          have hv : v = ProcessId.namespaceInit.val := by
            by_cases h1 : v < ProcessId.namespaceInit.val <;>
              by_cases h2 : v = ProcessId.namespaceInit.val <;>
              (try exact h2) <;>
              simp [Ord.compare, instOrdTid.ord, compareOfLessAndEq, ProcessId.leaderTid,
                Ordering.then, h1, h2] at eq
          simp only [pid1, ProcessId.leaderTid, hv]
      exact (ne hsame).elim
    · exact found
  · intro ni id tk got neId
    simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at got
    split at got
    · cases got
    · exact ni id tk (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using got) neId

theorem modifyProcess (k : KernelData) (pid : ProcessId) (f : Process → Process)
    (hact : ∀ p, (f p).signalActions = p.signalActions) : Pid1Keep k (k.modifyProcess pid f) := by
  refine ⟨fun t found => ⟨t, found, rfl, rfl, fun _ => rfl⟩, rfl, ?_, id, id⟩
  intro act id p got sig
  simp only [KernelData.process?, KernelData.modifyProcess, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_modify] at got
  split at got
  · obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp got
    have prior := act pid old (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using was) sig
    simpa only [Process.action, hact old] using prior
  · exact act id p (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using got) sig

theorem eraseProcess (k : KernelData) (pid : ProcessId) :
    Pid1Keep k { k with processes := k.processes.erase pid } := by
  refine ⟨fun t found => ⟨t, found, rfl, rfl, fun _ => rfl⟩, rfl, ?_, id, id⟩
  intro act id p got sig
  simp only [KernelData.process?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at got
  split at got
  · cases got
  · exact act id p (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using got) sig

theorem mapTasks_same (k : KernelData) (f : Tid → Task → Task)
    (hph : ∀ id t, (t.phase = .user ∨ ∃ ctx, t.phase = .parked ctx) → (f id t).phase = t.phase)
    (hpr : ∀ id t, (f id t).process = t.process)
    (send : ∀ id t, sendWait? (f id t).phase = sendWait? t.phase) :
    Pid1Keep k { k with tasks := k.tasks.map f } := by
  refine ⟨?_, rfl, id, id, ?_⟩
  · intro t found
    refine ⟨f pid1 t, ?_, hpr pid1 t, send pid1 t, hph pid1 t⟩
    simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
    rw [show k.tasks[pid1]? = some t from found]; rfl
  · intro ni id tk got neId
    simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at got
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp got
    rw [hpr id old]
    exact ni id old (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using was) neId

theorem reapProcess (k : KernelData) (pid : ProcessId) : Pid1Keep k (k.reapProcess pid) := by
  unfold KernelData.reapProcess
  let kt := k.time
  let k1 : KernelData := {
    k with
    processes := k.processes.erase pid
    time := { kt with observations := k.time.observations.erase (.processCpu pid) }
  }
  have h1 : Pid1Keep k k1 := (eraseProcess k pid).trans (same rfl rfl rfl rfl)
  refine h1.trans (mapTasks_same k1 _ ?_ ?_ ?_)
  · intro _ t vis
    cases hp : t.phase with
    | user | parked _ => exact hp
    | _ => rcases vis with h | ⟨_, h⟩ <;> rw [hp] at h <;> cases h
  · intro _ t
    cases t.phase with
    | blocked entry wait =>
      cases wait with
      | child target addr usage =>
        cases target <;> first | rfl | (dsimp only; split <;> rfl)
      | _ => rfl
    | _ => rfl
  · intro _ t
    cases hp : t.phase with
    | blocked entry wait =>
      cases wait with
      | child target addr usage =>
        cases target with
        | pid wanted =>
          by_cases same : wanted = pid.leaderTid <;> simp [hp, same, sendWait?]
        | _ => simp [hp]
      | _ => simp [hp]
    | _ => simp [hp]

theorem wakeWaiter (k : KernelData) (tid : Tid) :
    Pid1Keep k ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k tid) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.wakeWaiter))))
  refine ⟨?_, rfl, id, id, ?_⟩
  · intro t found
    rw [task?_modifyTask]
    split
    · subst tid; rw [found]
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · cases hp : t.phase with
        | blocked e w => cases w <;> simp [hp]
        | _ => simp [hp]
      · cases hp : t.phase with
        | blocked e w => cases w <;> simp [hp, sendWait?]
        | _ => simp [hp, sendWait?]
      · rintro (hp | ⟨ctx, hp⟩) <;> simp [hp]
    · exact ⟨t, found, rfl, rfl, fun _ => rfl⟩
  · intro ni id tk got neId
    rw [task?_modifyTask] at got
    split at got
    · subst id
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp got
      have hpr : (match old.phase with
          | .blocked entry (.futex _) => { old with phase := .parked (entry.complete 0) }
          | _ => old).process = old.process := by
        cases old.phase with
        | blocked _ wait => cases wait <;> rfl
        | _ => rfl
      show (match old.phase with
          | .blocked entry (.futex _) => { old with phase := .parked (entry.complete 0) }
          | _ => old).process ≠ .namespaceInit
      rw [hpr]; exact ni tid old was neId
    · exact ni id tk got neId

theorem wakeForSignal (k : KernelData) (pid : ProcessId) (t : Tid) (sig : Nat) :
    Pid1Keep k (k.wakeForSignal pid t sig).1 := by
  unfold KernelData.wakeForSignal
  dsimp only [Id.run, pure, bind]
  split
  · split
    · exact Pid1Keep.modifyTask_same k t (fun task => { task with sharedSignalWake := true })
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    · split
      · dsimp only
        refine Pid1Keep.trans ?_ (Pid1Keep.modifyTask_same _ _ (fun task => { task with sharedSignalWake := true })
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
        exact Pid1Keep.modifyProcess k pid _ (fun _ => rfl)
      · exact Pid1Keep.refl _
  · exact Pid1Keep.refl _

theorem retargetSignals (k : KernelData) (tid : Tid) (t : Task) (mask : BitVec 64) :
    Pid1Keep k (k.retargetSignals tid t mask) := by
  have loop {α : Type} (xs : List α) (start : BitVec 64 × KernelData)
      (body : α → BitVec 64 × KernelData → Id (ForInStep (BitVec 64 × KernelData)))
      (init : Pid1Keep k start.2)
      (each : ∀ x p, Pid1Keep k p.2 →
        match body x p with | .done r | .yield r => Pid1Keep k r.2) :
      Pid1Keep k (forIn xs start body).2 := by
    induction xs generalizing start with
    | nil => exact init
    | cons x xs ih =>
      rw [List.forIn_cons]
      have next := each x start init
      cases tag : body x start with
      | done v => rw [tag] at next; exact next
      | yield v => rw [tag] at next; exact ih _ next
  unfold KernelData.retargetSignals
  dsimp only [Id.run, bind, pure]
  split
  · exact refl _
  · apply loop _ _ _ (refl _)
    rintro ⟨id, other⟩ ⟨bits, kernel⟩ kept
    dsimp only
    by_cases noBits : (bits == 0) = true <;>
      simp only [noBits, ite_true, ite_false, Bool.false_eq_true] <;>
      first | exact kept |
      (by_cases wakes : (other.exitWork.isNone && bits &&& ~~~other.blockedSignals != 0) = true <;>
        simp only [wakes, ite_true, ite_false, Bool.false_eq_true] <;>
        first | exact kept |
        exact kept.trans (modifyTask_same _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)))

theorem beginThread (k : KernelData) (tid : Tid) (t : Task) (status : ExitStatus) (pf : Bool)
    (ne : tid ≠ pid1) : Pid1Keep k (Exit.beginThread k tid t status pf) := by
  unfold Exit.beginThread
  dsimp only [Id.run, bind, pure]
  split
  · exact refl _
  · have first := retargetSignals k tid t (~~~t.blockedSignals)
    split <;> split
    · exact first.trans (modifyTask_other _ _ _ ne (fun _ => rfl))
    · refine (first.trans ?_).trans (modifyProcess _ _ _ (fun _ => rfl))
      exact modifyTask_other _ _ _ ne (fun _ => rfl)
    · exact first.trans (modifyTask_other _ _ _ ne (fun _ => rfl))
    · refine (first.trans ?_).trans (modifyProcess _ _ _ (fun _ => rfl))
      exact modifyTask_other _ _ _ ne (fun _ => rfl)

theorem clearUnkillable (k : KernelData) (pid : ProcessId) :
    Pid1Keep k (k.clearUnkillable pid) := by
  unfold KernelData.clearUnkillable
  repeat' first | exact refl _ | exact modifyProcess _ _ _ (fun _ => rfl) | split

theorem reparentChildren (k : KernelData) (children : List ProcessId)
    (parent : Option Tid) (ext : ExternalParent := .unknown) :
    Pid1Keep k (k.reparentChildren children parent ext) := by
  unfold KernelData.reparentChildren
  apply List.foldlRecOn (motive := Pid1Keep k) _ _ (refl k)
  intro u prev pid _
  exact prev.trans (modifyProcess _ _ _ (fun _ => rfl))

theorem retireSignalTarget (k : KernelData) (pid : ProcessId) (tid : Tid) :
    Pid1Keep k (k.retireSignalTarget pid tid) := by
  unfold KernelData.retireSignalTarget
  dsimp only [Id.run, pure, bind]
  repeat' first | exact refl _ | exact modifyProcess _ _ _ (fun _ => rfl) | split

theorem rememberLeader (k : KernelData) (pid : ProcessId) :
    Pid1Keep k (k.rememberLeader pid) := by
  unfold KernelData.rememberLeader
  dsimp only [Id.run, pure, bind]
  repeat' first | exact refl _ | exact modifyProcess _ _ _ (fun _ => rfl) | split

theorem prepareParentNotification {k u : KernelData} {pid : ProcessId} {q : Bool}
    (h : k.prepareParentNotification pid = .ok (u, q)) : Pid1Keep k u := by
  unfold KernelData.prepareParentNotification at h
  dsimp only [bind, Except.bind, pure, Except.pure] at h
  repeat' first
    | (cases h; exact refl _)
    | (cases h; exact eraseProcess _ _)
    | (cases h; split <;> first | exact reapProcess _ _ | exact refl _)
    | contradiction
    | split at h

theorem queueParentNotification {k next : KernelData} {pid allocated answers remaining}
    (queued : k.queueParentNotification pid allocated answers = some (next, remaining)) :
    Pid1Keep k next := by
  unfold KernelData.queueParentNotification at queued
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at queued
  obtain ⟨child, _, status, _, owner, _, task, _, parent, _, leader, _, packet⟩ := queued
  have done (info : Signal.Info) (dumped : Option Bool) (rest : List Answer) :
      let w := (k.wakeForSignal task.process owner Signal.SIGCHLD).1
      let p := w.modifyProcess task.process fun g => {g with sharedPending := g.sharedPending ++ [info]}
      let n := p.modifyProcess pid fun g => {g with coreDumped := dumped}
      (if (parent.action Signal.SIGCHLD).flags &&& Signal.SA_NOCLDWAIT != 0 then n.reapProcess pid else n, rest) =
        (next, remaining) → Pid1Keep k next := by
    dsimp only; intro eq
    have first := congrArg Prod.fst eq; dsimp only at first
    have base : Pid1Keep k (((k.wakeForSignal task.process owner Signal.SIGCHLD).1.modifyProcess
        task.process fun g => {g with sharedPending := g.sharedPending ++ [info]}).modifyProcess
        pid fun g => {g with coreDumped := dumped}) :=
      ((wakeForSignal k task.process owner Signal.SIGCHLD).trans
        (modifyProcess _ task.process (fun g => {g with sharedPending := g.sharedPending ++ [info]}) (fun _ => rfl))).trans
        (modifyProcess _ pid (fun g => {g with coreDumped := dumped}) (fun _ => rfl))
    split at first <;> rw [← first]
    · exact base.trans (reapProcess _ _)
    · exact base
  split at packet <;> try simp only [Option.bind_some, Option.some.injEq] at packet
  all_goals first | exact done _ _ _ packet | contradiction | skip
  obtain ⟨_, _, report⟩ := Option.bind_eq_some_iff.mp packet
  split at report <;> first | exact done _ _ _ (Option.some.inj report) | skip
  split at report <;> first | exact done _ _ _ (Option.some.inj report) | contradiction

theorem finishProcess {k u : KernelData} {pid : ProcessId} {st nst : ExitStatus} {es : List Event}
    (h : k.finishProcess pid st nst = .ok (u, es)) : Pid1Keep k u := by
  unfold KernelData.finishProcess at h
  dsimp only [bind, Except.bind, pure, Except.pure] at h
  have m : Pid1Keep k (k.modifyProcess pid fun p => { p with groupExit := some st, leaderExitStatus := some nst }) :=
    modifyProcess k pid _ (fun _ => rfl)
  cases prep : (k.modifyProcess pid fun p => { p with groupExit := some st, leaderExitStatus := some nst }).prepareParentNotification pid with
  | error e => rw [prep] at h; cases h
  | ok pair =>
    obtain ⟨s', q⟩ := pair
    rw [prep] at h
    have mp := m.trans (prepareParentNotification prep)
    dsimp only at h
    split at h
    · cases h; exact mp.trans (same rfl rfl rfl rfl)
    · cases h; exact mp

/-! ## Open-file and departed-resource releases (all preserve `Pid1Keep`) -/

theorem releaseOpenFile (k : KernelData) (file : OpenFileId) : Pid1Keep k (k.releaseOpenFile file) :=
  of_quiet (Quiet.releaseOpenFile_quiet k file)

theorem releaseOpenFilesChecked {k u : KernelData} {files : List OpenFileId} {es : List Event}
    (ok : k.releaseOpenFilesChecked files = .ok (u, es)) : Pid1Keep k u := by
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok ok
  exact KernelData.releaseFold_trans Pid1Keep (refl k)
    (fun g file r _ => r.trans (releaseOpenFile g file)) fold

theorem releaseDeparted {k u : KernelData} {departed : List Task}
    (ok : k.releaseDeparted departed = .ok u) : Pid1Keep k u :=
  KernelData.releaseDeparted_rec (Pid1Keep k) (refl k)
    (fun _ _ _ _ h _ _ _ => h.trans (same rfl rfl rfl rfl))
    (fun g file h => h.trans (releaseOpenFile g file))
    (fun _ _ h => h.trans (same rfl rfl rfl rfl))
    (fun _ _ h => h.trans (same rfl rfl rfl rfl)) ok

end Pid1Keep

/-! ## `Safe` / `SafeFrom` / `SafeOutcome` / `SafeEnds` combinators over `SysM` -/

def Safe {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx last : Context} {v : α}, ChildCtx ctx.kernel → op.run ctx = .ok (v, last) →
    Pid1Keep ctx.kernel last.kernel

def SafeFrom (origin : KernelData) {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx last : Context} {v : α}, ChildCtx origin → Pid1Keep origin ctx.kernel →
    op.run ctx = .ok (v, last) → Pid1Keep origin last.kernel

/-- A handler outcome that does not restore a signal frame (`execve` `.executes` is allowed). -/
abbrev NoSignalRestore (out : Outcome) : Prop := ∀ context fp, out ≠ .restores context fp

def SafeOutcome (op : SysM Outcome) : Prop :=
  ∀ {ctx last : Context} {out : Outcome}, ChildCtx ctx.kernel → op.run ctx = .ok (out, last) →
    Pid1Keep ctx.kernel last.kernel ∧ NoSignalRestore out

def SafeEnds (origin : KernelData) (op : SysM Outcome) : Prop :=
  ∀ {ctx last : Context} {out : Outcome}, ChildCtx origin → Pid1Keep origin ctx.kernel →
    op.run ctx = .ok (out, last) → Pid1Keep origin last.kernel ∧ NoSignalRestore out

namespace Safe

theorem of_reads {α : Type} {op : SysM α} (r : Walk.Reads op) : Safe op := by
  intro ctx last v _ ran
  rw [r ran]; exact .refl _

theorem getState : Safe (get : SysM Context) := by rintro _ _ _ _ ⟨⟩; exact .refl _
theorem answer : Safe readAnswer := by rintro ⟨_, ans, _, _, _⟩ _ _ _ ran; cases ans <;> cases ran; exact .refl _
theorem ret {α : Type} (x : α) : Safe (pure x : SysM α) := by rintro _ _ _ _ ⟨⟩; exact .refl _
theorem stop {α : Type} (err : Stop) : Safe (throw err : SysM α) := by rintro _ _ _ _ ⟨⟩

theorem bind {α β : Type} {a : SysM α} {f : α → SysM β} (ha : Safe a) (hf : ∀ x, Safe (f x)) :
    Safe (a >>= f) := by
  intro ctx last v hc ran
  obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
  have k1 := ha hc r1
  exact k1.trans (hf x (k1.ctx hc) r2)

theorem branch {α : Type} (c : Prop) [Decidable c] (yes no : SysM α)
    (l : Safe yes) (r : Safe no) : Safe (if c then yes else no) := by
  split <;> assumption

theorem update (f : KernelData → KernelData) (h : ∀ k, ChildCtx k → Pid1Keep k (f k)) :
    Safe (modifyKernel f) := by
  rintro ctx _ _ hc ⟨⟩; exact h ctx.kernel hc

theorem updateSame (f : KernelData → KernelData)
    (tasks : ∀ k, (f k).tasks = k.tasks := by intro _; rfl)
    (processes : ∀ k, (f k).processes = k.processes := by intro _; rfl)
    (host : ∀ k, (f k).hostFacts = k.hostFacts := by intro _; rfl)
    (current : ∀ k, (f k).current = k.current := by intro _; rfl) : Safe (modifyKernel f) :=
  update f (fun k _ => Pid1Keep.same (tasks k) (processes k) (host k) (current k))

/-- `liftM` of a released kernel (`setReleased (← liftM …)` in exit and exec). -/
theorem run_liftM_gap_ok {α : Type} {x : Except String α} {ctx last : Context} {v : α}
    (ran : (liftM (Except.mapError Stop.gap x) : SysM α).run ctx = .ok (v, last)) :
    x = .ok v ∧ last = ctx := by
  cases x with
  | error r => cases ran
  | ok a => cases ran; exact ⟨rfl, rfl⟩

private theorem reads_discard {α : Type} {op : SysM α} (h : Walk.Reads op) : Walk.Reads (discard op) := by
  intro ctx last v ran
  have mapped : ((fun _ => ()) <$> op).run ctx = .ok (v, last) := ran
  rw [StateT.run_map] at mapped
  cases inner : op.run ctx with
  | error _ => rw [inner] at mapped; cases mapped
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [inner] at mapped
    cases mapped
    exact h inner

theorem reads_readIfNext (a : Answer) : Walk.Reads (readIfNext a) := by
  unfold readIfNext peekAnswer?
  repeat' first | with_reducible exact reads_discard Walk.Reads.answer | reads_step

theorem loop {α β : Type} (items : List α) (init : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x b, Safe (f x b)) : Safe (forIn items init f) := by
  induction items generalizing init with
  | nil => exact ret init
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine bind (each x init) (fun step => ?_)
    cases step with
    | done b => exact ret b
    | yield b => exact ih b

theorem growing {α : Type} {body : SysM α} (keeps : Safe body) : Safe (growingStacks body) := by
  intro ctx next v hc ran
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran hc ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · refine Pid1Keep.trans ?_ (ih _ ?_ _ ran)
        · exact Pid1Keep.of_quiet (Quiet.grow ..)
        · exact (Pid1Keep.of_quiet (Quiet.grow ..)).ctx hc
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact keeps hc accepted
    · contradiction

theorem current : Safe getCurrent := of_reads Walk.Reads.current
theorem task : Safe getCurrentTask := of_reads Walk.Reads.task
theorem space : Safe getAddressSpace := of_reads Walk.Reads.space
theorem table : Safe getFileTable := of_reads Walk.Reads.table
theorem process : Safe getProcess := by unfold getProcess; intro ctx last v _ ran; simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran; split at ran <;> cases ran; exact .refl _
theorem fsContext : Safe getFsContext := by unfold getFsContext; intro ctx last v _ ran; simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran; split at ran <;> cases ran; exact .refl _
theorem succeeds (err : Errno) : Safe (readSucceedsOr err) := of_reads (Walk.Reads.succeeds err)
theorem errors (es : List Errno) : Safe (readErrorAnswer? es) := of_reads (Walk.Reads.errors es)
theorem required {α : Type} (r : Recorded α) (fact : MissingFact) : Safe (r.require fact) := by
  unfold Recorded.require liftRequire; intro ctx last v _ ran; split at ran <;> cases ran; exact .refl _
theorem requiredThat {α : Type} (r : Recorded α) (p : α → Bool) (fact : MissingFact) : Safe (r.requireThat p fact) := by
  unfold Recorded.requireThat liftRequire; intro ctx last v _ ran; split at ran <;> cases ran; exact .refl _
theorem requiredHolds (r : Recorded Bool) (fact : MissingFact) : Safe (r.requireHolds fact) := by
  unfold Recorded.requireHolds liftRequire; intro ctx last v _ ran; split at ran <;> cases ran; exact .refl _
theorem descriptor (k : KernelData) (t : FileTable) (n : Nat) : Safe (Files.descriptorContext? k t n) :=
  of_reads (Walk.Reads.descriptor k t n)
theorem access (a : AddressSpace.Access) (addr count : Nat) : Safe (checkUserAccess a addr count) :=
  of_reads (Walk.Reads.access a addr count)
theorem stackGrowthFor (t : Task) (a : AddressSpace.Access) (addr count : Nat) :
    Safe ((privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor) t a addr count) := by
  intro ctx last v hc ran
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  intro ran
  obtain ⟨c0, c1, r0, ran⟩ := run_bind_ok ran; cases r0
  dsimp only at ran
  split at ran
  · split at ran
    · cases ran; exact .refl _
    · split at ran
      · split at ran
        · split at ran
          · cases ran; exact .refl _
          · obtain ⟨ok, c2, r2, ran⟩ := run_bind_ok ran
            have eq2 := Walk.Reads.succeeds Errno.EFAULT r2
            split at ran
            · obtain ⟨_, c3, r3, ran⟩ := run_bind_ok ran; cases r3; cases ran
            · cases ran; rw [← eq2]; exact .refl _
        · cases ran
      · cases ran; exact .refl _
  · cases ran; exact .refl _
theorem accessFor (t : Task) (a : AddressSpace.Access) (addr count : Nat) : Safe (checkUserAccessFor t a addr count) := by
  intro ctx last v hc ran
  unfold checkUserAccessFor at ran
  obtain ⟨c0, c1, r0, ran⟩ := run_bind_ok ran; cases r0
  dsimp only at ran
  split at ran
  · cases ran
  · exact stackGrowthFor t a addr count hc ran
theorem fault (count reachable : Nat) : Safe (checkShortCopyFault count reachable) :=
  of_reads (Walk.Reads.fault count reachable)
theorem readBytes (addr : BitVec 64) (count : Nat) : Safe (readUserBytes addr count) :=
  of_reads (Walk.Reads.readBytes addr count)
theorem read32 (addr : BitVec 64) : Safe (readUser32 addr) := by
  unfold readUser32; exact bind (readBytes addr 4) (fun _ => ret _)
theorem read64 (addr : BitVec 64) : Safe (readUser64 addr) := by
  unfold readUser64; exact bind (readBytes addr 8) (fun _ => ret _)
theorem readTimeSpec (addr : BitVec 64) : Safe (readUserTimeSpec addr) := by
  unfold readUserTimeSpec; exact bind (readBytes addr 16) (fun _ => ret _)
theorem importIovecs (v : BitVec 64) (c : Nat) : Safe (Files.importUserIovecs v c) :=
  of_reads (Walk.Reads.importIovecs v c)
theorem limit (resource : Nat) : Safe (Files.resourceLimit resource) :=
  of_reads (Walk.Reads.limit resource)
theorem setTimeSafe (ts : TimeState) : Safe (setTime ts) := updateSame _
theorem readTime (clock : Clock) : Safe (Time.readTime clock) := by
  intro ctx last v _ ran
  unfold Time.readTime at ran
  have ansKeep : ∀ {c l a}, readAnswer.run c = .ok (a, l) → l.kernel = c.kernel := by
    rintro ⟨k, ans, es, fg, cpu⟩ l a hr; cases ans <;> cases hr; rfl
  obtain ⟨a1, c1, r1, ran⟩ := run_bind_ok ran
  have eq1 := ansKeep r1
  cases a1 with
  | value ns =>
    dsimp only at ran
    obtain ⟨a2, c2, r2, ran⟩ := run_bind_ok ran
    have eq2 := ansKeep r2
    cases a2 with
    | value nanoseconds =>
      dsimp only at ran
      split at ran
      · cases ran
      · obtain ⟨_, c3, r3, ran⟩ := run_bind_ok ran; cases r3
        split at ran
        · obtain ⟨_, c4, r4, ran⟩ := run_bind_ok ran
          have eq4 : c4.kernel.tasks = c2.kernel.tasks ∧ c4.kernel.processes = c2.kernel.processes ∧
              c4.kernel.hostFacts = c2.kernel.hostFacts ∧ c4.kernel.current = c2.kernel.current := by
            unfold setTime modifyKernel at r4; cases r4; exact ⟨rfl, rfl, rfl, rfl⟩
          cases ran
          rw [← eq1, ← eq2]; exact Pid1Keep.same eq4.1 eq4.2.1 eq4.2.2.1 eq4.2.2.2
        · cases ran
    | _ => cases ran
  | _ => cases ran
theorem readExpiry (d : Option Deadline) : Safe (Time.readExpiry d) := by
  intro ctx last v hc ran
  unfold Time.readExpiry at ran
  cases d with
  | none => cases ran
  | some dl =>
    dsimp only [discard, Functor.discard, Functor.mapConst, Functor.map, Function.comp, Function.const] at ran
    unfold StateT.map at ran
    dsimp only [StateT.run] at ran
    cases h1 : (Time.readAtOrAfter dl).run ctx with
    | error e =>
      change Time.readAtOrAfter dl ctx = Except.error e at h1
      rw [h1] at ran; cases ran
    | ok pair =>
      obtain ⟨t, mid⟩ := pair
      change Time.readAtOrAfter dl ctx = Except.ok (t, mid) at h1
      rw [h1] at ran
      simp only [pure, Except.pure] at ran
      cases ran
      change (Time.readAtOrAfter dl).run ctx = .ok (t, mid) at h1
      unfold Time.readAtOrAfter at h1
      obtain ⟨now, c1, r1, h1⟩ := run_bind_ok h1
      have k1 := readTime dl.clock hc r1
      split at h1
      · cases h1
      · cases h1; exact k1
theorem deadlineIn (clock : Clock) (n : Int) : Safe (Time.deadlineIn clock n) := by
  intro ctx last v hc ran
  unfold Time.deadlineIn at ran
  obtain ⟨now, c1, r1, ran⟩ := run_bind_ok ran
  have k1 := readTime clock hc r1
  dsimp only at ran
  split at ran
  · cases ran
  · cases ran; exact k1
theorem deadlineAfter (ms : Nat) : Safe (Time.deadlineAfter ms) := by
  intro ctx last v hc ran
  unfold Time.deadlineAfter at ran
  obtain ⟨now, c1, r1, ran⟩ := run_bind_ok ran
  have k1 := readTime .monotonic hc r1
  dsimp only at ran
  split at ran
  · cases ran
  · cases ran; exact k1

theorem modifyCurrentTask (f : Task → Task) (hpr : ∀ t, (f t).process = t.process) :
    Safe (LinuxUser.Syscalls.modifyCurrentTask f) := by
  intro ctx last v hc ran
  obtain ⟨tid, tk, cur, found, eqK⟩ := run_modifyCurrentTask ran
  obtain ⟨ne, pr⟩ := hc.current_nonInit cur found
  rw [eqK]
  exact Pid1Keep.setTask_other ctx.kernel tid (f tk) ne (by rw [hpr tk]; exact pr)

theorem block (w : Wait) : Safe (LinuxUser.Syscalls.block w) := by
  unfold LinuxUser.Syscalls.block
  refine bind ?_ (fun entry => bind (modifyCurrentTask (fun task => { task with phase := .blocked entry w }) (fun _ => rfl)) (fun _ => ret _))
  unfold getSyscallEntry
  exact bind task (fun t => by cases t.phase <;> first | exact ret _ | exact stop _)

theorem modifyEntryContext (f : Machine.ThreadContext → Except Stop Machine.ThreadContext) :
    Safe (LinuxUser.Syscalls.modifyEntryContext f) := by
  unfold LinuxUser.Syscalls.modifyEntryContext getEntryContext getSyscallEntry
  refine bind (bind (bind task (fun t => by cases t.phase <;> first | exact ret _ | exact stop _)) (fun _ => ret _)) (fun ctx0 => ?_)
  cases h : f ctx0 with
  | error e =>
    intro _ _ _ _ ran
    simp only [liftM, monadLift, MonadLift.monadLift, StateT.run_bind] at ran
    cases ran
  | ok c1 =>
    intro ctx last v hc ran
    obtain ⟨_, _, r1, r2⟩ := run_bind_ok ran
    cases r1
    exact modifyCurrentTask (fun task => { task with phase := .syscall { context := c1 } }) (fun _ => rfl) hc r2

theorem failStore (addr : BitVec 64) (count : Nat) : Safe (LinuxUser.Syscalls.failStore addr count) :=
  update _ (fun k _ => Pid1Keep.of_quiet (Quiet.failedStore k _ _))

theorem writeScalar (count : Nat) (addr : BitVec 64) (value : BitVec (8 * count)) :
    Safe ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) count addr value) := by
  intro ctx last v hc ran
  unfold_writeUserScalar at ran
  obtain ⟨_, c1, r1, ran⟩ := run_bind_ok ran
  have k1 := access .write addr.toNat count hc r1
  have hc1 := k1.ctx hc
  obtain ⟨c2, c3, r2, ran⟩ := run_bind_ok ran
  cases r2
  cases stored : (if AddressSpace.isUserRange addr.toNat count then
      c1.kernel.copyToUser addr.toNat (littleEndianBytes value.toNat count) else none) with
  | none =>
    simp only [stored] at ran
    obtain ⟨_, c4, r4, ran⟩ := run_bind_ok ran
    cases ran
    exact k1.trans (failStore addr count hc1 r4)
  | some copied =>
    simp only [stored] at ran
    obtain ⟨ok, c4, r4, ran⟩ := run_bind_ok ran
    have k4 := succeeds Errno.EFAULT hc1 r4
    cases ok with
    | false =>
      simp only [Bool.not_false, ↓reduceIte] at ran
      obtain ⟨_, c5, r5, ran⟩ := run_bind_ok ran
      cases ran
      exact (k1.trans k4).trans (failStore addr count ((k1.trans k4).ctx hc) r5)
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ran
      obtain ⟨_, c5, r5, ran⟩ := run_bind_ok ran
      cases r5; cases ran
      exact k1.trans (Pid1Keep.of_quiet (Quiet.copy_if stored))

theorem write32 (addr : BitVec 64) (value : BitVec 32) : Safe (writeUser32 addr value) :=
  writeScalar 4 addr value

theorem write64 (addr : BitVec 64) (value : BitVec 64) : Safe (writeUser64 addr value) :=
  writeScalar 8 addr value

theorem writeBytesEnd (addr : BitVec 64) (bytes : List UInt8) (count : Nat) (full : Bool) :
    Safe (writeUserBytesEnd addr bytes count full) := by
  unfold writeUserBytesEnd
  dsimp only
  refine branch _ _ _ (bind (access .write _ _) (fun _ => ?_)) ?_
  all_goals
    intro ctx last v hc ran
    obtain ⟨_, c2, r2, ran⟩ := run_bind_ok ran; cases r2
    obtain ⟨sp, c3, r3, ran⟩ := run_bind_ok ran
    have eq3 := Walk.Reads.space r3
    split at ran
    · split at ran
      · cases ran
      · cases ran; rw [eq3]; exact .refl _
    · cases cp : ctx.kernel.copyToUser addr.toNat (bytes.take count) with
      | none =>
        simp only [cp] at ran
        first | (split at ran <;> cases ran) | cases ran
      | some copied =>
        simp only [cp] at ran
        split at ran
        · cases ran
        · obtain ⟨_, c4, r4, ran⟩ := run_bind_ok ran
          obtain ⟨_, c5, r5, ran⟩ := run_bind_ok ran
          cases r5; cases ran
          exact Pid1Keep.of_quiet (Quiet.copy cp)

theorem writeBytesWithCount (addr : BitVec 64) (bytes : List UInt8) (count : Nat) (full : Bool) :
    Safe (writeUserBytesWithCount addr bytes count full) := by
  unfold writeUserBytesWithCount
  exact bind (writeBytesEnd addr bytes count full) (fun _ => ret _)

theorem writeBytes (addr : BitVec 64) (bytes : List UInt8) (full : Bool := false) :
    Safe (writeUserBytes addr bytes full) := by
  unfold writeUserBytes
  refine bind answer (fun a => ?_)
  cases a <;> first | exact stop _ | exact writeBytesWithCount addr bytes _ full

theorem driver (sp : AddressSpaceId) : Safe (Driver.releaseUnheld sp) := by
  intro ctx last v hc ran
  unfold Driver.releaseUnheld Kvm.releaseUnheld at ran
  obtain ⟨c0, c1, r0, ran⟩ := run_bind_ok ran; cases r0
  obtain ⟨failed, c2, r2, ran⟩ := run_bind_ok ran
  cases ran
  exact Pid1Keep.of_quiet (Quiet.releaseKvm ctx.kernel sp (fun id => !failed.contains id))

theorem cloneStart (address : BitVec 64) : Safe (Clone.start address) := by
  unfold Clone.start
  apply growing
  intro ctx last v hc ran
  obtain ⟨tid, c1, r1, ran⟩ := run_bind_ok ran
  have eq1 := Walk.Reads.current r1
  dsimp only at ran
  split at ran
  · obtain ⟨_, c2, r2, ran⟩ := run_bind_ok ran
    cases ran
    rw [← eq1]; exact write32 address (BitVec.ofNat 32 tid.val) (eq1 ▸ hc) r2
  · cases ran; rw [← eq1]; exact .refl _

theorem checkUserString (address maxLen : Nat) : Safe (LinuxUser.Syscalls.checkUserString address maxLen) := by
  unfold LinuxUser.Syscalls.checkUserString
  refine bind getState (fun c => ?_)
  dsimp only
  cases c.kernel.currentTask? with
  | none => exact ret ()
  | some tk =>
    dsimp only
    cases c.kernel.space? tk.space with
    | none => exact ret ()
    | some sp =>
      dsimp only
      cases List.idxOf? 0 (sp.readPrefix c.kernel.backing .read address maxLen).bytes with
      | none => exact accessFor tk .read address _
      | some nul =>
        dsimp only
        split
        · exact stackGrowthFor tk .read address _
        · exact ret ()

end Safe

namespace SafeFrom

theorem of_safe {k : KernelData} {α : Type} {op : SysM α} (h : Safe op) : SafeFrom k op :=
  fun hc prior ran => prior.trans (h (prior.ctx hc) ran)

theorem seq {k : KernelData} {α β : Type} {op : SysM α} {f : α → SysM β}
    (h1 : SafeFrom k op) (h2 : ∀ v, SafeFrom k (f v)) : SafeFrom k (op >>= f) := by
  intro ctx last v hc prior ran
  obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
  exact h2 x hc (h1 hc prior r1) r2

theorem getContext {k : KernelData} {α : Type} (f : Context → SysM α)
    (next : ∀ ctx, Pid1Keep k ctx.kernel → SafeFrom k (f ctx)) : SafeFrom k (get >>= f) :=
  fun {ctx _ _} hc prior ran =>
    next ctx prior hc prior (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

theorem set {k u : KernelData} (frame : Pid1Keep k u) : SafeFrom k (setKernel u) := by
  rintro _ _ _ _ _ ⟨⟩; exact frame

theorem effect {k : KernelData} (e : LinuxUser.Syscalls.Effect) (frame : Pid1Keep k e.kernel) :
    SafeFrom k (applyEffect e) := by
  rintro _ _ _ _ _ ⟨⟩; exact frame

theorem branch {k : KernelData} {α : Type} (c : Prop) [Decidable c] (yes no : SysM α)
    (l : SafeFrom k yes) (r : SafeFrom k no) : SafeFrom k (if c then yes else no) := by
  split <;> assumption

theorem safe {α : Type} {op : SysM α} (carried : ∀ k, ChildCtx k → SafeFrom k op) : Safe op :=
  fun {ctx _ _} hc ran => carried ctx.kernel hc hc (.refl _) ran

end SafeFrom

namespace SafeOutcome

theorem of_returning {body : SysM (BitVec 64)} (h : Safe body) :
    SafeOutcome (Outcome.returns <$> body) := by
  intro ctx last out hc ran
  rw [StateT.run_map] at ran
  cases inner : body.run ctx with
  | error e => rw [inner] at ran; cases ran
  | ok pair =>
    obtain ⟨v, mid⟩ := pair
    rw [inner] at ran; cases ran
    exact ⟨h hc inner, fun _ _ => nofun⟩

theorem ret (out : Outcome) (good : NoSignalRestore out) : SafeOutcome (pure out) := by
  rintro _ _ _ _ ⟨⟩; exact ⟨.refl _, good⟩

theorem returns (v : BitVec 64) : SafeOutcome (pure (.returns v)) := ret (.returns v) (fun _ _ => nofun)
theorem blocked : SafeOutcome (pure .blocked) := ret .blocked (fun _ _ => nofun)
theorem exits : SafeOutcome (pure .exits) := ret .exits (fun _ _ => nofun)
theorem executes (entry stack : Nat) : SafeOutcome (pure (.executes entry stack)) :=
  ret (.executes entry stack) (fun _ _ => nofun)

theorem stop (err : Stop) : SafeOutcome (throw err) := by rintro _ _ _ _ ⟨⟩

theorem block (w : Wait) : SafeOutcome (LinuxUser.Syscalls.block w) := by
  intro ctx last out hc ran
  have k := Safe.block w hc ran
  unfold LinuxUser.Syscalls.block at ran
  obtain ⟨_, _, _, ran⟩ := run_bind_ok ran
  obtain ⟨_, _, _, ran⟩ := run_bind_ok ran
  cases ran
  exact ⟨k, fun _ _ => nofun⟩

theorem bind {α : Type} {a : SysM α} {f : α → SysM Outcome}
    (ha : Safe a) (hf : ∀ x, SafeOutcome (f x)) : SafeOutcome (a >>= f) := by
  intro ctx last out hc ran
  obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
  have k1 := ha hc r1
  obtain ⟨k2, nr⟩ := hf x (k1.ctx hc) r2
  exact ⟨k1.trans k2, nr⟩

theorem bind_post {a : SysM Outcome} {f : Outcome → SysM Outcome}
    (ha : SafeOutcome a) (hf : ∀ o, NoSignalRestore o → SafeOutcome (f o)) : SafeOutcome (a >>= f) := by
  intro ctx last out hc ran
  obtain ⟨o, mid, r1, r2⟩ := run_bind_ok ran
  obtain ⟨k1, nr1⟩ := ha hc r1
  obtain ⟨k2, nr2⟩ := hf o nr1 (k1.ctx hc) r2
  exact ⟨k1.trans k2, nr2⟩

theorem branch (c : Prop) [Decidable c] (yes no : SysM Outcome)
    (l : SafeOutcome yes) (r : SafeOutcome no) : SafeOutcome (if c then yes else no) := by
  split <;> assumption

theorem growing {body : SysM Outcome} (keeps : SafeOutcome body) :
    SafeOutcome (growingStacks body) := by
  intro ctx next out hc ran
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran hc ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · obtain ⟨k1, nr⟩ := ih _ ((Pid1Keep.of_quiet (Quiet.grow ..)).ctx hc) _ ran
        exact ⟨(Pid1Keep.of_quiet (Quiet.grow ..)).trans k1, nr⟩
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact keeps hc accepted
    · contradiction

theorem dispatch {k : KernelData} {nr : BitVec 64} {raw answers cpu result} {handler : Handler}
    (which : catalog.lookup nr = some handler) (hc : ChildCtx k)
    (body : SafeOutcome (handler raw))
    (done : Syscalls.execute k nr raw answers cpu = .ok result) :
    Pid1Keep k result.kernel ∧ NoSignalRestore result.outcome := by
  unfold Syscalls.execute at done
  rw [which] at done
  unfold runOutcome at done
  dsimp only at done
  cases eq : (withDriverReleaseOnReturn (handler raw)).run
      { kernel := k, answers := answers, cpu := cpu } with
  | error stop => rw [eq] at done; cases done
  | ok pair =>
    obtain ⟨out, ctx⟩ := pair
    rw [eq] at done
    have shape : result.kernel = ctx.kernel ∧ result.outcome = out := by
      rw [show ∀ (x : Outcome × Context) (f : Outcome × Context → Except Stop Result),
        (Except.ok x >>= f) = f x from fun _ _ => rfl] at done
      dsimp only at done
      split at done
      · first | cases done | simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at done
      · cases done; exact ⟨rfl, rfl⟩
    rw [shape.1, shape.2]
    unfold withDriverReleaseOnReturn at eq
    obtain ⟨o, mid, r1, r2⟩ := run_bind_ok eq
    obtain ⟨k1, nr⟩ := body hc r1
    dsimp only at r2
    split at r2
    · obtain ⟨tk, c1, gt, r3⟩ := run_bind_ok r2
      have eq1 := Walk.Reads.task gt
      obtain ⟨_, c2, dr, r4⟩ := run_bind_ok r3
      cases r4
      have k2 := Safe.driver tk.space (by rw [eq1]; exact k1.ctx hc) dr
      exact ⟨k1.trans (eq1 ▸ k2), nr⟩
    · cases r2
      exact ⟨k1, nr⟩

theorem run_outcome {k : KernelData} {answers cpu result} {op : SysM Outcome}
    (hc : ChildCtx k) (h : SafeOutcome op)
    (done : Syscalls.runOutcome k answers op cpu = .ok result) :
    Pid1Keep k result.kernel ∧ NoSignalRestore result.outcome := by
  unfold runOutcome at done
  dsimp only at done
  cases eq : op.run { kernel := k, answers := answers, cpu := cpu } with
  | error stop => rw [eq] at done; cases done
  | ok pair =>
    obtain ⟨out, ctx⟩ := pair
    rw [eq] at done
    have shape : result.kernel = ctx.kernel ∧ result.outcome = out := by
      rw [show ∀ (x : Outcome × Context) (f : Outcome × Context → Except Stop Result),
        (Except.ok x >>= f) = f x from fun _ _ => rfl] at done
      dsimp only at done
      split at done
      · first | cases done | simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at done
      · cases done; exact ⟨rfl, rfl⟩
    rw [shape.1, shape.2]
    exact h hc eq

end SafeOutcome

namespace SafeEnds

theorem of_outcome {k : KernelData} {op : SysM Outcome} (h : SafeOutcome op) : SafeEnds k op := by
  intro ctx last out hc prior ran
  obtain ⟨k1, nr⟩ := h (prior.ctx hc) ran
  exact ⟨prior.trans k1, nr⟩

theorem returning {k : KernelData} {body : SysM (BitVec 64)} (h : SafeFrom k body) :
    SafeEnds k (Outcome.returns <$> body) := by
  intro ctx last out hc prior ran
  rw [StateT.run_map] at ran
  cases inner : body.run ctx with
  | error e => rw [inner] at ran; cases ran
  | ok pair =>
    obtain ⟨v, mid⟩ := pair
    rw [inner] at ran; cases ran
    exact ⟨h hc prior inner, fun _ _ => nofun⟩

theorem seq {k : KernelData} {α : Type} {op : SysM α} {f : α → SysM Outcome}
    (h1 : SafeFrom k op) (h2 : ∀ v, SafeEnds k (f v)) : SafeEnds k (op >>= f) := by
  intro ctx last out hc prior ran
  obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
  exact h2 x hc (h1 hc prior r1) r2

theorem getContext {k : KernelData} (f : Context → SysM Outcome)
    (next : ∀ ctx, Pid1Keep k ctx.kernel → SafeEnds k (f ctx)) : SafeEnds k (get >>= f) :=
  fun {ctx _ _} hc prior ran =>
    next ctx prior hc prior (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

theorem branch {k : KernelData} (c : Prop) [Decidable c] (yes no : SysM Outcome)
    (l : SafeEnds k yes) (r : SafeEnds k no) : SafeEnds k (if c then yes else no) := by
  split <;> assumption

theorem outcome {op : SysM Outcome} (carried : ∀ k, ChildCtx k → SafeEnds k op) : SafeOutcome op :=
  fun {ctx _ _} hc ran => carried ctx.kernel hc hc (.refl _) ran

end SafeEnds

/-! ## Tactics for walking `SysM` bodies -/

macro "safe_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Safe.getState
  | with_reducible exact Safe.answer
  | with_reducible exact Safe.current
  | with_reducible exact Safe.task
  | with_reducible exact Safe.space
  | with_reducible exact Safe.table
  | with_reducible exact Safe.process
  | with_reducible exact Safe.fsContext
  | with_reducible apply Safe.ret
  | with_reducible apply Safe.stop
  | with_reducible apply Safe.succeeds
  | with_reducible apply Safe.errors
  | with_reducible apply Safe.required
  | with_reducible apply Safe.requiredThat
  | with_reducible apply Safe.requiredHolds
  | with_reducible apply Safe.access
  | with_reducible apply Safe.accessFor
  | with_reducible apply Safe.fault
  | with_reducible apply Safe.readBytes
  | with_reducible apply Safe.read32
  | with_reducible apply Safe.read64
  | with_reducible apply Safe.readTimeSpec
  | with_reducible apply Safe.write32
  | with_reducible apply Safe.write64
  | with_reducible apply Safe.writeScalar
  | with_reducible apply Safe.writeBytesWithCount
  | with_reducible apply Safe.writeBytes
  | with_reducible apply Safe.failStore
  | with_reducible apply Safe.importIovecs
  | with_reducible apply Safe.descriptor
  | with_reducible apply Safe.limit
  | with_reducible apply Safe.setTimeSafe
  | with_reducible apply Safe.readTime
  | with_reducible apply Safe.readExpiry
  | with_reducible apply Safe.deadlineIn
  | with_reducible apply Safe.deadlineAfter
  | with_reducible apply Safe.block
  | with_reducible apply Safe.driver
  | with_reducible apply Safe.checkUserString
  | with_reducible refine Safe.bind ?_ (fun _ => ?_)
  | with_reducible apply Safe.branch
  | split)

macro "sfrom_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact SafeFrom.of_safe Safe.space
  | with_reducible exact SafeFrom.of_safe Safe.process
  | with_reducible exact SafeFrom.of_safe Safe.task
  | with_reducible exact SafeFrom.of_safe Safe.table
  | with_reducible exact SafeFrom.of_safe Safe.current
  | with_reducible exact SafeFrom.of_safe Safe.answer
  | with_reducible exact SafeFrom.of_safe Safe.fsContext
  | with_reducible apply SafeFrom.of_safe (Safe.ret _)
  | with_reducible apply SafeFrom.of_safe (Safe.stop _)
  | with_reducible apply SafeFrom.of_safe (Safe.access ..)
  | with_reducible apply SafeFrom.of_safe (Safe.fault ..)
  | with_reducible apply SafeFrom.of_safe (Safe.succeeds _)
  | with_reducible apply SafeFrom.of_safe (Safe.errors _)
  | with_reducible apply SafeFrom.of_safe (Safe.required ..)
  | with_reducible apply SafeFrom.of_safe (Safe.requiredHolds ..)
  | with_reducible apply SafeFrom.of_safe (Safe.readBytes ..)
  | with_reducible apply SafeFrom.of_safe (Safe.write32 ..)
  | with_reducible apply SafeFrom.of_safe (Safe.writeBytes ..)
  | with_reducible apply SafeFrom.of_safe (Safe.importIovecs ..)
  | with_reducible apply SafeFrom.of_safe (Safe.descriptor ..)
  | with_reducible apply SafeFrom.of_safe (Safe.limit _)
  | with_reducible apply SafeFrom.of_safe (Safe.block _)
  | with_reducible refine SafeFrom.getContext _ (fun _ saved => ?_)
  | with_reducible apply SafeFrom.branch
  | with_reducible refine SafeFrom.seq ?_ (fun _ => ?_)
  | split)

macro "sout_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible apply SafeOutcome.returns
  | with_reducible exact SafeOutcome.blocked
  | with_reducible exact SafeOutcome.exits
  | with_reducible apply SafeOutcome.executes
  | with_reducible apply SafeOutcome.stop
  | with_reducible apply SafeOutcome.block
  | with_reducible apply SafeOutcome.branch
  | with_reducible refine SafeOutcome.bind ?_ (fun _ => ?_)
  | split)

/-! ## Fatal exit, signal sends, exit stages, execve completion, and syscall completion -/

theorem Safe.commitGroup (pid : ProcessId) (status : ExitStatus) (otherPid : pid ≠ .namespaceInit) :
    Safe ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status) := by
  intro ctx last members hc ran
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases hp : ctx.kernel.process? pid with
  | none => rw [hp] at ran; cases ran
  | some group =>
    rw [hp] at ran; cases ran
    have allOther : ∀ p ∈ ctx.kernel.threadsInOrder pid, p.1 ≠ pid1 := by
      intro p mem eq1
      unfold KernelData.threadsInOrder at mem
      rw [List.mem_mergeSort, List.mem_filter] at mem
      have lookup : ctx.kernel.task? p.1 = some p.2 := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem.1
      have pr : p.2.process = pid := beq_iff_eq.mp mem.2
      obtain ⟨t0, f0, pr0⟩ := hc.init
      rw [eq1] at lookup
      cases Option.some.inj (lookup.symm.trans f0)
      exact otherPid (pr.symm.trans pr0)
    have fold (st : ExitStatus) (xs : List (Tid × Task)) (m : KernelData) (hxs : ∀ p ∈ xs, p.1 ≠ pid1) :
        Pid1Keep m (xs.foldl (fun cur p => Exit.beginThread cur p.1 p.2 st false) m) := by
      induction xs generalizing m with
      | nil => exact .refl _
      | cons p tail ih =>
        exact (Pid1Keep.beginThread m p.1 p.2 st false (hxs p List.mem_cons_self)).trans
          (ih _ (fun q hq => hxs q (List.mem_cons_of_mem _ hq)))
    let k0 : KernelData := { ctx.kernel with pendingExecs := ctx.kernel.pendingExecs.filter (fun id _ =>
        !(ctx.kernel.task? id).any (fun tk : Task => tk.process == pid)) }
    have h0 : Pid1Keep ctx.kernel k0 := Pid1Keep.same rfl rfl rfl rfl
    have h1 : Pid1Keep k0 (k0.modifyProcess pid fun p =>
        { p with groupExit := some (group.groupExit.getD status) }) :=
      Pid1Keep.modifyProcess _ _ _ (fun _ => rfl)
    exact (h0.trans h1).trans (fold (group.groupExit.getD status) _ _ allOther)

theorem SafeOutcome.fatal (pid : ProcessId) (status : ExitStatus) (otherPid : pid ≠ .namespaceInit) :
    SafeOutcome (Exit.fatal pid status) := by
  intro ctx last out hc ran
  have permitted : pid.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit, otherPid]
  cases group : ctx.kernel.process? pid with
  | none =>
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, permitted,
      liftRequire, StateT.run_pure, Files.commit_group_eq, group] at ran
    contradiction
  | some grp =>
    obtain ⟨t0, f0, pr0⟩ := hc.init
    have peer : (ctx.kernel.threadsInOrder pid).length < ctx.kernel.tasks.size := by
      have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr f0
      unfold KernelData.threadsInOrder
      rw [List.length_mergeSort, ← Std.TreeMap.length_toList]
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨(pid1, t0), mem, by simp [pr0, otherPid.symm]⟩
    rw [fatal_run_with_peer status group (Nat.ne_of_lt peer) permitted] at ran
    cases ran
    have allOther : ∀ p ∈ ctx.kernel.threadsInOrder pid, p.1 ≠ pid1 := by
      intro p hp eq
      unfold KernelData.threadsInOrder at hp
      obtain ⟨listed, grouped⟩ := List.mem_filter.mp (List.mem_mergeSort.mp hp)
      have fP : ctx.kernel.task? p.1 = some p.2 := by
        simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
          Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
      rw [eq] at fP
      obtain rfl : t0 = p.2 := Option.some.inj (f0.symm.trans fP)
      have hEq : p.2.process = pid := by simpa using grouped
      exact otherPid (hEq.symm.trans pr0)
    have fold (st : ExitStatus) (xs : List (Tid × Task)) (m : KernelData)
        (hxs : ∀ p ∈ xs, p.1 ≠ pid1) :
        Pid1Keep m (xs.foldl (fun cur p => Exit.beginThread cur p.1 p.2 st false) m) := by
      induction xs generalizing m with
      | nil => exact .refl _
      | cons p tail ih =>
        exact (Pid1Keep.beginThread m p.1 p.2 st false (hxs p List.mem_cons_self)).trans
          (ih _ (fun q hq => hxs q (List.mem_cons_of_mem _ hq)))
    unfold VM.startGroupExitMembers
    let k0 : KernelData := { ctx.kernel with pendingExecs := ctx.kernel.pendingExecs.filter (fun id _ =>
        !(ctx.kernel.task? id).any (fun tk : Task => tk.process == pid)) }
    let k1 := k0.modifyProcess pid fun p => { p with groupExit := some (grp.groupExit.getD status) }
    have h0 : Pid1Keep ctx.kernel k0 := Pid1Keep.same rfl rfl rfl rfl
    have h1 : Pid1Keep k0 k1 := Pid1Keep.modifyProcess _ _ _ (fun _ => rfl)
    have h2 := fold (grp.groupExit.getD status) (ctx.kernel.threadsInOrder pid) k1 allOther
    exact ⟨((h0.trans h1).trans h2).trans (Pid1Keep.current_other _ none (by simp)), fun _ _ => nofun⟩

theorem Safe.discardInitStop (pid : ProcessId) (sig : Nat) :
    Safe (SendSignal.discardInitStop pid sig) := by
  unfold SendSignal.discardInitStop
  apply SafeFrom.safe
  intro origin _
  repeat' first
    | (apply SafeFrom.set
       refine Pid1Keep.trans (by assumption) ?_
       refine Pid1Keep.trans ?_ (Pid1Keep.mapTasks_same _ _
         (fun _ _ _ => by split <;> rfl)
         (fun _ _ => by split <;> rfl)
         (fun _ _ => by split <;> rfl))
       exact Pid1Keep.modifyProcess _ _ _ (fun _ => rfl))
    | sfrom_step

theorem Safe.queueAllocation : Safe SendSignal.QueueAllocation.read := by
  unfold SendSignal.QueueAllocation.read
  repeat' safe_step

theorem Safe.sendPrepare (target : Tid) (receiver : Task) (sig : Nat) (code : BitVec 32) :
    Safe (SendSignal.prepare target receiver sig code) := by
  unfold SendSignal.prepare SendSignal.action SendSignal.ignored SendSignal.queueEntry
  repeat' first
    | with_reducible exact Safe.queueAllocation
    | with_reducible apply Safe.discardInitStop
    | safe_step

theorem Safe.sendQueue (target : Tid) (info : Signal.Info) :
    Safe (SendSignal.queue target info) := by
  unfold SendSignal.queue
  exact Safe.update _ (fun k _ => Pid1Keep.modifyTask_same k target
    (fun task => { task with pendingSignals := task.pendingSignals ++ [info] })
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))

theorem Safe.sendFileSizeSignal : Safe SendSignal.sendFileSizeSignal := by
  unfold SendSignal.sendFileSizeSignal
  repeat' first
    | with_reducible apply Safe.sendPrepare
    | with_reducible apply Safe.sendQueue
    | safe_step

theorem SafeOutcome.tkillSend (target : Tid) (receiver : Task) (sig : Nat) (code : BitVec 32) :
    SafeOutcome (Tkill.send target receiver sig code) := by
  unfold Tkill.send SendSignal.killCaller
  refine SafeOutcome.bind (Safe.sendPrepare target receiver sig code) (fun del => ?_)
  cases del with
  | dropped r => dsimp only; exact SafeOutcome.ret (.returns r) (fun _ _ => nofun)
  | queued info =>
    dsimp only
    exact SafeOutcome.bind (Safe.sendQueue target info) (fun _ => SafeOutcome.ret (.returns 0) (fun _ _ => nofun))
  | fatal =>
    dsimp only
    intro ctx last out hc ran
    obtain ⟨tk, c1, r1, ran1⟩ := run_bind_ok ran
    obtain ⟨eq1, found⟩ := run_getCurrentTask r1
    subst c1
    cases hcur : ctx.kernel.current with
    | none => simp [KernelData.currentTask?, hcur] at found
    | some tid =>
      have f2 : ctx.kernel.task? tid = some tk := by simpa [KernelData.currentTask?, hcur] using found
      have ⟨_, otherPid⟩ := hc.current_nonInit hcur f2
      exact SafeOutcome.fatal tk.process (.killed sig) otherPid hc ran1

/-! ### `Exit.cleanup`, `Exit.reparent`, `Exit.advance`, `Exit.runStages`, `Execve.complete` -/

theorem Safe.futexLookup (k : KernelData) (task : Task) (addr : BitVec 64) (priv : Bool)
    {key u} (h : Futex.lookup? k task addr priv = some (key, u)) : Pid1Keep k u := by
  unfold Futex.lookup? at h
  cases priv <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  · obtain ⟨sp, _, mp, _, bk, _, _, _, _, _, h2⟩ := h
    have guardRefl : ∀ {c : Prop} [Decidable c] {k0 : FutexKey},
        (Option.bind (guard c : Option Unit) (fun _ => pure (k0, k)) = some (key, u)) → Pid1Keep k u := by
      intro c _ k0 hg
      unfold guard at hg
      split at hg <;> cases hg
      exact .refl _
    split at h2
    · exact guardRefl h2
    · exact guardRefl h2
    · split at h2
      · split at h2
        · cases cp : k.copyFilePage task.space (addr.toNat / BackingStore.pageSize) with
          | none => simp [cp] at h2
          | some next =>
            simp only [cp, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h2
            obtain ⟨_, rfl⟩ := h2
            have q := Quiet.cow_page k task.space (addr.toNat / BackingStore.pageSize)
            rw [cp, Option.getD_some] at q
            exact Pid1Keep.of_quiet q
        · simp only [Option.pure_def, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h2
          obtain ⟨_, rfl⟩ := h2; exact .refl _
      · exact guardRefl h2
    · exact guardRefl h2
    · exact guardRefl h2
    · cases h2
  · obtain ⟨_, _, h2⟩ := h
    cases h2; exact .refl _

theorem Safe.futexWake (key : FutexKey) (count : Nat) (bitset : BitVec 32) :
    Safe (Futex.wake key count bitset) := by
  intro ctx last v hc ran
  unfold Futex.wake at ran
  obtain ⟨_, c1, r1, ran⟩ := run_bind_ok ran; cases r1
  obtain ⟨⟨chosen, _, _, _⟩, c2, r2, ran⟩ := run_bind_ok ran
  have k2 := LinuxLemmas.Futex.waiterChoice_kernel r2
  dsimp only at ran
  obtain ⟨_, c3, r3, ran⟩ := run_bind_ok ran
  cases r3; cases ran
  have fold (xs : List Tid) (k : KernelData) :
      Pid1Keep k (xs.foldl (privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k) := by
    induction xs generalizing k with
    | nil => exact .refl _
    | cons id rest ih => exact (Pid1Keep.wakeWaiter k id).trans (ih _)
  rw [← k2]
  exact fold chosen c2.kernel

theorem Safe.kernelWakeChoice : Safe Futex.KernelWakeChoice.read := by
  unfold Futex.KernelWakeChoice.read
  repeat' safe_step

theorem Safe.futexCheckBacking (sp : AddressSpace) (addr : BitVec 64) : Safe
    ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.checkBacking) sp addr) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.checkBacking))))
  repeat' safe_step

theorem Safe.futexWakeAt (addr : BitVec 64) : Safe (Futex.wakeAt addr) := by
  unfold Futex.wakeAt
  apply SafeFrom.safe
  intro origin _
  repeat' first
    | (apply SafeFrom.set; exact Pid1Keep.trans (by assumption) (Safe.futexLookup _ _ _ _ (by assumption)))
    | with_reducible apply SafeFrom.of_safe (Safe.futexCheckBacking _ _)
    | with_reducible apply SafeFrom.of_safe (Safe.futexWake ..)
    | with_reducible exact SafeFrom.of_safe Safe.kernelWakeChoice
    | sfrom_step

theorem Safe.exitCleanup (tid : Tid) (task : Task) (shared : Bool) :
    Safe (Exit.cleanup tid task shared) := by
  have hd (addr : BitVec 64) (pi pend : Bool) : Safe
      ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.handleDeath) tid addr pi pend) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.handleDeath))))
    repeat' first | with_reducible apply Safe.futexWakeAt | safe_step
  have walk (head offset pending : BitVec 64) (fuel : Nat) (tagged : BitVec 64) : Safe
      ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.walk) tid head offset pending fuel tagged) := by
    induction fuel generalizing tagged with
    | zero =>
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.walk))))
      exact Safe.ret true
    | succ n ih =>
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.walk))))
      repeat' first | with_reducible apply hd | with_reducible apply ih | safe_step
  unfold Exit.cleanup Exit.robustCleanup Exit.clearChildTid
  repeat' first | with_reducible apply walk | with_reducible apply hd | with_reducible apply Safe.futexWakeAt | safe_step

private theorem readWith_ok {α : Type} {reader : List Answer → Option (α × List Answer)}
    {c l : Context} {v : α} (ran : (readWith reader).run c = .ok (v, l)) :
    ∃ rest, reader c.answers = some (v, rest) ∧ l = { c with answers := rest } := by
  unfold readWith at ran
  obtain ⟨c0, m0, hget, ran⟩ := run_bind_ok ran
  cases hget
  split at ran
  · next value rest heq =>
    obtain ⟨_, m1, rm, rfin⟩ := run_bind_ok ran
    cases rm; cases rfin
    exact ⟨rest, heq, rfl⟩
  · cases ran

private theorem reparent_keep {k : KernelData} {tid : Tid} {task : Task} {ctx last : Context} {out : KernelData}
    (otherPid : task.process ≠ .namespaceInit)
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.reparent) k tid task).run ctx = .ok (out, last)) :
    Pid1Keep k out := by
  have passOver (k0 : KernelData) (xs : List ProcessId) : ∀ {c l o},
      ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.passOverAncestors) k0 xs).run c = .ok (o, l) →
      Pid1Keep k0 o := by
    intro c l o hr
    revert hr
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.passOverAncestors))))
    intro hr
    dsimp only at hr
    obtain ⟨o1, c1, hloop, hret⟩ := run_bind_ok hr
    cases hret
    have step (ys : List ProcessId) (acc : KernelData) {c' l' o'}
        (h : (forIn (m := SysM) ys acc fun ancestor __s =>
          have kernel := __s
          if (kernel.aliveThread? ancestor).isSome = true then
            match (kernel.process? ancestor).bind fun x => x.childSubreaper.toOption with
            | some true => do
              throw (Stop.input ReplyError.invalid)
              pure (ForInStep.yield kernel)
            | some false => pure (ForInStep.yield kernel)
            | none =>
              have kernel := kernel.modifyProcess ancestor fun p => { p with childSubreaper := .known false }
              pure (ForInStep.yield kernel)
          else pure (ForInStep.yield kernel)).run c' = Except.ok (o', l')) : Pid1Keep acc o' := by
      induction ys generalizing acc c' with
      | nil => rw [List.forIn_nil] at h; cases h; exact .refl _
      | cons a rest ih =>
        rw [List.forIn_cons] at h
        obtain ⟨st, mid, h1, h2⟩ := run_bind_ok h
        dsimp only at h1
        split at h1
        · split at h1
          · cases h1
          · cases h1; exact ih acc h2
          · cases h1
            refine Pid1Keep.trans ?_ (ih _ h2)
            exact Pid1Keep.modifyProcess acc a _ (fun _ => rfl)
        · cases h1; exact ih acc h2
    exact step xs k0 hloop
  have initAd (k0 : KernelData) : ∀ {c l o t},
      ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.initAdopter) k0).run c = .ok ((o, t), l) →
      Pid1Keep k0 o := by
    intro c l o t hr
    revert hr
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.initAdopter))))
    intro hr
    dsimp only at hr
    cases halive : k0.aliveThread? .namespaceInit with
    | none => rw [halive] at hr; cases hr; exact .refl _
    | some alive =>
      rw [halive] at hr; dsimp only at hr
      split at hr
      · cases hr; exact .refl _
      · cases hproc : k0.process? .namespaceInit with
        | none => rw [hproc] at hr; cases hr; exact .refl _
        | some init =>
          rw [hproc] at hr; dsimp only at hr
          cases hsub : init.childSubreaper.toOption with
          | some b =>
            rw [hsub] at hr
            cases b <;> cases hr <;> exact .refl _
          | none =>
            rw [hsub] at hr; dsimp only at hr
            obtain ⟨a, mid, r1, r2⟩ := run_bind_ok hr
            cases a <;> (cases r2; exact Pid1Keep.modifyProcess _ _ _ (fun _ => rfl))
  have adopt (k0 : KernelData) (ch : List ProcessId) (ad : Tid) : ∀ {c l o},
      ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.adoptChildren) k0 ch ad).run c = .ok (o, l) →
      Pid1Keep k0 o := by
    intro c l o hr
    revert hr
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.adoptChildren))))
    intro hr
    let k1 := k0.reparentChildren ch (some ad)
    have kk1 : Pid1Keep k0 k1 := Pid1Keep.reparentChildren k0 ch (some ad)
    dsimp only at hr
    cases hlist : ch.filter (fun pid => (k1.process? pid).any (fun p => p.exitStatus.isSome)) with
    | nil => rw [hlist] at hr; cases hr; exact kk1
    | cons first others =>
      rw [hlist] at hr
      obtain ⟨⟨prepared, q⟩, c0, rPrep, hr⟩ := run_bind_ok hr
      have prep : k1.prepareParentNotification first = .ok (prepared, q) := by
        cases hp : k1.prepareParentNotification first with
        | error e =>
          simp [k1, hp, Except.mapError, liftM, monadLift, MonadLift.monadLift,
            Functor.map, Except.map] at rPrep
        | ok pair =>
          simp only [k1, hp, Except.mapError, liftM, monadLift, MonadLift.monadLift] at rPrep
          cases rPrep; rfl
      have kp := kk1.trans (Pid1Keep.prepareParentNotification prep)
      have remLoop (rem : List ProcessId) (acc : KernelData) {c' l' o'}
          (hloop : (forIn (m := SysM) rem acc fun pid __s => do
            let __x ← liftM (Except.mapError Stop.gap (__s.prepareParentNotification pid))
            pure (ForInStep.yield __x.1)).run c' = Except.ok (o', l')) : Pid1Keep acc o' := by
        induction rem generalizing acc c' with
        | nil => rw [List.forIn_nil] at hloop; cases hloop; exact .refl _
        | cons p ps ih =>
          rw [List.forIn_cons] at hloop
          obtain ⟨st, mid, h1, h2⟩ := run_bind_ok hloop
          cases pp : acc.prepareParentNotification p with
          | error e =>
            simp only [pp, Except.mapError, liftM, monadLift, MonadLift.monadLift] at h1
            cases h1
          | ok pr =>
            simp only [pp, Except.mapError, liftM, monadLift, MonadLift.monadLift,
              StateT.run_bind, StateT.run_pure] at h1
            cases h1
            exact (Pid1Keep.prepareParentNotification pp).trans (ih pr.1 h2)
      cases q with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        obtain ⟨o1, _, hloop, hret⟩ := run_bind_ok hr; cases hret
        exact kp.trans (remLoop others prepared hloop)
      | true =>
        simp only [↓reduceIte] at hr
        obtain ⟨alloc, c1, _, hr⟩ := run_bind_ok hr
        split at hr
        · obtain ⟨pid, c2, _, hr1⟩ := run_bind_ok hr
          obtain ⟨queued, c3, r3, hr2⟩ := run_bind_ok hr1
          obtain ⟨rest, qn, -⟩ := readWith_ok r3
          obtain ⟨o1, _, hloop, hret⟩ := run_bind_ok hr2; cases hret
          exact (kk1.trans (Pid1Keep.queueParentNotification qn)).trans (remLoop _ queued hloop)
        · obtain ⟨pid, c2, _, hr1⟩ := run_bind_ok hr
          obtain ⟨queued, c3, r3, hr2⟩ := run_bind_ok hr1
          obtain ⟨rest, qn, -⟩ := readWith_ok r3
          obtain ⟨o1, _, hloop, hret⟩ := run_bind_ok hr2; cases hret
          exact (kk1.trans (Pid1Keep.queueParentNotification qn)).trans (remLoop _ queued hloop)
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.reparent))))
  intro ran
  have notInit : ¬((task.process == .namespaceInit && tid == k.namespaceReaper) = true) := by
    simp [otherPid]
  rw [show (if (task.process == .namespaceInit && tid == k.namespaceReaper) = true then _ else _) = _
    from ite_eq_right notInit] at ran
  dsimp only at ran
  cases hch : (k.childrenOf tid).isEmpty with
  | true => rw [hch] at ran; cases ran; exact .refl _
  | false =>
    simp only [hch, Bool.false_eq_true, ↓reduceIte] at ran
    cases hsib : k.aliveThread? task.process with
    | some id => rw [hsib] at ran; cases ran; exact Pid1Keep.reparentChildren k _ _
    | none =>
      rw [hsib] at ran; dsimp only at ran
      have hni2 : (((k.task? k.namespaceReaper).any (fun x => x.process == ProcessId.namespaceInit) &&
          task.process == ProcessId.namespaceInit) = true) → False := by
        intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact otherPid h.2
      rw [ite_eq_right hni2] at ran
      let modeledInit := (k.task? k.namespaceReaper).any (fun x => x.process == ProcessId.namespaceInit)
      let chain := k.ancestors task.process
      let beforeInit := chain.takeWhile (fun x => x != ProcessId.namespaceInit)
      let rootedAtInit := modeledInit && chain.contains ProcessId.namespaceInit
      let mayBeSubreaper (pid : ProcessId) : Bool :=
        (k.aliveThread? pid).isSome && (k.process? pid).any (fun p => p.childSubreaper.toOption != some false)
      cases h1 : rootedAtInit && !beforeInit.any mayBeSubreaper with
      | true =>
        change StateT.run (if (rootedAtInit && !beforeInit.any mayBeSubreaper) = true then _ else _) ctx = Except.ok (out, last) at ran
        simp only [h1, ↓reduceIte] at ran
        obtain ⟨⟨upd, ad⟩, c1, r1, r2⟩ := run_bind_ok ran
        exact (initAd k r1).trans (adopt upd _ ad r2)
      | false =>
        change StateT.run (if (rootedAtInit && !beforeInit.any mayBeSubreaper) = true then _ else _) ctx = Except.ok (out, last) at ran
        simp only [h1, Bool.false_eq_true, ↓reduceIte] at ran
        cases h2 : !k.tasks.toList.any (fun x => !x.2.pfExiting) with
        | true => rw [h2] at ran; cases ran; exact Pid1Keep.reparentChildren k _ _
        | false =>
          simp only [h2, Bool.false_eq_true, ↓reduceIte] at ran
          obtain ⟨a, c1, _, ran⟩ := run_bind_ok ran
          obtain ⟨reaper, valid⟩ := a
          dsimp only at ran
          cases h4 : (reaper == ProcessId.namespaceInit.val && modeledInit) with
          | true =>
            change StateT.run (if (reaper == ProcessId.namespaceInit.val && modeledInit) = true then _ else _) c1 = Except.ok (out, last) at ran
            simp only [h4, ↓reduceIte] at ran
            obtain ⟨upd1, c2, r1, ran⟩ := run_bind_ok ran
            obtain ⟨⟨upd2, ad⟩, c3, r2, ran⟩ := run_bind_ok ran
            exact ((passOver k _ r1).trans (initAd upd1 r2)).trans (adopt upd2 _ ad ran)
          | false =>
            change StateT.run (if (reaper == ProcessId.namespaceInit.val && modeledInit) = true then _ else _) c1 = Except.ok (out, last) at ran
            simp only [h4, Bool.false_eq_true, ↓reduceIte] at ran
            cases h5 : (k.signalGroup? ⟨reaper⟩).isSome with
            | true =>
              simp only [h5, ↓reduceIte] at ran
              cases hgp : k.process? ⟨reaper⟩ with
              | none => rw [hgp] at ran; cases ran
              | some group =>
                rw [hgp] at ran; dsimp only at ran
                cases h6 : (beforeInit.contains ⟨reaper⟩ && group.childSubreaper.toOption != some false) with
                | false =>
                  change StateT.run (if (beforeInit.contains ⟨reaper⟩ && group.childSubreaper.toOption != some false) = true then _ else _) c1 = Except.ok (out, last) at ran
                  simp only [h6, Bool.false_eq_true, ↓reduceIte] at ran; cases ran
                | true =>
                  change StateT.run (if (beforeInit.contains ⟨reaper⟩ && group.childSubreaper.toOption != some false) = true then _ else _) c1 = Except.ok (out, last) at ran
                  simp only [h6, ↓reduceIte] at ran
                  cases hal : k.aliveThread? ⟨reaper⟩ with
                  | none => rw [hal] at ran; cases ran
                  | some adopter =>
                    rw [hal] at ran; dsimp only at ran
                    obtain ⟨upd1, c2, r1, ran⟩ := run_bind_ok ran
                    have kmod : Pid1Keep upd1 (if group.childSubreaper.toOption.isNone = true then
                        upd1.modifyProcess ⟨reaper⟩ (fun p => { p with childSubreaper := .known true }) else upd1) := by
                      split <;> first | exact Pid1Keep.modifyProcess _ _ _ (fun _ => rfl) | exact .refl _
                    exact ((passOver k _ r1).trans kmod).trans (adopt _ _ adopter ran)
            | false =>
              simp only [h5, Bool.false_eq_true, ↓reduceIte] at ran
              let cond7 := rootedAtInit || ((match (k.process? (chain.getLastD task.process)).bind (·.externalParent) with
                  | some (.pid parent) => parent == 0 || parent.toNat == ProcessId.namespaceInit.val
                  | _ => false) && reaper != ProcessId.namespaceInit.val)
              cases h7 : cond7 with
              | true =>
                change StateT.run (if cond7 = true then _ else _) c1 = Except.ok (out, last) at ran
                simp only [h7, ↓reduceIte] at ran; cases ran
              | false =>
                change StateT.run (if cond7 = true then _ else _) c1 = Except.ok (out, last) at ran
                simp only [h7, Bool.false_eq_true, ↓reduceIte] at ran
                obtain ⟨upd1, c2, r1, ran⟩ := run_bind_ok ran
                cases ran
                exact (passOver k _ r1).trans (Pid1Keep.reparentChildren upd1 _ _ _)

theorem SafeOutcome.exitAdvance (work : Task.ExitWork) (clear : Option Bool := none) :
    SafeOutcome (Exit.advance work clear) := by
  intro ctx last out hc ran0
  unfold Exit.advance at ran0
  obtain ⟨tid, c1, r1, ran1⟩ := run_bind_ok ran0
  obtain ⟨eq1, cur⟩ := run_getCurrent r1
  subst c1
  obtain ⟨task, c2, r2, ran2⟩ := run_bind_ok ran1
  obtain ⟨eq2, fcur⟩ := run_getCurrentTask r2
  subst c2
  have found : ctx.kernel.task? tid = some task := by simpa [KernelData.currentTask?, cur] using fcur
  obtain ⟨tidNe, otherPid⟩ := hc.current_nonInit cur found
  obtain ⟨_, c3, r3, ran⟩ := run_bind_ok ran2; cases r3
  cases hst : work.stage with
  | cleanup =>
    simp only [hst] at ran
    split at ran
    · obtain ⟨_, c4, r4, ran⟩ := run_bind_ok ran
      have k4 := Safe.write32 _ _ hc r4
      obtain ⟨_, c5, r5, ran⟩ := run_bind_ok ran; cases r5; cases ran
      refine ⟨k4.trans (Pid1Keep.trans ?_ (Pid1Keep.current_other _ none (by simp))), fun _ _ => nofun⟩
      exact Pid1Keep.modifyTask_other _ tid _ tidNe (fun _ => rfl)
    · split at ran
      · obtain ⟨_, c4, r4, ran⟩ := run_bind_ok ran; cases r4; cases ran
        refine ⟨Pid1Keep.trans ?_ (Pid1Keep.current_other _ none (by simp)), fun _ _ => nofun⟩
        exact Pid1Keep.modifyTask_other _ tid _ tidNe (fun _ => rfl)
      · obtain ⟨_, c4, r4, ran⟩ := run_bind_ok ran
        have k4 := Safe.exitCleanup tid task _ hc r4
        obtain ⟨_, c5, r5, ran⟩ := run_bind_ok ran; cases r5; cases ran
        refine ⟨k4.trans (Pid1Keep.trans ?_ (Pid1Keep.current_other _ none (by simp))), fun _ _ => nofun⟩
        exact Pid1Keep.modifyTask_other _ tid _ tidNe (fun _ => rfl)
  | release =>
    simp only [hst] at ran
    obtain ⟨u, c4, lifted, rest4⟩ := run_bind_ok ran
    obtain ⟨rd, -⟩ := Safe.run_liftM_gap_ok lifted
    obtain ⟨_, c5, set, fin⟩ := run_bind_ok rest4
    rw [LinuxUser.Syscalls.setReleased_run] at set; cases set; cases fin
    refine ⟨Pid1Keep.trans ?_ (Pid1Keep.releaseDeparted rd), fun _ _ => nofun⟩
    refine Pid1Keep.trans ?_ (Pid1Keep.current_other _ none (by simp))
    exact Pid1Keep.modifyTask_other _ tid _ tidNe (fun _ => rfl)
  | notify =>
    simp only [hst] at ran
    let k0 := ctx.kernel.retireSignalTarget task.process tid
    let k1 := if tid == task.process.leaderTid then k0.rememberLeader task.process else k0
    let kt1 := k1.time
    let k2 : KernelData := {
      k1 with
      current := none
      tasks := k1.tasks.erase tid
      time := { kt1 with observations := k1.time.observations.erase (.threadCpu tid) }
    }
    have kk2 : Pid1Keep ctx.kernel k2 := by
      have a : Pid1Keep ctx.kernel k0 := Pid1Keep.retireSignalTarget _ _ _
      have b : Pid1Keep k0 k1 := by unfold k1; split <;> first | exact Pid1Keep.rememberLeader _ _ | exact .refl _
      have c : Pid1Keep k1 k2 :=
        (Pid1Keep.eraseTask_other k1 tid tidNe).trans
          ((Pid1Keep.current_other _ none (by simp)).trans (Pid1Keep.same rfl rfl rfl rfl))
      exact (a.trans b).trans c
    obtain ⟨k3, c4, rRep, ran⟩ := run_bind_ok ran
    have kk3 := kk2.trans (reparent_keep otherPid rRep)
    split at ran
    · obtain ⟨_, c5, r5, ran⟩ := run_bind_ok ran; cases r5; cases ran
      exact ⟨kk3, fun _ _ => nofun⟩
    · obtain ⟨_, c5, r5, ran⟩ := run_bind_ok ran
      split at ran <;> try (cases ran; done)
      rename_i group _
      obtain ⟨⟨k4, evs⟩, c6, rLift, rTail⟩ := run_bind_ok ran
      obtain ⟨_, c7, rMod, rRet⟩ := run_bind_ok rTail; cases rMod; cases rRet
      have fp : k3.finishProcess task.process (group.groupExit.getD work.status)
          (if (tid == task.process.leaderTid) = true then work.status else group.groupExit.getD work.status) =
          .ok (k4, evs) := by
        cases hfp : k3.finishProcess task.process (group.groupExit.getD work.status)
            (if (tid == task.process.leaderTid) = true then work.status else group.groupExit.getD work.status) with
        | error e =>
          simp only [hfp, Except.mapError, liftM, monadLift, MonadLift.monadLift] at rLift
          cases rLift
        | ok pair =>
          simp only [hfp, Except.mapError, liftM, monadLift, MonadLift.monadLift] at rLift
          cases rLift; rfl
      exact ⟨kk3.trans (Pid1Keep.finishProcess fp), fun _ _ => nofun⟩

theorem Safe.exitRunStages (tid : Tid) (tidNe : tid ≠ pid1)
    (stages : List Task.ExitStage := [.cleanup, .release, .notify]) (clear : Option Bool := none) :
    Safe (Exit.runStages tid stages clear) := by
  unfold Exit.runStages
  dsimp only
  refine Safe.bind (Safe.loop _ _ _ (fun due _ => ?_)) (fun _ => Safe.ret ())
  intro ctx last v hc ran
  obtain ⟨_, c1, r1, ran⟩ := run_bind_ok ran; cases r1
  split at ran
  · split at ran
    · obtain ⟨_, c2, r2, ran⟩ := run_bind_ok ran; cases r2
      have kSet : Pid1Keep ctx.kernel { ctx.kernel with current := some tid } :=
        Pid1Keep.current_other ctx.kernel (some tid) (fun eq => tidNe (Option.some.inj eq))
      obtain ⟨_, c3, r3, ran⟩ := run_bind_ok ran; cases ran
      exact kSet.trans (SafeOutcome.exitAdvance _ clear (kSet.ctx hc) r3).1
    · cases ran; exact .refl _
  · cases ran; exact .refl _

private theorem afterExec_defaultActions (ignored : BitVec 64) (sig : Nat) :
    ((Process.afterExec {} ignored).action sig).handler = Signal.SIG_DFL ∨
      ((Process.afterExec {} ignored).action sig).handler = Signal.SIG_IGN := by
  have fold (xs : List Nat) (init : Std.TreeMap Nat Signal.Action compare)
      (hinit : ∀ s, (init.getD s {}).handler = Signal.SIG_DFL ∨ (init.getD s {}).handler = Signal.SIG_IGN) :
      ∀ s, ((xs.foldl (fun actions signal =>
        if !Signal.unblockable signal && Signal.member ignored signal
        then actions.insert signal { handler := Signal.SIG_IGN } else actions) init).getD s {}).handler = Signal.SIG_DFL ∨
        ((xs.foldl (fun actions signal =>
          if !Signal.unblockable signal && Signal.member ignored signal
          then actions.insert signal { handler := Signal.SIG_IGN } else actions) init).getD s {}).handler = Signal.SIG_IGN := by
    induction xs generalizing init with
    | nil => exact hinit
    | cons x xs ih =>
      simp only [List.foldl_cons]
      apply ih
      intro s
      split
      · by_cases h : x = s
        · subst h
          right
          simp only [Std.TreeMap.getD_eq_getD_getElem?, Std.TreeMap.getElem?_insert_self, Option.getD_some]
        · have ne : compare x s ≠ .eq := fun eq => h (Nat.compare_eq_eq.mp eq)
          simpa only [Std.TreeMap.getD_eq_getD_getElem?, Std.TreeMap.getElem?_insert, ne,
            beq_iff_eq, reduceCtorEq, ↓reduceIte] using hinit s
      · exact hinit s
  exact fold _ _ (fun _ => .inl rfl) sig

theorem SafeOutcome.execveComplete (work : PendingExec) :
    SafeOutcome (Execve.complete work) := by
  intro ctx last out hc ran0
  unfold Execve.complete at ran0
  obtain ⟨callerId, c1, r1, ran1⟩ := run_bind_ok ran0
  obtain ⟨eq1, cur⟩ := run_getCurrent r1
  subst c1
  obtain ⟨caller, c2, r2, ran2⟩ := run_bind_ok ran1
  obtain ⟨eq2, fcur⟩ := run_getCurrentTask r2
  subst c2
  have found : ctx.kernel.task? callerId = some caller := by simpa [KernelData.currentTask?, cur] using fcur
  obtain ⟨callerNe, otherPid⟩ := hc.current_nonInit cur found
  obtain ⟨_, c3, r3, ran⟩ := run_bind_ok ran2; cases r3
  dsimp only at ran
  split at ran
  · cases ran
  · let leader := caller.process.leaderTid
    have leaderNe : leader ≠ pid1 := by
      intro eq
      apply otherPid
      unfold leader at eq
      cases hpr : caller.process with
      | mk val =>
        rw [hpr] at eq
        exact congrArg ProcessId.mk (congrArg Tid.val eq)
    let kA := if callerId == leader then ctx.kernel else
      ctx.kernel.reparentChildren (ctx.kernel.childrenOf callerId) (some leader)
    let kB := kA.modifyProcess caller.process fun p => { p with exitedLeader := none, signalTarget := none }
    let ktB := kB.time
    let obsB := (kA.time.observations.get? (.threadCpu callerId)).elim
      (kA.time.observations.erase (.threadCpu callerId))
      ((kA.time.observations.erase (.threadCpu callerId)).insert (.threadCpu leader))
    let kC : KernelData := {
      kB with
      current := some leader
      pendingExecs := kB.pendingExecs.erase callerId
      namespaceReaper := if caller.process == .namespaceInit then leader else kB.namespaceReaper
      tasks := (kB.tasks.erase callerId).insert leader { caller with threadOrder := 0 }
      time := { ktB with observations := obsB }
    }
    have kkC : Pid1Keep ctx.kernel kC := by
      have kAkeep : Pid1Keep ctx.kernel kA := by
        unfold kA; split <;> first | exact .refl _ | exact Pid1Keep.reparentChildren _ _ _
      have kBkeep : Pid1Keep kA kB := Pid1Keep.modifyProcess _ _ _ (fun _ => rfl)
      have kCkeep : Pid1Keep kB kC := by
        have e1 := Pid1Keep.eraseTask_other kB callerId callerNe
        have e2 := Pid1Keep.setTask_other { kB with tasks := kB.tasks.erase callerId } leader
          { caller with threadOrder := 0 } leaderNe otherPid
        have e3 := Pid1Keep.current_other
          ({ kB with tasks := kB.tasks.erase callerId }.setTask leader { caller with threadOrder := 0 })
          (some leader) (fun eq => leaderNe (Option.some.inj eq))
        exact (e1.trans e2).trans (e3.trans (Pid1Keep.same rfl rfl rfl rfl))
      exact (kAkeep.trans kBkeep).trans kCkeep
    obtain ⟨_, c4, r4, ran⟩ := run_bind_ok ran; cases r4
    obtain ⟨_, c5, r5, ran⟩ := run_bind_ok ran
    have k5 := kkC.trans (Safe.exitCleanup leader caller _ (kkC.ctx hc) r5)
    obtain ⟨_, c6, r6, ran⟩ := run_bind_ok ran
    have k6 : Pid1Keep ctx.kernel c6.kernel := by
      refine k5.trans ?_
      exact Safe.modifyCurrentTask (fun t => Rseq.clear { t with clearChildTid := 0, robustHead := 0 })
        (fun _ => rfl) (k5.ctx hc) r6
    have hc6 := k6.ctx hc
    have fatalBody (file : FileId) {c : Context} (hc' : ChildCtx c.kernel) {o l}
        (hf0 : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run c = .ok (o, l)) :
        Pid1Keep c.kernel l.kernel ∧ NoSignalRestore o := by
      revert hf0
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.fatal))))
      intro hf0
      obtain ⟨tk, cm1, rm1, hf1⟩ := run_bind_ok hf0
      obtain ⟨eqm, ft⟩ := run_getCurrentTask rm1
      subst cm1
      cases hcur' : c.kernel.current with
      | none => simp [KernelData.currentTask?, hcur'] at ft
      | some tid' =>
        have ft' : c.kernel.task? tid' = some tk := by simpa [KernelData.currentTask?, hcur'] using ft
        have ⟨_, op'⟩ := hc'.current_nonInit hcur' ft'
        obtain ⟨_, cm2, rm2, hf2⟩ := run_bind_ok hf1
        have eq2 : cm2.kernel = c.kernel := by cases rm2; rfl
        obtain ⟨_, cm3, rm3, hf3⟩ := run_bind_ok hf2
        have k3 : Pid1Keep c.kernel cm3.kernel := by
          cases rm3; rw [eq2]; exact Pid1Keep.clearUnkillable c.kernel tk.process
        obtain ⟨k4, nr⟩ := SafeOutcome.fatal tk.process (.killed Signal.SIGSEGV true) op' (k3.ctx hc') hf3
        exact ⟨k3.trans k4, nr⟩
    cases work with
    | killed file _ =>
      obtain ⟨kf, nr⟩ := fatalBody file hc6 ran
      exact ⟨k6.trans kf, nr⟩
    | install file executable input choice layout stackLimit interpreter =>
      obtain ⟨failed, c7, r7, ran⟩ := run_bind_ok ran
      have k7 : Pid1Keep c6.kernel c7.kernel := by
        rw [Safe.reads_readIfNext _ r7]; exact .refl _
      have hc7 := k7.ctx hc6
      cases failed with
      | true =>
        simp only [↓reduceIte] at ran
        obtain ⟨kf, nr⟩ := fatalBody file hc7 ran
        exact ⟨(k6.trans k7).trans kf, nr⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ran
        obtain ⟨_, c8, r8, ran⟩ := run_bind_ok ran; cases r8
        obtain ⟨_, c9, r9, ran⟩ := run_bind_ok ran; have eq9 := Walk.Reads.table r9
        obtain ⟨_, c10, r10, ran⟩ := run_bind_ok ran
        have eq10 : c10.kernel = c9.kernel := by
          unfold getProcess at r10; simp only [StateT.run_bind, StateT.run_get, pure_bind] at r10
          split at r10 <;> cases r10; rfl
        obtain ⟨curTask, c11, r11, ran⟩ := run_bind_ok ran
        have eq11 := Walk.Reads.task r11
        have curEq : c11.kernel = c7.kernel := eq11.trans (eq10.trans eq9)
        obtain ⟨released, c12, r12, ran12⟩ := run_bind_ok ran
        obtain ⟨rd, rfl⟩ := Safe.run_liftM_gap_ok r12
        obtain ⟨_, c13, r13, ran⟩ := run_bind_ok ran12
        rw [LinuxUser.Syscalls.setReleased_run] at r13; cases r13; cases ran
        have curPr : curTask.process ≠ .namespaceInit := by
          obtain ⟨_, f11⟩ := run_getCurrentTask r11
          rw [eq10, eq9] at f11
          cases hcur7 : c7.kernel.current with
          | none => simp [KernelData.currentTask?, hcur7] at f11
          | some t7 =>
            exact (hc7.current_nonInit hcur7 (by simpa [KernelData.currentTask?, hcur7] using f11)).2
        have k12 : Pid1Keep c7.kernel released := by
          refine Pid1Keep.trans ?_ (Pid1Keep.releaseDeparted rd)
          refine ⟨?_, rfl, ?_, id, ?_⟩
          · intro t f
            refine ⟨t, ?_, rfl, rfl, fun _ => rfl⟩
            change (c7.kernel.tasks.insert leader _)[pid1]? = some t
            rw [Std.TreeMap.getElem?_insert]
            split
            · rename_i eq
              exact (leaderNe (Std.LawfulEqCmp.eq_of_compare eq)).elim
            · exact f
          · intro act id p got sig
            simp only [KernelData.process?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at got
            split at got
            · cases got
              exact afterExec_defaultActions _ sig
            · exact act id p (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using got) sig
          · intro ni id tk got neId
            simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at got
            split at got
            · cases got; exact curPr
            · exact ni id tk (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using got) neId
        exact ⟨(k6.trans k7).trans k12, fun _ _ => nofun⟩

/-! ### `Engine.deliverSignals` and `Engine.completeSyscall` -/

theorem deliverSignals_keep {s u : KernelState} {t es out intr growth}
    (hc : ChildCtx s.external) (otherTid : t ≠ pid1)
    (ran : Engine.deliverSignals P s t es intr growth = .next u out) :
    Pid1Keep s.external u.external := by
  have fin {a b : KernelState} {e1 e2 i1}
      (h : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) a e1 i1 = .next b e2) :
      Pid1Keep a.external b.external := by
    rw [Files.finish_signal_eq] at h
    cases i1 with
    | none => cases h; exact .refl _
    | some p => cases p; cases h; exact .refl _
  have finWake {a b : KernelState} {e1 e2 i1}
      (h : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
        { a with external := if (a.external.task? t).any (·.sharedSignalWake) then
          a.external.modifyTask t fun task => { task with sharedSignalWake := false } else a.external }
        e1 i1 = .next b e2) : Pid1Keep a.external b.external := by
    have hf := fin h; dsimp only at hf
    split at hf
    · exact (Pid1Keep.modifyTask_same a.external t (fun task => { task with sharedSignalWake := false })
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).trans hf
    · exact hf
  have userRet {a b : KernelState} {e1 e2}
      (h : Rseq.onUserReturn t (.next a e1) = .next b e2) : Pid1Keep a.external b.external := by
    simp only [Rseq.onUserReturn] at h
    cases r : Rseq.refreshIfNotified a.external t with
    | error stop => rw [r] at h; cases stop <;> contradiction
    | ok k =>
      rw [r] at h; cases h
      unfold Rseq.refreshIfNotified at r
      split at r
      · exact Files.refresh_relation Pid1Keep Pid1Keep.refl
          (fun h1 h2 => h1.trans h2) (fun ok => Pid1Keep.of_quiet (Quiet.copy ok))
          (fun _ _ => Pid1Keep.modifyTask_same _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
          (fun _ _ => Pid1Keep.modifyTask_same _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) r
      · cases r; exact .refl _
  have upTo (fuel : Nat) : ∀ {a b : KernelState} {e1 e2},
      ChildCtx a.external →
      Engine.deliverSignalsUpTo P fuel a t e1 intr growth = .next b e2 →
      Pid1Keep a.external b.external := by
    induction fuel with
    | zero =>
      intro a b e1 e2 _ h; rw [Engine.deliverSignalsUpTo] at h; exact finWake h
    | succ fuel ih =>
      intro a b e1 e2 hcA h
      rw [Engine.deliverSignalsUpTo] at h; dsimp only at h
      split at h <;> try exact finWake h
      rename_i task isTask
      split at h <;> try exact finWake h
      rename_i info _
      split at h <;> try contradiction
      rename_i proc isProc
      let k := Files.dequeueSignal a.external t task info
      have prior : Pid1Keep a.external k := by
        unfold k Files.dequeueSignal
        have op : task.process ≠ .namespaceInit := hcA.nonInit t task isTask otherTid
        split
        · dsimp only
          refine Pid1Keep.trans ?_ (Pid1Keep.modifyTask_same _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
          exact Pid1Keep.setTask_other _ t _ otherTid op
        · dsimp only
          refine Pid1Keep.trans ?_ (Pid1Keep.modifyTask_same _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
          exact Pid1Keep.modifyProcess _ _ _ (fun _ => rfl)
      have hcK := prior.ctx hcA
      split at h
      · exact prior.trans (ih hcK h)
      · rename_i notIgn
        have isDef : (proc.action info.number).handler = Signal.SIG_DFL := by
          rcases hcA.actions _ _ isProc info.number with d | ig
          · exact d
          · simp [Signal.Action.ignores, ig] at notIgn
        simp only [isDef, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
        change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) =
          Step.Result.next b e2 at h
        by_cases prot : (k.unkillable task.process && !Signal.unblockable info.number) = true
        · rw [ite_eq_left prot] at h
          exact prior.trans (ih hcK h)
        · rw [ite_eq_right prot] at h
          cases act : Signal.defaultAction info.number with
          | terminate core =>
            rw [act] at h; dsimp only at h
            rw [Files.fatal_delivery_eq] at h
            change (match Syscalls.runOutcome (if false then k.clearUnkillable task.process else k) []
                (Exit.fatal task.process (.killed info.number core)) with
              | .ok r => Step.Result.next { a with external := r.kernel } _
              | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next b e2 at h
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            cases res : Syscalls.runOutcome k [] (Exit.fatal task.process (.killed info.number core)) with
            | error stop => simp [res] at h; cases stop <;> contradiction
            | ok r =>
              simp only [res] at h; cases h
              have op := hcA.nonInit t task isTask otherTid
              exact prior.trans (SafeOutcome.run_outcome hcK (SafeOutcome.fatal task.process _ op) res).1
          | ignore | stop => rw [act] at h; contradiction
  unfold Engine.deliverSignals at ran
  have withRefresh {r : Step.Result} (ran' : Rseq.onUserReturn t r = .next u out)
      (each : ∀ v emitted, r = .next v emitted → Pid1Keep s.external v.external) :
      Pid1Keep s.external u.external := by
    cases r with
    | next v emitted => exact (each v emitted rfl).trans (userRet ran')
    | _ => simp [Rseq.onUserReturn] at ran'
  apply withRefresh ran
  intro v emitted dispatch
  split at dispatch
  · split at dispatch
    · exact upTo _ hc dispatch
    · exact fin dispatch
  · exact fin dispatch

theorem completeSyscall_keep {s u : KernelState} {r : Syscalls.Result} {t es}
    (hcR : ChildCtx r.kernel) (otherTid : t ≠ pid1)
    (kept : NoSignalRestore r.outcome)
    (ran : Engine.completeSyscall P s t r = .next u es) :
    Pid1Keep r.kernel u.external := by
  cases out : r.outcome with
  | returns value =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran
    · have gaps : ∀ (c : Prop) [Decidable c] (a b),
          (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next u es := by
        intro c _ a b
        split <;> nofun
      exact (gaps _ _ _ ran).elim
    cases caller : r.kernel.pendingSyscall? t with
    | none => simp [caller] at ran
    | some c =>
      simp only [caller] at ran
      have op : c.task.process ≠ .namespaceInit := hcR.nonInit t c.task (TaskAt.lookup c.toTaskAt) otherTid
      have kSet : Pid1Keep r.kernel (r.kernel.setTask t { c.task with phase := .user }) :=
        Pid1Keep.setTask_other r.kernel t { c.task with phase := .user } otherTid op
      exact kSet.trans (deliverSignals_keep (kSet.ctx hcR) otherTid ran)
  | executes entry stack =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    rename_i tid caller before hcur _ _ _
    have tidNe : tid ≠ pid1 := fun eq => hcR.notCur (hcur.trans (congrArg some eq))
    exact deliverSignals_keep hcR tidNe ran
  | blocked =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran
    · cases ran; exact Pid1Keep.current_other _ none (by simp)
    · split at ran <;> try contradiction
      split at ran <;> try contradiction
      cases ran
      refine Pid1Keep.trans ?_ (Pid1Keep.current_other _ none (by simp))
      apply Pid1Keep.modifyTask_same <;> (intro _; rfl)
  | exits =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    cases ran; exact .refl _
  | restores ctx fp => exact (kept ctx fp out).elim

end ProvableZdr.Gate.Proof.Receive
