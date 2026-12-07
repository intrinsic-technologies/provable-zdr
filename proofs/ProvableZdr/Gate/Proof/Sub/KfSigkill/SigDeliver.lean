import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigStep
import ProvableZdr.Gate.Proof.Machine.Pid1Init

/-! # `SigStep` through signal retargeting, thread exit and group-exit staging

The updates a fatal signal makes: `retargetSignals` raises the wake flag of other threads of the
dying group, `Exit.beginThread` gives a member exit work, and `startGroupExitMembers` commits the
group status and starts every member. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM

/-- A `forIn` over a list keeps any invariant each step keeps. -/
theorem forIn_inv {α β : Type} (I : β → Prop) (step : α → β → Id (ForInStep β)) (xs : List α)
    (keep : ∀ a ∈ xs, ∀ b, I b → I (match step a b with | .done b' | .yield b' => b'))
    (b : β) (start : I b) : I (forIn xs b step : Id β) := by
  induction xs generalizing b with
  | nil => exact start
  | cons a xs ih =>
    have h := keep a (List.mem_cons_self ..) b start
    simp only [List.forIn_cons]
    cases e : step a b with
    | done v => simp only [e] at h; exact h
    | yield v =>
      simp only [e] at h
      exact ih (fun a' m => keep a' (List.mem_cons_of_mem _ m)) v h

/-- The task fields other than the wake flag. -/
def rowNoWake (t : Task) := (t.process, t.exitWork, t.pendingSignals, t.blockedSignals, t.phase)

/-- A step that raises wake flags only on threads of a committed group. -/
theorem wakeOnly {owner : Tid} {k u : KernelData} {pid : ProcessId}
    (procs : u.processes = k.processes)
    (rows : ∀ x, (u.task? x).map rowNoWake = (k.task? x).map rowNoWake)
    (woken : ∀ x t, u.task? x = some t → t.sharedSignalWake = true →
      (∃ t0, k.task? x = some t0 ∧ t0.sharedSignalWake = true) ∨ t.process = pid)
    (committed : KilledAt k pid) : SigStep owner k u := by
  have pr : u.process? = k.process? := by funext x; simp only [KernelData.process?, procs]
  have back {x t} (found : u.task? x = some t) : ∃ t0, k.task? x = some t0 ∧ t.process = t0.process ∧
      t.exitWork = t0.exitWork ∧ t.pendingSignals = t0.pendingSignals ∧
      t.blockedSignals = t0.blockedSignals ∧ t.phase = t0.phase := by
    have same := rows x
    cases prev : k.task? x with
    | none => simp [found, prev] at same
    | some t0 =>
      have eq : rowNoWake t = rowNoWake t0 := by simpa [found, prev] using same
      simp only [rowNoWake, Prod.mk.injEq] at eq
      exact ⟨t0, rfl, eq⟩
  have presentT (x) : (u.task? x).isSome = (k.task? x).isSome := by
    have := congrArg Option.isSome (rows x); simpa only [Option.isSome_map] using this
  have killedU : KilledAt u pid := by simpa only [KilledAt, pr] using committed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t _ found i mem
    obtain ⟨t0, was, _, _, pe, _⟩ := back found
    exact .inl ⟨t0, was, pe ▸ mem⟩
  · intro x p _ found i mem
    rw [pr] at found
    exact .inl ⟨p, found, mem⟩
  · intro x t _ found wk
    rcases woken x t found wk with o | same
    · exact .inl o
    · exact .inr (.inl (same ▸ killedU))
  · intro x t old _ found was
    obtain ⟨t0, was', _, _, _, b, _⟩ := back found
    rw [was] at was'; cases was'; exact b
  · rintro x e w _ ⟨t, got, blocked⟩
    obtain ⟨t0, was, _, _, _, _, ph⟩ := back got
    exact .inl ⟨t0, was, ph ▸ blocked⟩
  · intro x st h _; rw [pr]; exact h
  · intro x t old found was
    obtain ⟨t0, was', p, _⟩ := back found
    rw [was] at was'; cases was'; exact p
  · intro x t old found was h
    obtain ⟨t0, was', p, _⟩ := back found
    rw [was] at was'; cases was'; rw [pr, p]; exact h
  · intro x t old found was h
    obtain ⟨t0, was', _, w, _⟩ := back found
    rw [was] at was'; cases was'; rw [w]; exact h
  · intro r
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x t found i mem
      obtain ⟨t0, was, _, _, pe, _⟩ := back found
      exact r.pending x t0 was i (pe ▸ mem)
    · intro x t w found wk
      obtain ⟨t0, was, _, we, _⟩ := back found
      exact r.work x t0 w was (we ▸ wk)
    · intro x p found; rw [pr] at found; exact r.shared x p found
    · intro x p st found; rw [pr] at found; exact r.group x p st found
    · intro x p st found; rw [pr] at found; exact r.leader x p st found
  · intro x h; rw [presentT] at h; exact h
  · intro x h; rw [pr] at h; exact h

theorem threadsFrom_drop_mem {k : KernelData} {pid : ProcessId} {start : Tid} {x : Tid × Task}
    (mem : x ∈ ((privconst% LinuxUser.Signal.Pending LinuxUser.KernelData.threadsFrom) k pid start).drop 1) :
    k.task? x.1 = some x.2 ∧ x.2.process = pid := by
  have inner := List.mem_of_mem_drop mem
  rw [InitSame.threads_from_eq] at inner
  apply InitSame.threadsInOrder_mem
  rcases List.mem_append.mp inner with a | a
  · exact (List.dropWhile_sublist _).subset a
  · exact (List.takeWhile_sublist _).subset a

/-- Retargeting a leaving thread's shared signals raises wake flags on its group only. -/
theorem retarget_sig {owner : Tid} (k : KernelData) (tid : Tid) (task : Task) (mask : BitVec 64)
    (committed : task.signalPending = false ∨ KilledAt k task.process) :
    SigStep owner k (k.retargetSignals tid task mask) ∧
      (k.retargetSignals tid task mask).processes = k.processes := by
  unfold KernelData.retargetSignals
  simp only [Id.run]
  split
  · exact ⟨.refl _ _, rfl⟩
  · rename_i pending
    have killed : KilledAt k task.process := by
      rcases committed with off | kd
      · simp [off] at pending
      · exact kd
    let I := fun (b : BitVec 64 × KernelData) => b.2.processes = k.processes ∧
      (∀ x, (b.2.task? x).map rowNoWake = (k.task? x).map rowNoWake) ∧
      (∀ x t, b.2.task? x = some t → t.sharedSignalWake = true →
        (∃ t0, k.task? x = some t0 ∧ t0.sharedSignalWake = true) ∨ t.process = task.process)
    have start (b : BitVec 64 × KernelData) (hb : b.2 = k) : I b := by
      subst hb
      exact ⟨rfl, fun _ => rfl, fun x t found wk => .inl ⟨t, found, wk⟩⟩
    refine (fun (h : I _) => ⟨wakeOnly h.1 h.2.1 h.2.2 killed, h.1⟩) (forIn_inv I _ _ ?_ _ (start _ rfl))
    intro a mem b hb
    obtain ⟨lookup, proc⟩ := threadsFrom_drop_mem mem
    obtain ⟨id, other⟩ := a
    obtain ⟨bits, kern⟩ := b
    obtain ⟨hp, hr, hw⟩ := hb
    dsimp only at lookup proc hp hr hw ⊢
    by_cases noBits : (bits == 0) = true
    · simp only [noBits, ↓reduceIte]; exact ⟨hp, hr, hw⟩
    · simp only [noBits, Bool.false_eq_true, ↓reduceIte]
      by_cases cond : (other.exitWork.isNone && bits &&& ~~~other.blockedSignals != 0) = true
      · simp only [cond, ↓reduceIte]
        have goal : I (bits &&& other.blockedSignals,
            kern.modifyTask id fun t => {t with sharedSignalWake := true}) := by
          refine ⟨hp, ?_, ?_⟩
          · intro x
            rw [task?_modifyTask]
            split
            · subst x; rw [Option.map_map]; exact hr id
            · exact hr x
          · intro x t found wk
            rw [task?_modifyTask] at found
            split at found
            · subst x
              obtain ⟨t1, was, rfl⟩ := Option.map_eq_some_iff.mp found
              have row := hr id
              rw [was, lookup] at row
              simp only [Option.map_some, Option.some.injEq, rowNoWake, Prod.mk.injEq] at row
              exact .inr (row.1.trans proc)
            · exact hw x t found wk
        exact goal
      · simp only [cond, Bool.false_eq_true, ↓reduceIte]; exact ⟨hp, hr, hw⟩

/-- The exit mark `beginThread` puts on a member. -/
theorem exitMark_core {owner : Tid} (k : KernelData) (tid : Tid) (work : Task.ExitWork) :
    SigCore owner k (k.modifyTask tid fun t => Rseq.clear {t with phase := .exiting work, pendingSignals := []}) :=
  SigStep.modifyTask_core k tid _ (fun _ _ => rfl) (fun _ _ i mem => by simp [Rseq.clear] at mem)
    (fun t _ wk => .inl wk) (fun _ _ _ => rfl) (fun _ _ _ e w h => by simp [Rseq.clear] at h)
    (fun _ _ _ => rfl)

theorem exitMark_ranged (k : KernelData) (tid : Tid) (work : Task.ExitWork)
    (range : Contracts.Attempt.StatusRange work.status) (r : Ranged k) :
    Ranged (k.modifyTask tid fun t => Rseq.clear {t with phase := .exiting work, pendingSignals := []}) :=
  SigStep.modifyTask_ranged k tid _ (fun _ _ i mem => by simp [Rseq.clear] at mem)
    (fun t _ w wk => by
      simp only [Rseq.clear, Task.exitWork, Option.some.injEq] at wk
      subst wk; exact range) r

/-- `groupExit <|> some status`. -/
theorem commitOr_core {owner : Tid} (k : KernelData) (pid : ProcessId) (status : ExitStatus) :
    SigCore owner k (k.modifyProcess pid fun g => {g with groupExit := g.groupExit <|> some status}) :=
  SigStep.modifyProcess_core k pid _ (fun p _ i mem => .inl mem) (fun p st _ h => by simp [h])

theorem commitOr_ranged (k : KernelData) (pid : ProcessId) (status : ExitStatus)
    (range : Contracts.Attempt.StatusRange status) (r : Ranged k) :
    Ranged (k.modifyProcess pid fun g => {g with groupExit := g.groupExit <|> some status}) :=
  SigStep.modifyProcess_ranged k pid _ (fun p _ i mem => .inl mem)
    (fun p _ st h => by
      cases hg : p.groupExit with
      | none => simp [hg] at h; exact .inr (h ▸ range)
      | some s' => simp [hg] at h; exact .inl (by rw [h]))
    (fun p _ st h => .inl h) r

theorem commitOr_keeps (k : KernelData) (pid : ProcessId) (status : ExitStatus) (x : ProcessId) (st : ExitStatus)
    (h : (k.process? x).bind Process.groupExit = some st) :
    ((k.modifyProcess pid fun g => {g with groupExit := g.groupExit <|> some status}).process? x).bind
      Process.groupExit = some st := by
  rw [SigStep.process?_modifyProcess']
  split
  · subst x
    cases hp : k.process? pid with
    | none => simp [hp] at h
    | some p => simp only [hp, Option.bind_some] at h; simp [h]
  · exact h

/-- One member's exit start (`Exit.beginThread`). -/
theorem beginThread_sig {owner : Tid} (k : KernelData) (tid : Tid) (task : Task) (status : ExitStatus)
    (pf : Bool) (committed : task.signalPending = false ∨ KilledAt k task.process) :
    SigCore owner k (Exit.beginThread k tid task status pf) ∧
      (Contracts.Attempt.StatusRange status → Ranged k → Ranged (Exit.beginThread k tid task status pf)) ∧
      (∀ x st, (k.process? x).bind Process.groupExit = some st →
        ((Exit.beginThread k tid task status pf).process? x).bind Process.groupExit = some st) := by
  unfold Exit.beginThread
  simp only [Id.run]
  split
  · exact ⟨.refl _ _, fun _ r => r, fun _ _ h => h⟩
  · obtain ⟨ret, procs⟩ := retarget_sig (owner := owner) k tid task (~~~task.blockedSignals) committed
    have keep1 (x st) (h : (k.process? x).bind Process.groupExit = some st) :
        ((k.retargetSignals tid task (~~~task.blockedSignals)).process? x).bind Process.groupExit = some st := by
      simpa only [KernelData.process?, procs] using h
    split <;> split
    all_goals first
      | exact ⟨ret.core.trans (exitMark_core _ _ _),
          fun range r => exitMark_ranged _ _ ⟨status, _, _, _, _⟩ range (ret.ranged r), fun x st h => keep1 x st h⟩
      | exact ⟨(ret.core.trans (exitMark_core _ _ _)).trans (commitOr_core _ _ _),
          fun range r => commitOr_ranged _ _ _ range (exitMark_ranged _ _ ⟨status, _, _, _, _⟩ range (ret.ranged r)),
          fun x st h => commitOr_keeps _ _ _ x st (keep1 x st h)⟩

theorem SigCore.congr_right {owner : Tid} {k u u' : KernelData} (h : SigCore owner k u)
    (tasks : u'.task? = u.task?) (procs : u'.process? = u.process?) : SigCore owner k u' := by
  obtain ⟨a, b, c, d, e, f, g, i, x, l, m⟩ := h
  have killed (pid) : KilledAt u' pid = KilledAt u pid := by simp only [KilledAt, procs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [tasks, killed] using a
  · simpa only [procs, killed] using b
  · simpa only [tasks, killed] using c
  · simpa only [tasks] using d
  · simpa only [Coverage.WaitingAt, tasks] using e
  · simpa only [procs] using f
  · simpa only [tasks] using g
  · simpa only [tasks, procs] using i
  · simpa only [tasks] using x
  · simpa only [tasks] using l
  · simpa only [procs] using m

/-- The member fold of a group exit, for members of a committed group. -/
theorem fold_begin {owner : Tid} (pid : ProcessId) (status : ExitStatus)
    (f : KernelData → Tid × Task → KernelData)
    (hf : ∀ m id member, f m (id, member) = Exit.beginThread m id member status false)
    (members : List (Tid × Task)) (mem : ∀ m ∈ members, m.2.process = pid) :
    ∀ k : KernelData, KilledAt k pid →
      SigCore owner k (members.foldl f k) ∧
      (Contracts.Attempt.StatusRange status → Ranged k → Ranged (members.foldl f k)) := by
  induction members with
  | nil => intro k _; exact ⟨.refl _ _, fun _ r => r⟩
  | cons m rest ih =>
    intro k killed
    obtain ⟨id, member⟩ := m
    rw [List.foldl_cons, hf]
    have hm : member.process = pid := mem _ (List.mem_cons_self ..)
    obtain ⟨c1, r1, keep⟩ := beginThread_sig (owner := owner) k id member status false
      (.inr (by rw [hm]; exact killed))
    obtain ⟨c2, r2⟩ := ih (fun m h => mem m (List.mem_cons_of_mem _ h)) _
      (by obtain ⟨st, h⟩ := killed; exact ⟨st, keep pid st h⟩)
    exact ⟨c1.trans c2, fun range r => r2 range (r1 range r)⟩

theorem startGroup_shape {owner : Tid} (k P : KernelData) (pid : ProcessId) (proc : Process) (st : ExitStatus)
    (f : KernelData → Tid × Task → KernelData)
    (hf : ∀ m id member, f m (id, member) = Exit.beginThread m id member st false)
    (tasks : P.task? = k.task?) (procs : P.process? = k.process?)
    (found : k.process? pid = some proc) (req : proc.groupExit = none ∨ proc.groupExit = some st)
    (members : List (Tid × Task)) (mem : ∀ m ∈ members, m.2.process = pid) :
    SigCore owner k {members.foldl f (P.modifyProcess pid fun p => {p with groupExit := some st}) with current := none} ∧
      (Contracts.Attempt.StatusRange st → Ranged k →
        Ranged {members.foldl f (P.modifyProcess pid fun p => {p with groupExit := some st}) with current := none}) := by
  have c1 : SigCore owner k (P.modifyProcess pid fun p => {p with groupExit := some st}) :=
    ((SigCore.refl owner k).congr_right tasks procs).trans
      (SigStep.modifyProcess_core P pid _ (fun p _ i mem => .inl mem) (fun p st' hp h => by
        rw [procs, found] at hp; cases hp
        rcases req with r | r
        · rw [r] at h; cases h
        · rw [r] at h; exact h))
  have r1 (range : Contracts.Attempt.StatusRange st) (rk : Ranged k) :
      Ranged (P.modifyProcess pid fun p => {p with groupExit := some st}) :=
    SigStep.modifyProcess_ranged P pid _ (fun p _ i mem => .inl mem)
      (fun p _ st' h => .inr (by simp only [Option.some.injEq] at h; subst h; exact range))
      (fun p _ st' h => .inl h) (rk.congr tasks procs)
  have killed : KilledAt (P.modifyProcess pid fun p => {p with groupExit := some st}) pid :=
    ⟨st, by rw [SigStep.process?_modifyProcess']; simp [procs, found]⟩
  obtain ⟨c2, r2⟩ := fold_begin (owner := owner) pid st f hf members mem _ killed
  exact ⟨(c1.trans c2).congr_right rfl rfl, fun range rk => (r2 range (r1 range rk)).congr rfl rfl⟩

/-- `startGroupExitMembers`: commit the group status, then start every member. -/
theorem startGroup_sig {owner : Tid} (k : KernelData) (pid : ProcessId) (proc : Process) (status : ExitStatus)
    (members : List (Tid × Task)) (found : k.process? pid = some proc)
    (mem : ∀ m ∈ members, m.2.process = pid) :
    SigCore owner k (startGroupExitMembers k pid proc status members) ∧
      (Contracts.Attempt.StatusRange (proc.groupExit.getD status) → Ranged k →
        Ranged (startGroupExitMembers k pid proc status members)) := by
  unfold startGroupExitMembers
  refine startGroup_shape k _ pid proc (proc.groupExit.getD status) _ ?_ ?_ ?_ found ?_ members mem
  · intro m id member; rfl
  · rfl
  · rfl
  · cases h : proc.groupExit <;> simp

/-! ## Delivery -/

/-- The wake-flag recompute of the owner after a dequeue. -/
theorem wakeRecompute_sig {owner : Tid} (mid : KernelData) :
    SigStep owner mid (mid.modifyTask owner fun t =>
      {t with sharedSignalWake := !(t.unblockedSignals (mid.sharedPending t)).isEmpty}) :=
  SigStep.modifyTask_gen mid owner _ (fun _ _ => rfl) (fun _ _ i mem => .inl mem)
    (fun _ _ _ => .inr (.inr rfl)) (fun ne => absurd rfl ne) (fun ne => absurd rfl ne)
    (fun r t was w wk => r.work owner t w was wk) (fun _ _ h => h)

/-- Dequeuing one entry for the owner. -/
theorem dequeue_sig {owner : Tid} {k : KernelData} {task : Task} (found : k.task? owner = some task)
    (info : Signal.Info) : SigStep owner k (dequeueSignal k owner task info) := by
  unfold dequeueSignal
  refine SigStep.trans ?_ (wakeRecompute_sig _)
  split
  · exact SigStep.setTask_gen found _ rfl (fun i mem => .inl (List.mem_of_mem_erase mem)) (fun h => .inl h)
      (fun ne => absurd rfl ne) (fun ne => absurd rfl ne) (fun r w wk => r.work owner task w found wk) id
  · exact SigStep.ofCore
      (SigStep.modifyProcess_core k task.process _ (fun p _ i mem => .inl (List.mem_of_mem_erase mem))
        (fun p st _ h => h))
      (SigStep.modifyProcess_ranged k task.process _ (fun p _ i mem => .inl (List.mem_of_mem_erase mem))
        (fun p _ st h => .inl h) (fun p _ st h => .inl h))

/-- Finishing delivery clears the owner's wake flag and may settle registers. -/
theorem deliverZero_sig {s u : KernelState} {tid : Tid} {events after interrupted growths}
    (step : Engine.deliverSignalsUpTo P 0 s tid events interrupted growths = .next u after) :
    SigStep tid s.external u.external := by
  let cleared := s.external.modifyTask tid fun t => {t with sharedSignalWake := false}
  let next := if (s.external.task? tid).any (·.sharedSignalWake) then cleared else s.external
  have ext : u.external = next := by
    change (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := next} events interrupted = .next u after at step
    cases interrupted with
    | none => cases step; rfl
    | some pair => obtain ⟨number, code⟩ := pair; cases step; rfl
  rw [ext]; dsimp only [next]; split
  · exact SigStep.modifyTask_gen _ tid _ (fun _ _ => rfl) (fun _ _ i mem => .inl mem)
      (fun _ _ h => by simp at h) (fun ne => absurd rfl ne) (fun ne => absurd rfl ne)
      (fun r t was w wk => r.work tid t w was wk) (fun _ _ h => h)
  · exact .refl _ _

/-- The delivery loop of a task outside the namespace init with default dispositions. -/
theorem deliverUpTo_sig (fuel : Nat) {s u : KernelState} {tid : Tid} {task : Task} {proc : Process}
    (found : s.external.task? tid = some task) (group : s.external.process? task.process = some proc)
    (child : task.process ≠ .namespaceInit) (other : tid ≠ pid1) (parent : Pid1ProcessFacts s.external)
    (defaults : ∀ n, (proc.action n).ignores n = false → (proc.action n).handler = Signal.SIG_DFL)
    {events interrupted growths es}
    (edge : Engine.deliverSignalsUpTo P fuel s tid events interrupted growths = .next u es) :
    SigStep tid s.external u.external := by
  induction fuel generalizing s task proc with
  | zero => exact deliverZero_sig edge
  | succ fuel ih =>
    cases chosen : task.nextSignal? <|> task.nextSignal? (s.external.sharedForDelivery task) with
    | none => rw [delivery_no_candidate found chosen] at edge; exact deliverZero_sig edge
    | some info =>
      let mid : KernelState := {s with external := dequeueSignal s.external tid task info}
      have deq : SigStep tid s.external mid.external := dequeue_sig found info
      obtain ⟨t, p, ht, hp, ident, actions, _, _⟩ := dequeue_queue_origin found group info
      have sameAction (n : Nat) : p.action n = proc.action n := by simp [Process.action, actions]
      have root := dequeue_child_parent parent other child info
      cases ignored : (proc.action info.number).ignores info.number with
      | true =>
        rw [(delivery_ignored_branch found group chosen ignored fuel events interrupted growths).1] at edge
        exact deq.trans (ih (s := mid) ht (by rw [ident]; exact hp) (by rw [ident]; exact child) root
          (fun n => by simpa only [sameAction] using defaults n) edge)
      | false =>
        have defaulted := defaults info.number ignored
        cases action : Signal.defaultAction info.number with
        | terminate core =>
          rw [delivery_fatal_branch found group chosen child ignored defaulted action] at edge
          obtain ⟨ue, _⟩ := child_fatal_step (s := mid) root child hp _ _ _ edge
          obtain ⟨sc, sr⟩ := startGroup_sig (owner := tid) mid.external task.process p (.killed info.number core)
            (mid.external.threadsInOrder task.process) hp (fun m mem => (InitSame.threadsInOrder_mem mem).2)
          rw [ue]
          refine SigStep.ofCore (deq.core.trans sc) (fun rk => sr ?_ (deq.ranged rk))
          cases hg : p.groupExit with
          | some st => exact (deq.ranged rk).group _ p st hp hg
          | none =>
            show Contracts.Attempt.StatusRange (.killed info.number core)
            obtain priv | ⟨g, lookup, sh⟩ := delivery_queue_origin s.external task chosen
            · exact rk.pending tid task found info priv
            · exact rk.shared _ g lookup info sh
        | ignore | stop =>
          rw [Engine.deliverSignalsUpTo] at edge
          simp [found, chosen, group, ignored, defaulted, KernelData.unkillable, child, action] at edge

/-- The rseq refresh changes no signal field, phase or group. -/
theorem refresh_sig {owner : Tid} {k u : KernelData} {tid : Tid} (refreshed : Rseq.refresh k tid = .ok u) :
    SigStep owner k u := by
  have view (q) := rseq_refresh_view (q := q) refreshed
  have distinct : tid ≠ (⟨tid.val+1⟩ : Tid) := by
    intro eq
    have bad := congrArg Tid.val eq
    change tid.val = tid.val+1 at bad
    omega
  have procs : u.processes = k.processes := congrArg Prod.fst (rseq_refresh_other distinct refreshed).1
  refine SigStep.of_setter ⟨fun q => ?_, fun q => by simp only [KernelData.process?, procs]⟩ ?_
  · simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map Prod.snd) (view q)
  · intro q e w ⟨t, found, ph⟩
    have v := view q
    rw [found] at v
    cases ht : k.task? q with
    | none => simp [ht] at v
    | some old =>
      simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at v
      exact ⟨old, ht, by rw [← v.1]; exact ph⟩

theorem onUserReturn_sig {owner : Tid} {result : Step.Result} {u : KernelState} {tid : Tid} {es}
    (done : Rseq.onUserReturn tid result = .next u es) :
    ∃ mid, result = .next mid es ∧ SigStep owner mid.external u.external := by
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
    · exact refresh_sig ref
    · cases ref; exact .refl _ _

/-- `deliverSignals` of a task with nothing pending, or of a child task with default dispositions. -/
theorem deliverSignals_sig {s u : KernelState} {tid : Tid} {task : Task}
    (found : s.external.task? tid = some task)
    (cases_ : task.signalPending = false ∨
      (task.process ≠ .namespaceInit ∧ tid ≠ pid1 ∧ Pid1ProcessFacts s.external ∧
        ∃ proc, s.external.process? task.process = some proc ∧
          ∀ n, (proc.action n).ignores n = false → (proc.action n).handler = Signal.SIG_DFL))
    {events interrupted growths es}
    (edge : Engine.deliverSignals P s tid events interrupted growths = .next u es) :
    SigStep tid s.external u.external := by
  unfold Engine.deliverSignals at edge
  rw [found] at edge
  obtain ⟨mid, scan, ret⟩ := onUserReturn_sig (owner := tid) edge
  refine SigStep.trans ?_ ret
  cases pending : task.signalPending with
  | true =>
    simp only [pending, ite_true] at scan
    rcases cases_ with off | ⟨child, other, parent, proc, group, defaults⟩
    · rw [pending] at off; cases off
    · exact deliverUpTo_sig _ found group child other parent defaults scan
  | false =>
    simp only [pending, Bool.false_eq_true, ite_false] at scan
    have same : mid.external = s.external := by
      cases interrupted with
      | none => cases scan; rfl
      | some pair => obtain ⟨number, code⟩ := pair; cases scan; rfl
    rw [same]; exact .refl _ _

end ProvableZdr.Gate.Proof.KfSigkill
