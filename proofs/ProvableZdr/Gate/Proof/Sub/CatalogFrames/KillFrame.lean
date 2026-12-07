import ProvableZdr.Gate.Proof.Sub.CatalogFrames.SnRows
import ProvableZdr.Gate.Proof.ProcFrames
import ProvableZdr.Gate.Proof.Machine.Quiet.ExitEffects
import ProvableZdr.Gate.Proof.Machine.Quiet.ReplyInodes
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.StagesDead

/-! # kill (row 62)

Footprint `{ files := false, pipes := false }`. Its tables are owed only while init lives at the
end (`HandlerEffect.tables`), and kill can end the caller's own group (`SendSignal.killCaller`,
`Exit.fatal`). The tables are walked under `KA k u := Alive u → Alive k ∧ SN k u ∧ u.pipes =
k.pipes`, a preorder.

- `Exit.fatal` commits the group, then runs the exit stages only if the group holds every task.
  If it holds every task, init's task is a member and the commit marks it exiting
  (`fold_alive`); the stages never bring a dead init back (`StagesDead.stages_dead`), so init is
  dead at the end.
- Otherwise the call ends at the commit, which changes no table (`ExitEffects.beginThread`) and
  revives no task (`beginThread_alive`). -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk
open ProvableZdr.Gate.Proof.Files.WriteActions (KernelKeeps)

set_option maxRecDepth 8000

/-! ## The relation -/

def KA (k u : KernelData) : Prop := Quiet.Alive u → Quiet.Alive k ∧ SN k u ∧ u.pipes = k.pipes

namespace KA

theorem refl (k : KernelData) : KA k k := fun alive => ⟨alive, Pre.refl k, rfl⟩

theorem trans {a b c : KernelData} (ab : KA a b) (bc : KA b c) : KA a c := fun alive =>
  let ⟨a2, s2, p2⟩ := bc alive
  let ⟨a1, s1, p1⟩ := ab a2
  ⟨a1, Pre.trans s1 s2, p2.trans p1⟩

instance : Pre KA := ⟨refl, trans⟩

theorem of_resources {k u : KernelData} (same : ExitNotify.resources u = ExitNotify.resources k)
    (alive : Quiet.Alive u → Quiet.Alive k) : KA k u := by
  simp only [ExitNotify.resources, Prod.mk.injEq] at same
  obtain ⟨_, fs, back, spaces, pipes, files, kvm⟩ := same
  exact fun a => ⟨alive a, SN.of_fields fs back spaces (by rw [files]) (by rw [kvm]), pipes⟩

theorem of_tasks {k u : KernelData} (tasks : u.tasks = k.tasks) (sn : SN k u)
    (pipes : u.pipes = k.pipes) : KA k u := fun ⟨t, hit, w⟩ =>
  ⟨⟨t, by simpa only [KernelData.task?, tasks] using hit, w⟩, sn, pipes⟩

theorem of_exitWork {k u : KernelData}
    (same : (u.task? pid1).map Task.exitWork = (k.task? pid1).map Task.exitWork) (sn : SN k u)
    (pipes : u.pipes = k.pipes) : KA k u := fun ⟨t, hit, w⟩ => by
  rw [hit, Option.map_some, w] at same
  obtain ⟨t0, h0, e0⟩ := Option.map_eq_some_iff.mp same.symm
  exact ⟨⟨t0, h0, e0⟩, sn, pipes⟩

end KA

/-! ## Beginning exits revives no task -/

theorem retarget_task (k : KernelData) (tid q : Tid) (task : Task) (mask : BitVec 64) :
    ((k.retargetSignals tid task mask).task? q).map Task.exitWork =
      (k.task? q).map Task.exitWork := by
  unfold KernelData.retargetSignals
  simp only [Id.run]
  split
  · rfl
  · apply (privconst% LinuxUserProofs.VM.ExitGroup LinuxUserProofs.VM.forIn_preserves)
      (fun (b : BitVec 64 × KernelData) => (b.2.task? q).map Task.exitWork)
    intro a b
    by_cases stop : (b.1 == 0) = true
    · simp only [ite_eq_left stop]; rfl
    · simp only [ite_eq_right stop]
      by_cases wake : (a.2.exitWork.isNone && b.1 &&& ~~~a.2.blockedSignals != 0) = true
      · simp only [wake, ↓reduceIte]
        change ((b.2.modifyTask a.1 (fun t => {t with sharedSignalWake := true})).task? q).map
          Task.exitWork = _
        rw [LinuxUserProofs.task?_modifyTask]
        split
        · rename_i eq
          subst q
          cases b.2.task? a.1 <;> rfl
        · rfl
      · simp only [wake]; rfl

/-- After `beginThread` for `id`, init lives only if it lived before, and `id` is not init unless
its task value had exit work already. -/
theorem beginThread_alive {v : KernelData} {id : Tid} {t : Task} {st : ExitStatus} {pf : Bool}
    (alive : Quiet.Alive (Exit.beginThread v id t st pf)) :
    Quiet.Alive v ∧ (id ≠ pid1 ∨ t.exitWork.isSome = true) := by
  obtain ⟨t', hit, w⟩ := alive
  unfold Exit.beginThread at hit
  simp only [Id.run] at hit
  split at hit
  · rename_i had
    exact ⟨⟨t', hit, w⟩, .inr had⟩
  · let mid := v.retargetSignals id t (~~~t.blockedSignals)
    let store := match t.phase with | .starting _ addr => some addr | _ => none
    let queued : Task.ExitWork := ⟨st, .cleanup, store, t.heldWait, pf⟩
    let mark := fun (x : Task) => Rseq.clear {x with phase := .exiting queued, pendingSignals := []}
    have changed : (mid.modifyTask id mark).task? pid1 = some t' := by
      let marked := mid.modifyTask id mark
      change (if !marked.onlyLiveThread id t.process then marked else marked.modifyProcess t.process
        (fun g => {g with groupExit := g.groupExit <|> some st})).task? pid1 = _ at hit
      split at hit <;> exact hit
    rw [LinuxUserProofs.task?_modifyTask] at changed
    by_cases eq : id = pid1
    · subst eq
      simp only [↓reduceIte] at changed
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp changed
      simp [mark, Rseq.clear, Task.exitWork] at w
    · simp only [eq, ↓reduceIte] at changed
      have view := retarget_task v id pid1 t (~~~t.blockedSignals)
      change (mid.task? pid1).map Task.exitWork = _ at view
      rw [changed, Option.map_some, w] at view
      obtain ⟨t0, h0, e0⟩ := Option.map_eq_some_iff.mp view.symm
      exact ⟨⟨t0, h0, e0⟩, .inl eq⟩

theorem fold_alive (st : ExitStatus) : ∀ (xs : List (Tid × Task)) (v : KernelData),
    Quiet.Alive (xs.foldl (fun k (x : Tid × Task) => Exit.beginThread k x.1 x.2 st false) v) →
    Quiet.Alive v ∧ ∀ x ∈ xs, x.1 ≠ pid1 ∨ x.2.exitWork.isSome = true
  | [], _, alive => ⟨alive, by simp⟩
  | x :: xs, v, alive => by
    obtain ⟨a1, all⟩ := fold_alive st xs _ alive
    obtain ⟨a0, hx⟩ := beginThread_alive a1
    refine ⟨a0, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact all y hy

theorem fold_resources (st : ExitStatus) : ∀ (xs : List (Tid × Task)) (v : KernelData),
    ExitNotify.resources
      (xs.foldl (fun k (x : Tid × Task) => Exit.beginThread k x.1 x.2 st false) v) =
      ExitNotify.resources v
  | [], _ => rfl
  | x :: xs, v => (fold_resources st xs _).trans (ExitEffects.beginThread v x.1 x.2 st false)

theorem fold_size (st : ExitStatus) : ∀ (xs : List (Tid × Task)) (v : KernelData),
    (xs.foldl (fun k (x : Tid × Task) => Exit.beginThread k x.1 x.2 st false) v).tasks.size =
      v.tasks.size
  | [], _ => rfl
  | x :: xs, v => (fold_size st xs _).trans
      ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.beginThread_taskCount) v x.1 x.2 st)

/-- A group holding every task holds init's task. -/
theorem threads_all {k : KernelData} {pid : ProcessId} {t : Task} (hit : k.task? pid1 = some t)
    (full : (k.threadsInOrder pid).length = k.tasks.size) : (pid1, t) ∈ k.threadsInOrder pid := by
  have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr
    (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using hit)
  unfold KernelData.threadsInOrder at full ⊢
  rw [List.length_mergeSort, ← Std.TreeMap.length_toList] at full
  apply List.mem_mergeSort.mpr
  refine List.mem_filter.mpr ⟨mem, ?_⟩
  apply Classical.byContradiction
  intro bad
  exact absurd full (Nat.ne_of_lt (List.length_filter_lt_length_iff_exists.mpr ⟨_, mem, bad⟩))

/-! ## Group death -/

/-- The exit stages never bring a dead init back. -/
abbrev StagesKeepDead : Prop := ∀ (tid : Tid) (stages : List Task.ExitStage) (clear : Option Bool),
  KernelKeeps (fun u => ¬ Quiet.Alive u) (Exit.runStages tid stages clear)

theorem keeps_forIn {I : KernelData → Prop} {α β : Type} (xs : List α) (b : β)
    {f : α → β → SysM (ForInStep β)} (each : ∀ a y, KernelKeeps I (f a y)) :
    KernelKeeps I (forIn xs b f) := by
  induction xs generalizing b with
  | nil => rw [List.forIn_nil]; exact Files.WriteActions.KernelKeeps.ret (base := I) _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine Files.WriteActions.KernelKeeps.seq (base := I) (each x b) ?_
    rintro (y | y)
    · exact Files.WriteActions.KernelKeeps.ret (base := I) _
    · exact ih _

theorem from_fatal (dead : StagesKeepDead) {k : KernelData} (pid : ProcessId) (status : ExitStatus) :
    From KA k (Exit.fatal pid status) := by
  intro ctx last v prior ran
  unfold Exit.fatal at ran
  have ran := Transfers.run_get_bind ran
  try dsimp only at ran
  obtain ⟨_, c3, checked, ran⟩ := run_bind_ok ran
  rw [Files.check_init_exit_eq] at checked
  cases allowed : pid.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error err => rw [allowed] at checked; contradiction
  | ok permitted =>
    simp only [allowed, liftRequire] at checked
    cases checked
    obtain ⟨members, c4, committed, ran⟩ := run_bind_ok ran
    rw [Files.commit_group_eq] at committed
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at committed
    cases chosen : ctx.kernel.process? pid with
    | none => rw [chosen] at committed; contradiction
    | some g =>
      rw [chosen] at committed
      cases committed
      have ran := Transfers.run_get_bind ran
      try dsimp only at ran
      obtain ⟨_, c5, modified, ran⟩ := run_bind_ok ran
      cases modified
      split at ran
      · rename_i cond
        obtain ⟨_, c6, looped, ran⟩ := run_bind_ok ran
        cases ran
        refine fun alive => absurd alive
          (keeps_forIn (I := fun u => ¬ Quiet.Alive u) _ _ ?each (fun a5 => ?_) looped)
        case each =>
          rintro ⟨tid, _⟩ _
          dsimp only
          exact Files.WriteActions.KernelKeeps.seq (base := fun u => ¬ Quiet.Alive u)
            (dead tid _ _)
            (fun _ => Files.WriteActions.KernelKeeps.ret (base := fun u => ¬ Quiet.Alive u) _)
        obtain ⟨am, all⟩ := fold_alive _ _ _ a5
        obtain ⟨t, hit, w⟩ := am
        have full : (ctx.kernel.threadsInOrder pid).length = ctx.kernel.tasks.size := by
          have := (Bool.and_eq_true _ _).mp cond
          exact (beq_iff_eq.mp this.1).trans (fold_size _ _ _)
        rcases all _ (threads_all hit full) with ne | had
        · exact ne rfl
        · simp [w] at had
      · cases ran
        refine Pre.trans prior (KA.of_resources (fold_resources _ _ _) fun a5 => ?_)
        obtain ⟨⟨t, hit, w⟩, _⟩ := fold_alive _ _ _ a5
        exact ⟨t, hit, w⟩

/-! ## The walks -/

theorem from_killCaller {k : KernelData} (target : ProcessId) (signal : Nat) :
    From KA k (SendSignal.killCaller target signal) :=
  from_fatal StagesDead.stages_dead target _

macro_rules | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_killCaller _ _)
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_fatal StagesDead.stages_dead _ _)

theorem KA.of_view {k u : KernelData} (same : ExitNotify.resources u = ExitNotify.resources k)
    (view : (u.task? pid1).map Task.exitWork = (k.task? pid1).map Task.exitWork) : KA k u := by
  simp only [ExitNotify.resources, Prod.mk.injEq] at same
  obtain ⟨_, fs, back, spaces, pipes, files, kvm⟩ := same
  exact KA.of_exitWork view (SN.of_fields fs back spaces (by rw [files]) (by rw [kvm])) pipes

private theorem wakeTask_view (k : KernelData) (t q : Tid) :
    ((k.modifyTask t fun task => { task with sharedSignalWake := true }).task? q).map
      Task.exitWork = (k.task? q).map Task.exitWork := by
  rw [LinuxUserProofs.task?_modifyTask]
  split
  · rename_i eq
    subst eq
    cases k.task? t <;> rfl
  · rfl

theorem wake_view (s : KernelData) (pid : ProcessId) (sug : Tid) (sig : Nat) (q : Tid) :
    ((s.wakeForSignal pid sug sig).1.task? q).map Task.exitWork = (s.task? q).map Task.exitWork := by
  unfold KernelData.wakeForSignal
  simp only [Id.run]
  repeat' split
  all_goals first
    | rfl
    | exact wakeTask_view _ _ _
    | exact (wakeTask_view _ _ _).trans rfl

theorem wake_resources (s : KernelData) (pid : ProcessId) (sug : Tid) (sig : Nat) :
    ExitNotify.resources (s.wakeForSignal pid sug sig).1 = ExitNotify.resources s := by
  unfold KernelData.wakeForSignal
  simp only [Id.run]
  repeat' split
  all_goals rfl

theorem KA.wake (k : KernelData) (pid : ProcessId) (sug : Tid) (sig : Nat) :
    KA k (k.wakeForSignal pid sug sig).1 :=
  KA.of_view (wake_resources k pid sug sig) (wake_view k pid sug sig pid1)

theorem KA.wakeEq {k u : KernelData} {r : Option Tid} {pid : ProcessId} {sug : Tid} {sig : Nat}
    (h : k.wakeForSignal pid sug sig = (u, r)) : KA k u := by
  have w := KA.wake k pid sug sig
  rw [h] at w
  exact w

/-- A map over the tasks that keeps every exit work (`SendSignal.discardInitStop`). -/
theorem KA.mapTasks (k : KernelData) (f : Tid → Task → Task)
    (hf : ∀ i t, (f i t).exitWork = t.exitWork) : KA k { k with tasks := k.tasks.map f } := by
  refine KA.of_view rfl ?_
  simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
  cases k.tasks[pid1]? <;> simp [hf]

theorem KA.wakeProcess (k : KernelData) (pid : ProcessId) (sug : Tid) (sig : Nat) (p : ProcessId)
    (f : Process → Process) : KA k ((k.wakeForSignal pid sug sig).1.modifyProcess p f) :=
  KA.trans (KA.wake k pid sug sig) (KA.of_tasks rfl (SN.of_fields rfl rfl rfl rfl rfl) rfl)

theorem TtyKept.wakeProcess (k : KernelData) (pid : ProcessId) (sug : Tid) (sig : Nat)
    (p : ProcessId) (f : Process → Process) :
    TtyKept k ((k.wakeForSignal pid sug sig).1.modifyProcess p f) := by
  have same := wake_resources k pid sug sig
  simp only [ExitNotify.resources, Prod.mk.injEq] at same
  exact TtyKept.same same.1

/-- A leaf `KA k u` for an update outside the tasks, the files, the KVM objects and the pipes. -/
macro "ka_fields" : tactic =>
  `(tactic| (refine KA.of_tasks ?_ ?_ ?_; (focus (ttys_eq; done)); (focus (sn_leaf; done)); (focus (ttys_eq; done))))

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show KA _ _); first
      | exact KA.refl _
      | exact KA.wakeProcess _ _ _ _ _ _
      | ka_fields
      | (refine KA.trans (KA.wakeEq (by assumption)) ?_; ka_fields)
      | (refine KA.trans (KA.wake _ _ _ _) ?_; ka_fields)
      | (refine KA.trans ?_ (KA.mapTasks _ _ (fun _ _ => by split <;> rfl)); ka_fields)))

macro_rules
  | `(tactic| hwalk_leaf) =>
    `(tactic| ((with_reducible show TtyKept _ _); exact TtyKept.wakeProcess _ _ _ _ _ _))

set_option maxHeartbeats 8000000 in
theorem tk_kill raw : Walk.Act TtyKept (Kill.execute raw) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem ka_kill raw : Walk.Act KA (Kill.execute raw) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

theorem frame_62 : HandlerFrame 62 Kill.execute := by
  intro raw _ _ _ ran
  refine ⟨fun _ => tk_kill raw ran, fun sealed free alive => ?_⟩
  obtain ⟨_, sn, pipes⟩ := ka_kill raw ran alive
  rw [show footprint 62 = { files := false, pipes := false } from rfl]
  exact ⟨fun _ => sn.1 sealed, fun _ => pipes, fun o => absurd o (by decide), fun _ => sn.2 free⟩

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
