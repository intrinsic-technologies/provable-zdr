import ProvableZdr.Gate.Contracts.Coverage.PhaseKept
import ProvableZdr.Gate.Proof.Files.Schedule
import ProvableZdr.Gate.Proof.Files.DefaultRun

/-! # Kernel walks for PID 1's saved context

`Kept k u`: PID 1's saved context is kept (`Pid1Kept`, which includes the parked clause: a parked
context is the old one, or `entry.complete v` of a carried entry), and PID 1 is not newly selected.
The walks below show it for an instruction attempt, the fatal exit queue, a default-action trap
and default signal delivery. They follow `Files/FatalStep.lean`, `Files/DefaultDelivery.lean` and
`ChildKept`, which frame other parts of the kernel across the same code. -/

namespace ProvableZdr.Gate.Proof.Coverage
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- PID 1's saved context is kept and PID 1 is not newly selected. -/
structure Kept (k u : KernelData) : Prop where
  saved : Pid1Kept k u
  selected : u.current = some pid1 → k.current = some pid1

/-- Discharge `PhaseKept t.phase (f t).phase` for an update that keeps the phase or moves to one
that saves no user context. -/
local macro "phase_kept" : tactic => `(tactic|
  first | exact PhaseKept.refl _ | exact True.intro | trivial)

namespace Kept

theorem refl (k : KernelData) : Kept k k := ⟨.refl k, id⟩

theorem trans {a b c : KernelData} (ab : Kept a b) (bc : Kept b c) : Kept a c :=
  ⟨ab.saved.trans bc.saved, fun chosen => ab.selected (bc.selected chosen)⟩

/-- A change outside the task table and the selected task. -/
theorem same {k u : KernelData} (tasks : u.tasks = k.tasks) (current : u.current = k.current) :
    Kept k u :=
  ⟨.of_tasks tasks, fun chosen => current ▸ chosen⟩

theorem modifyTask (k : KernelData) (tid : Tid) (f : Task → Task)
    (keeps : ∀ t, PhaseKept t.phase (f t).phase) : Kept k (k.modifyTask tid f) :=
  ⟨Pid1Kept.modifyTask k tid f keeps, id⟩

theorem setTask_here {k : KernelData} {tid : Tid} {old : Task} (new : Task)
    (found : k.task? tid = some old) (keeps : PhaseKept old.phase new.phase) :
    Kept k (k.setTask tid new) :=
  ⟨Pid1Kept.setTask k tid new (fun eq => ⟨old, eq ▸ found, keeps⟩), id⟩

theorem modifyProcess (k : KernelData) (id : ProcessId) (f : Process → Process) :
    Kept k (k.modifyProcess id f) := same rfl rfl

theorem backing (k : KernelData) (b : BackingStore) : Kept k {k with backing := b} := same rfl rfl

/-- Select another task, or none. -/
theorem current (k : KernelData) (c : Option Tid) (quiet : c = some pid1 → k.current = some pid1) :
    Kept k {k with current := c} :=
  ⟨.of_tasks rfl, quiet⟩

theorem modifySpace (k : KernelData) (id : AddressSpaceId) (f : AddressSpace → AddressSpace) :
    Kept k (k.modifySpace id f) := same rfl rfl

theorem cow_page (k : KernelData) (sid : AddressSpaceId) (page : Nat) :
    Kept k ((k.copyFilePage sid page).getD k) := by
  cases h : k.copyFilePage sid page with
  | none => exact .refl k
  | some next =>
    unfold KernelData.copyFilePage at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨sp, _, ⟨mapping, b⟩, _, eq⟩ := h
    cases eq
    exact (backing k b).trans (modifySpace _ _ _)

theorem cow_pages (k : KernelData) (sid : AddressSpaceId) (address count : Nat) :
    Kept k (k.copyFilePages sid address count) := by
  have go (page pages : Nat) (base : KernelData) :
      Kept base (KernelData.copyFilePages.go sid base page pages) := by
    induction pages generalizing page base with
    | zero => exact .refl _
    | succ _ ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | exact Kept.refl _ | exact (cow_page _ _ _).trans (ih _ _) | split
  unfold KernelData.copyFilePages
  split <;> first | exact Kept.refl _ | apply go

theorem copy {k next : KernelData} {addr bytes} (ok : k.copyToUser addr bytes = some next) :
    Kept k next := by
  unfold KernelData.copyToUser at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  obtain ⟨task, _, space, _, b, _, rfl⟩ := ok
  exact (cow_pages k task.space addr bytes.length).trans (backing _ b)

/-! ## An instruction attempt -/

theorem generated {k u : KernelData} (frame : Files.GeneratedExternal k u) : Kept k u := by
  obtain ⟨b, change⟩ := frame.changes
  rcases change with rfl | ⟨tid, t, trap, _, found, _, rfl⟩
  · exact backing k b
  · exact (backing k b).trans (setTask_here _ found (by phase_kept))

private theorem allocated (k : KernelData) (count : Nat) : Kept k (k.allocateZeroed count).2 :=
  same rfl rfl

private theorem repaired {k u : KernelData} {tid trap}
    (ran : Attempt.repairWrite? k tid trap = some u) : Kept k u := by
  unfold Attempt.repairWrite? at ran
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
  obtain ⟨_, _, t, _, m, _, _, _, after, copied, rfl⟩ := ran
  have kept := cow_page k t.space (trap.cr2.toNat / BackingStore.pageSize)
  rw [copied, Option.getD_some] at kept
  exact kept.trans (modifyTask _ _ _ (fun _ => by phase_kept))

private theorem grown {k u : KernelData} {tid trap fails}
    (ran : Attempt.growStack? k tid trap fails = some u) : Kept k u := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := growStack?_eq_some ran
  refine Kept.trans ?_ (modifyTask _ _ _ (fun _ => by phase_kept))
  unfold StackGrowth.grow
  split
  · exact .refl _
  · refine Kept.trans ?_ (modifySpace _ _ _)
    unfold KernelData.mapFreshPages
    exact (allocated k _).trans (modifySpace _ _ _)

/-- The whole attempt: the generated step, each copy-on-write repair and each stack growth. -/
theorem attempt (platform : Files.GeneratedPlatformFrame) {s u : KernelState} {tid}
    (i : StepInputs) (task : KernelData.UserExecution s.external tid)
    (found : (Attempt.run P s task i = .completed u) ∨ (Attempt.run P s task i = .syscall u) ∨
      (∃ trap, Attempt.run P s task i = .trap trap u)) : Kept s.external u.external :=
  Files.attempt_relation Kept Kept.trans
    (fun s u tsc fault step => generated (platform s u tsc fault step)) repaired grown i task found

/-! ## The fatal exit queue -/

private theorem process_loop {initial : KernelData} {α : Type}
    (items : List α) (start : BitVec 64 × KernelData)
    (body : α → BitVec 64 × KernelData → Id (ForInStep (BitVec 64 × KernelData)))
    (init : Kept initial start.2)
    (each : ∀ x p, Kept initial p.2 →
      match body x p with
      | .done k | .yield k => Kept initial k.2) :
    Kept initial (forIn items start body).2 := by
  induction items generalizing start with
  | nil => exact init
  | cons x xs ih =>
    rw [List.forIn_cons]
    have next := each x start init
    cases tag : body x start with
    | done v => rw [tag] at next; exact next
    | yield v => rw [tag] at next; exact ih _ next

theorem retarget (k : KernelData) (tid t mask) : Kept k (k.retargetSignals tid t mask) := by
  unfold KernelData.retargetSignals
  dsimp only [Id.run, bind, pure]
  split
  · exact .refl _
  · apply process_loop
    · exact .refl _
    · intro x p kept
      obtain ⟨id, other⟩ := x
      obtain ⟨bits, kernel⟩ := p
      dsimp only
      by_cases noBits : (bits == 0) = true <;>
        simp only [noBits, ite_true, ite_false, Bool.false_eq_true] <;>
        first | exact kept |
        (by_cases wakes : (other.exitWork.isNone && bits &&& ~~~other.blockedSignals != 0) = true <;>
          simp only [wakes, ite_true, ite_false, Bool.false_eq_true] <;>
          first | exact kept | exact kept.trans (modifyTask _ _ _ (fun _ => by phase_kept)))

theorem begin_thread (k : KernelData) (tid t status pf) :
    Kept k (Syscalls.Exit.beginThread k tid t status pf) := by
  unfold Syscalls.Exit.beginThread
  dsimp only [Id.run, bind, pure]
  split
  · exact .refl _
  · have first := retarget k tid t (~~~t.blockedSignals)
    repeat' first
      | exact first.trans (modifyTask _ _ _ (fun _ => by phase_kept))
      | exact (first.trans (modifyTask _ _ _ (fun _ => by phase_kept))).trans (modifyProcess _ _ _)
      | split

private theorem group_threads (k : KernelData) (threads : List (Tid × Task)) (status : ExitStatus) :
    Kept k (threads.foldl (fun k (id, task) => Exit.beginThread k id task status false) k) := by
  induction threads generalizing k with
  | nil => exact .refl _
  | cons p tail ih => exact (begin_thread k p.1 p.2 status false).trans (ih _)

theorem commit_group {ctx last : Context} {pid status members}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx =
      .ok (members, last)) :
    members = ctx.kernel.threadsInOrder pid ∧ Kept ctx.kernel last.kernel := by
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases chosen : ctx.kernel.process? pid with
  | none => rw [chosen] at ran; contradiction
  | some group =>
    rw [chosen] at ran
    cases ran
    refine ⟨rfl, ?_⟩
    refine Kept.trans ?_ (group_threads _ _ _)
    exact same rfl rfl

private theorem retarget_count (k : KernelData) (tid task mask) :
    (k.retargetSignals tid task mask).tasks.size = k.tasks.size := by
  have loop {α : Type} (xs : List α) (p : BitVec 64 × KernelData)
      (f : α → BitVec 64 × KernelData → Id (ForInStep (BitVec 64 × KernelData)))
      (each : ∀ x v, match f x v with
        | .done w | .yield w => w.2.tasks.size = v.2.tasks.size) :
      (forIn xs p f).2.tasks.size = p.2.tasks.size := by
    induction xs generalizing p with
    | nil => rfl
    | cons x xs ih =>
      rw [List.forIn_cons]
      have kept := each x p
      cases eq : f x p with
      | done v => rw [eq] at kept; exact kept
      | yield v => rw [eq] at kept; exact (ih v).trans kept
  unfold KernelData.retargetSignals
  dsimp only [Id.run, bind, pure]
  split
  · rfl
  · apply loop
    rintro ⟨id, other⟩ ⟨bits, kernel⟩
    dsimp only
    by_cases noBits : (bits == 0) = true <;>
      simp only [noBits, ite_true, ite_false, Bool.false_eq_true] <;>
      first | rfl |
        (by_cases wakes : (other.exitWork.isNone && bits &&& ~~~other.blockedSignals != 0) = true <;>
          simp only [wakes, ite_true, ite_false, Bool.false_eq_true] <;>
          first | rfl | exact Std.TreeMap.size_modify)

private theorem begin_count (k : KernelData) (tid task status pf) :
    (Exit.beginThread k tid task status pf).tasks.size = k.tasks.size := by
  unfold Exit.beginThread
  dsimp only [Id.run, bind, pure]
  split
  · rfl
  · have first := retarget_count k tid task (~~~task.blockedSignals)
    repeat' first | exact Eq.trans Std.TreeMap.size_modify first | split

private theorem commit_count {ctx last : Context} {pid status members}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx =
      .ok (members, last)) : last.kernel.tasks.size = ctx.kernel.tasks.size := by
  have fold (k : KernelData) (threads : List (Tid × Task)) (status) :
      (threads.foldl (fun k (id, t) => Exit.beginThread k id t status false) k).tasks.size =
        k.tasks.size := by
    induction threads generalizing k with
    | nil => rfl
    | cons p tail ih => exact (ih _).trans (begin_count _ _ _ _ _)
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases p : ctx.kernel.process? pid with
  | none => rw [p] at ran; contradiction
  | some g => rw [p] at ran; cases ran; apply fold

private theorem fewer_threads {k : KernelData} {pid peer t}
    (found : k.task? peer = some t) (other : t.process ≠ pid) :
    (k.threadsInOrder pid).length < k.tasks.size := by
  have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
  unfold KernelData.threadsInOrder
  rw [List.length_mergeSort, ← Std.TreeMap.length_toList]
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨(peer, t), mem, by simp [other]⟩

/-- With a task of another process present, a fatal signal only queues the group's exit. -/
theorem fatal_with_peer {ctx last : Context} {pid peer t status value}
    (found : ctx.kernel.task? peer = some t) (other : t.process ≠ pid)
    (ran : (Exit.fatal pid status).run ctx = .ok (value, last)) :
    Kept ctx.kernel last.kernel := by
  unfold Exit.fatal at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  rw [Files.check_init_exit_eq] at ran
  cases allowed : pid.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error err => rw [allowed] at ran; contradiction
  | ok x =>
    cases x
    simp only [allowed, liftRequire, StateT.run_pure, pure_bind] at ran
    cases commit : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx with
    | error err => rw [commit] at ran; contradiction
    | ok pair =>
      obtain ⟨members, mid⟩ := pair
      have ⟨listed, frame⟩ := commit_group commit
      have less := fewer_threads found other
      have noFast : (members.length == mid.kernel.tasks.size) = false := by
        rw [listed, commit_count commit]; exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt less)
      rw [commit] at ran
      dsimp only [bind, Except.bind] at ran
      simp only [noFast, Bool.false_and, Bool.false_eq_true, ite_false] at ran
      cases ran
      first
        | exact frame.trans (same rfl rfl)
        | exact frame.trans (Kept.current _ _ (fun none => nomatch none))

theorem fatal_with_init {ctx last : Context} {pid status value}
    (root : ctx.kernel.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ t, ctx.kernel.task? pid1 = some t ∧ t.process = .namespaceInit)
    (ran : (Exit.fatal pid status).run ctx = .ok (value, last)) :
    Kept ctx.kernel last.kernel := by
  by_cases same : pid = .namespaceInit
  · subst pid
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
    rw [Files.check_init_exit_eq] at ran
    simp only [root] at ran
    contradiction
  · obtain ⟨task, found, process⟩ := init
    exact fatal_with_peer found (fun eq => same (eq.symm.trans process)) ran

theorem fatal_delivery {s u : KernelState} {pid status es emitted forced}
    (root : s.external.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ t, s.external.task? pid1 = some t ∧ t.process = .namespaceInit)
    (step : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es forced =
      .next u emitted) : Kept s.external u.external := by
  let k := if forced then s.external.clearUnkillable pid else s.external
  have facts : Kept s.external k ∧ k.hostFacts = s.external.hostFacts ∧
      k.tasks = s.external.tasks := by
    unfold k KernelData.clearUnkillable
    repeat' first
      | exact ⟨Kept.same rfl rfl, rfl, rfl⟩
      | split
  have root' : k.hostFacts.nestedPidNamespace = .known false := by rw [facts.2.1]; exact root
  have init' : ∃ t, k.task? pid1 = some t ∧ t.process = .namespaceInit := by
    simpa only [KernelData.task?, facts.2.2] using init
  rw [Files.fatal_delivery_eq] at step
  change (match runOutcome k [] (Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u emitted at step
  cases result : runOutcome k [] (Exit.fatal pid status) with
  | error stop => rw [result] at step; cases stop <;> contradiction
  | ok r =>
    rw [result] at step
    cases step
    unfold runOutcome at result
    dsimp only [bind, Except.bind] at result
    split at result <;> try contradiction
    rename_i pair executed
    obtain ⟨value, last⟩ := pair
    split at result <;> try contradiction
    cases result
    exact facts.1.trans (fatal_with_init root' init' executed)

theorem trapped_default {s u : KernelState} {p t trap failing events}
    (ref : KernelData.TaskAt s.external t)
    (root : s.external.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ task, s.external.task? pid1 = some task ∧ task.process = .namespaceInit)
    (defaulted : ∀ proc, s.external.process? ref.task.process = some proc →
      ∀ signal, Engine.forcedHandler proc ref.task signal = none)
    (step : Engine.trapped p s ref trap failing = .next u events) :
    Kept s.external u.external := by
  unfold Engine.trapped at step
  dsimp only [Id.run, bind, pure] at step
  split at step <;> try contradiction
  rename_i proc present
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i signal chosen
  rw [defaulted proc present signal] at step
  exact fatal_delivery root init step

/-! ## Default signal delivery -/

private theorem finish {s u : KernelState} {es out interrupted}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) s es interrupted =
      .next u out) : Kept s.external u.external := by
  rw [Files.finish_signal_eq] at ran
  cases interrupted with
  | none => cases ran; exact .refl _
  | some v => obtain ⟨_, _⟩ := v; cases ran; exact .refl _

private theorem finish_wake {s u : KernelState} {t es out interrupted}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := if (s.external.task? t).any (·.sharedSignalWake) then
        s.external.modifyTask t fun task => {task with sharedSignalWake := false} else s.external}
      es interrupted = .next u out) : Kept s.external u.external := by
  split at ran
  · exact (modifyTask _ _ _ (fun _ => by phase_kept)).trans (finish ran)
  · exact finish ran

private theorem dequeue {k : KernelData} {tid t info} (found : k.task? tid = some t) :
    Kept k (Files.dequeueSignal k tid t info) := by
  unfold Files.dequeueSignal
  split
  · exact (setTask_here _ found (by phase_kept)).trans
      (modifyTask _ _ _ (fun _ => by phase_kept))
  · exact (modifyProcess _ _ _).trans (modifyTask _ _ _ (fun _ => by phase_kept))

theorem delivery_up_to {p : Machine.Platform} (fuel : Nat) {s u : KernelState} {t es out intr growth}
    (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignalsUpTo p fuel s t es intr growth = .next u out) :
    Kept s.external u.external := by
  induction fuel generalizing s with
  | zero =>
    rw [Engine.deliverSignalsUpTo] at ran
    exact finish_wake ran
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran <;> try exact finish_wake ran
    rename_i task isTask
    split at ran <;> try exact finish_wake ran
    rename_i info selected
    split at ran <;> try contradiction
    rename_i proc isProc
    let k := Files.dequeueSignal s.external t task info
    obtain ⟨_, next⟩ := Files.dequeue_signal_frame (info := info) ready isTask
    have prior : Kept s.external k := dequeue isTask
    have retry (later : Engine.deliverSignalsUpTo p fuel {s with external := k} t es intr growth =
        .next u out) := prior.trans (ih next later)
    split at ran
    · exact retry ran
    · rename_i notIgnored
      have isDefault : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases ready.actions _ _ isProc _ with default | ignored
        · exact default
        · simp [Signal.Action.ignores, ignored] at notIgnored
      simp only [isDefault, bne_self_eq_false, Bool.false_eq_true, ite_false] at ran
      change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) =
        Step.Result.next u out at ran
      by_cases protected_ : (k.unkillable task.process && !Signal.unblockable info.number) = true
      · rw [ite_eq_left protected_] at ran
        exact retry ran
      · rw [ite_eq_right protected_] at ran
        cases act : Signal.defaultAction info.number <;> rw [act] at ran <;> try contradiction
        exact prior.trans (fatal_delivery (s := {s with external := k}) next.root
          (Option.map_eq_some_iff.mp next.init) ran)

theorem user_return {s u : KernelState} {tid : Tid} {es out}
    (step : Rseq.onUserReturn tid (.next s es) = .next u out) :
    Kept s.external u.external := by
  simp only [Rseq.onUserReturn] at step
  cases ran : Rseq.refreshIfNotified s.external tid with
  | error stop => rw [ran] at step; cases stop <;> contradiction
  | ok k =>
    rw [ran] at step; cases step
    unfold Rseq.refreshIfNotified at ran
    split at ran
    · exact Files.refresh_relation Kept Kept.refl Kept.trans copy
        (fun _ _ => modifyTask _ _ _ (fun _ => by phase_kept))
        (fun _ _ => modifyTask _ _ _ (fun _ => by phase_kept)) ran
    · cases ran; exact .refl _

private theorem with_refresh {s u : KernelState} {tid out} {result : Step.Result}
    (run : Rseq.onUserReturn tid result = .next u out)
    (preserve : ∀ {v es}, result = .next v es → Kept s.external v.external) :
    Kept s.external u.external := by
  cases result with
  | next v es => exact (preserve rfl).trans (user_return run)
  | _ => cases run

/-- Signal delivery with default or ignored dispositions and a live init. -/
theorem default_delivery {p : Machine.Platform} {s u : KernelState} {t es out intr growth}
    (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignals p s t es intr growth = .next u out) :
    Kept s.external u.external := by
  unfold Engine.deliverSignals at ran
  apply with_refresh ran
  intro v emitted dispatch
  split at dispatch
  · split at dispatch <;> first | exact delivery_up_to _ ready dispatch | exact finish dispatch
  · exact finish dispatch

/-! ## The processor across default delivery

With default or ignored dispositions no handler is entered, so a delivery pass that settles no
interrupted call leaves the program counter and the flags as they were. -/

theorem fatal_cpu {s u : KernelState} {pid status es emitted forced}
    (step : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es forced =
      .next u emitted) : u.RIP = s.RIP ∧ u.RFLAGS = s.RFLAGS := by
  let k := if forced then s.external.clearUnkillable pid else s.external
  rw [Files.fatal_delivery_eq] at step
  change (match runOutcome k [] (Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u emitted at step
  cases result : runOutcome k [] (Exit.fatal pid status) with
  | error stop => rw [result] at step; cases stop <;> contradiction
  | ok r =>
    rw [result] at step
    cases step
    exact ⟨rfl, rfl⟩

private theorem finish_cpu {s u : KernelState} {es out}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) s es none =
      .next u out) : u.RIP = s.RIP ∧ u.RFLAGS = s.RFLAGS := by
  rw [Files.finish_signal_eq] at ran
  cases ran
  exact ⟨rfl, rfl⟩

private theorem finish_wake_cpu {s u : KernelState} {t es out}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := if (s.external.task? t).any (·.sharedSignalWake) then
        s.external.modifyTask t fun task => {task with sharedSignalWake := false} else s.external}
      es none = .next u out) : u.RIP = s.RIP ∧ u.RFLAGS = s.RFLAGS := by
  have same := finish_cpu ran
  exact same

theorem delivery_up_to_cpu {p : Machine.Platform} (fuel : Nat) {s u : KernelState} {t es out growth}
    (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignalsUpTo p fuel s t es none growth = .next u out) :
    u.RIP = s.RIP ∧ u.RFLAGS = s.RFLAGS := by
  induction fuel generalizing s with
  | zero =>
    rw [Engine.deliverSignalsUpTo] at ran
    exact finish_wake_cpu ran
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran <;> try exact finish_wake_cpu ran
    rename_i task isTask
    split at ran <;> try exact finish_wake_cpu ran
    rename_i info selected
    split at ran <;> try contradiction
    rename_i proc isProc
    let k := Files.dequeueSignal s.external t task info
    obtain ⟨_, next⟩ := Files.dequeue_signal_frame (info := info) ready isTask
    have retry (later : Engine.deliverSignalsUpTo p fuel {s with external := k} t es none growth =
        .next u out) : u.RIP = s.RIP ∧ u.RFLAGS = s.RFLAGS := by
      have same := ih (s := {s with external := k}) next later
      exact same
    split at ran
    · exact retry ran
    · rename_i notIgnored
      have isDefault : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases ready.actions _ _ isProc _ with default | ignored
        · exact default
        · simp [Signal.Action.ignores, ignored] at notIgnored
      simp only [isDefault, bne_self_eq_false, Bool.false_eq_true, ite_false] at ran
      change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) =
        Step.Result.next u out at ran
      by_cases protected_ : (k.unkillable task.process && !Signal.unblockable info.number) = true
      · rw [ite_eq_left protected_] at ran
        exact retry ran
      · rw [ite_eq_right protected_] at ran
        cases act : Signal.defaultAction info.number <;> rw [act] at ran <;> try contradiction
        have same := fatal_cpu (s := {s with external := k}) ran
        exact same

/-- Default delivery that settles no interrupted call leaves the program counter and flags. -/
theorem default_delivery_cpu {p : Machine.Platform} {s u : KernelState} {t es out growth}
    (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignals p s t es none growth = .next u out) :
    u.RIP = s.RIP ∧ u.RFLAGS = s.RFLAGS := by
  unfold Engine.deliverSignals at ran
  have inner : ∀ {result : Step.Result}, Rseq.onUserReturn t result = .next u out →
      (∀ {v emitted}, result = .next v emitted → v.RIP = s.RIP ∧ v.RFLAGS = s.RFLAGS) →
      u.RIP = s.RIP ∧ u.RFLAGS = s.RFLAGS := by
    intro result run preserve
    cases result with
    | next v emitted =>
      have base := preserve rfl
      simp only [Rseq.onUserReturn] at run
      split at run
      · rename_i why _
        cases why <;> contradiction
      · cases run
        exact base
    | _ => cases run
  apply inner ran
  intro v emitted dispatch
  split at dispatch
  · split at dispatch <;> first | exact delivery_up_to_cpu _ ready dispatch | exact finish_cpu dispatch
  · exact finish_cpu dispatch

end Kept

end ProvableZdr.Gate.Proof.Coverage
