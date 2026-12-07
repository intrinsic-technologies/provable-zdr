import ProvableZdr.Gate.Proof.Machine.ChildReply
import ProvableZdr.Gate.Proof.MachineProcs
import ProvableZdr.Gate.Proof.Machine.Pid1Settled
import ProvableZdr.Gate.TraceProofs.GeneratedPlatformFrame
import ProvableZdr.Gate.LinuxLemmas.Syscall

/-! # The kernel relation `Pid1Facts` is framed by

`InitSame k u` says `u` shows what `Pid1Facts` reads exactly as `k` does: the host facts and the
namespace reaper, PID 1's signal state and thread-group identity (`initTaskView`), the init
process's shared queue and exit flags (`initGroupView`), the open descriptions and the KVM table.
It also keeps every task's process, so "this task is not in init's thread group" carries along a
traversal.

The traversal is the one of `Machine/ChildKept.lean` (default signal delivery, the fatal exit
queue, the scheduler), for this relation. What differs is that a step may touch a task or a
process only if it is not PID 1's, or if it keeps the view; so each lemma carries that the task
being delivered to, or the process being ended, is a child. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- What `Pid1Facts` reads of PID 1's task. -/
def initTaskView (t : Task) :
    ProcessId × List Seccomp.Bpf.Filter × List Signal.Info × Bool × BitVec 64 :=
  (t.process, t.seccompFilters, t.pendingSignals, t.sharedSignalWake, t.blockedSignals)

/-- What `Pid1Facts` reads of the init process. -/
def initGroupView (p : Process) : List Signal.Info × Option ExitStatus × Option ExitStatus × Bool :=
  (p.sharedPending, p.groupExit, p.leaderExitStatus, p.unkillableCleared)

structure InitSame (k u : KernelData) : Prop where
  host : u.hostFacts = k.hostFacts
  reaper : u.namespaceReaper = k.namespaceReaper
  task : (u.task? pid1).map initTaskView = (k.task? pid1).map initTaskView
  group : (u.process? .namespaceInit).map initGroupView =
    (k.process? .namespaceInit).map initGroupView
  files : u.openFiles = k.openFiles
  kvm : u.drivers.kvm = k.drivers.kvm
  procs : ∀ tid, (u.task? tid).map Task.process = (k.task? tid).map Task.process
  settled : ∀ old new, k.task? pid1 = some old → u.task? pid1 = some new →
    Pid1Settled old → Pid1Settled new

private theorem idle_same {k u : KernelData} (same : u.task? pid1 = k.task? pid1) :
    ∀ old new, k.task? pid1 = some old → u.task? pid1 = some new →
      Pid1Settled old → Pid1Settled new := by
  intro old new a b h
  rw [same, a] at b
  cases b
  exact h

private theorem processId_eq_of_compare {a b : ProcessId} (eq : compare a b = .eq) : a = b := by
  cases a with | mk a =>
    cases b with | mk b =>
      simp only [Ord.compare, instOrdProcessId.ord, Ordering.then_eq] at eq
      exact congrArg ProcessId.mk (Std.LawfulEqCmp.eq_of_compare (cmp := compare) eq)

namespace InitSame

theorem refl (k : KernelData) : InitSame k k :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, idle_same rfl⟩

theorem trans {a b c : KernelData} (ab : InitSame a b) (bc : InitSame b c) : InitSame a c := by
  refine ⟨bc.host.trans ab.host, bc.reaper.trans ab.reaper, bc.task.trans ab.task,
    bc.group.trans ab.group, bc.files.trans ab.files, bc.kvm.trans ab.kvm,
    fun tid => (bc.procs tid).trans (ab.procs tid), ?_⟩
  intro old new first last h
  have view := ab.task
  rw [first] at view
  cases mid : b.task? pid1 with
  | none => rw [mid] at view; cases view
  | some m => exact bc.settled m new mid last (ab.settled old m first mid h)

/-- A change outside every table the relation reads. -/
theorem same {k u : KernelData} (tasks : u.tasks = k.tasks := by rfl)
    (processes : u.processes = k.processes := by rfl) (host : u.hostFacts = k.hostFacts := by rfl)
    (reaper : u.namespaceReaper = k.namespaceReaper := by rfl)
    (files : u.openFiles = k.openFiles := by rfl) (kvm : u.drivers.kvm = k.drivers.kvm := by rfl) :
    InitSame k u :=
  ⟨host, reaper, by simp only [KernelData.task?, tasks], by simp only [KernelData.process?, processes],
    files, kvm, fun _ => by simp only [KernelData.task?, tasks],
    idle_same (by simp only [KernelData.task?, tasks])⟩

/-- A task other than PID 1 is replaced by one of the same process. -/
theorem setTask_other (k : KernelData) {tid : Tid} (other : tid ≠ pid1) (task : Task)
    (proc : (k.task? tid).map Task.process = some task.process) :
    InitSame k (k.setTask tid task) := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, ?_, idle_same (by rw [task?_setTask, if_neg other])⟩
  · rw [task?_setTask, if_neg other]
  · intro x
    rw [task?_setTask]
    split
    · subst x; exact proc.symm
    · rfl

/-- Replace a task of the successor by one with the view the source's task had. -/
theorem setTask {k u : KernelData} {tid : Tid} {old : Task} (prior : InitSame k u) (new : Task)
    (found : k.task? tid = some old) (view : initTaskView new = initTaskView old)
    (idles : Pid1Settled old → Pid1Settled new) :
    InitSame k (u.setTask tid new) := by
  have proc : new.process = old.process := congrArg Prod.fst view
  refine ⟨prior.host, prior.reaper, ?_, prior.group, prior.files, prior.kvm, ?_, ?_⟩
  rotate_left 2
  · intro o n a b h
    rw [task?_setTask] at b
    split at b
    · rename_i same
      subst same
      cases b
      cases Option.some.inj (found.symm.trans a)
      exact idles h
    · exact prior.settled o n a b h
  · rw [task?_setTask]
    split
    · rename_i same
      subst same
      rw [found]
      exact congrArg some view
    · exact prior.task
  · intro x
    rw [task?_setTask]
    split
    · subst x; rw [found]; exact congrArg some proc
    · exact prior.procs x

/-- A task update that keeps the view. -/
theorem modifyTask (k : KernelData) (tid : Tid) (f : Task → Task)
    (keeps : ∀ t, initTaskView (f t) = initTaskView t)
    (idles : ∀ t, Pid1Settled t → Pid1Settled (f t)) :
    InitSame k (k.modifyTask tid f) := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, ?_, ?_⟩
  rotate_left 2
  · intro o n a b h
    rw [task?_modifyTask] at b
    split at b
    · rename_i same
      subst same
      rw [a] at b
      cases b
      exact idles o h
    · cases Option.some.inj (a.symm.trans b)
      exact h
  · rw [task?_modifyTask]
    split
    · rename_i same
      subst same
      cases k.task? pid1 with
      | none => rfl
      | some t => exact congrArg some (keeps t)
    · rfl
  · intro x
    rw [task?_modifyTask]
    split
    · rename_i same
      subst same
      cases k.task? tid with
      | none => rfl
      | some t => exact congrArg some (congrArg Prod.fst (keeps t))
    · rfl

/-- An update of a task other than PID 1 that keeps its process. -/
theorem modifyTask_other (k : KernelData) {tid : Tid} (other : tid ≠ pid1) (f : Task → Task)
    (proc : ∀ t, (f t).process = t.process) : InitSame k (k.modifyTask tid f) := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, ?_, idle_same (by rw [task?_modifyTask, if_neg other])⟩
  · rw [task?_modifyTask, if_neg other]
  · intro x
    rw [task?_modifyTask]
    split
    · rename_i same
      subst same
      cases k.task? tid with
      | none => rfl
      | some t => exact congrArg some (proc t)
    · rfl

/-- An update of a process other than init. -/
theorem modifyProcess_other (k : KernelData) {pid : ProcessId} (other : pid ≠ .namespaceInit)
    (f : Process → Process) : InitSame k (k.modifyProcess pid f) := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, fun _ => rfl, idle_same rfl⟩
  have lookup : (k.modifyProcess pid f).process? .namespaceInit = k.process? .namespaceInit := by
    simp only [KernelData.modifyProcess, KernelData.process?, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_modify]
    have ne : compare pid ProcessId.namespaceInit ≠ .eq :=
      fun eq => other (processId_eq_of_compare eq)
    simp [ne]
  rw [lookup]

/-- An update of a process that keeps the view. -/
theorem modifyProcess (k : KernelData) (pid : ProcessId) (f : Process → Process)
    (keeps : ∀ p, initGroupView (f p) = initGroupView p) : InitSame k (k.modifyProcess pid f) := by
  by_cases other : pid = .namespaceInit
  · subst other
    refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, fun _ => rfl, idle_same rfl⟩
    have lookup : (k.modifyProcess .namespaceInit f).process? .namespaceInit =
        (k.process? .namespaceInit).map f := by
      simp only [KernelData.modifyProcess, KernelData.process?, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_modify]
      simp [Std.ReflCmp.compare_self]
    rw [lookup]
    cases k.process? .namespaceInit with
    | none => rfl
    | some p => exact congrArg some (keeps p)
  · exact modifyProcess_other k other f

theorem current (k : KernelData) (c : Option Tid) : InitSame k {k with current := c} := same

theorem backing (k : KernelData) (b : BackingStore) : InitSame k {k with backing := b} := same

theorem modifySpace (k : KernelData) (id : AddressSpaceId) (f : AddressSpace → AddressSpace) :
    InitSame k (k.modifySpace id f) := same

theorem cow_page (k : KernelData) (sid : AddressSpaceId) (page : Nat) :
    InitSame k ((k.copyFilePage sid page).getD k) := by
  cases h : k.copyFilePage sid page with
  | none => exact .refl k
  | some next =>
    unfold KernelData.copyFilePage at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨sp, _, ⟨mapping, b⟩, _, eq⟩ := h
    cases eq
    exact (backing k b).trans (modifySpace _ _ _)

theorem cow_pages (k : KernelData) (sid : AddressSpaceId) (address count : Nat) :
    InitSame k (k.copyFilePages sid address count) := by
  have go (page pages : Nat) (base : KernelData) :
      InitSame base (KernelData.copyFilePages.go sid base page pages) := by
    induction pages generalizing page base with
    | zero => exact .refl _
    | succ _ ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | exact InitSame.refl _ | exact (cow_page _ _ _).trans (ih _ _) | split
  unfold KernelData.copyFilePages
  split <;> first | exact InitSame.refl _ | apply go

/-- A copy to user memory: copy-on-write of the pages it reaches, then the bytes. -/
theorem copy {k next : KernelData} {addr bytes} (ok : k.copyToUser addr bytes = some next) :
    InitSame k next := by
  unfold KernelData.copyToUser at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  obtain ⟨task, _, space, _, b, _, rfl⟩ := ok
  exact (cow_pages k task.space addr bytes.length).trans (backing _ b)

/-! ## The three facts -/

theorem quiet {k u : KernelData} (same : InitSame k u) (old : Cleanup.Pid1SignalsQuiet k) :
    Cleanup.Pid1SignalsQuiet u := by
  constructor
  · intro t found
    have view := same.task
    rw [found] at view
    cases was : k.task? pid1 with
    | none => rw [was] at view; cases view
    | some t0 =>
      rw [was] at view
      have eq : initTaskView t = initTaskView t0 := Option.some.inj view
      obtain ⟨pending, wake, blocked⟩ := old.task t0 was
      simp only [initTaskView, Prod.mk.injEq] at eq
      obtain ⟨_, _, e4, e5, e6⟩ := eq
      exact ⟨e4.trans pending, e5.trans wake, e6.trans blocked⟩
  · intro p found
    have view := same.group
    change u.process? .namespaceInit = some p at found
    rw [found] at view
    cases was : k.process? .namespaceInit with
    | none => rw [was] at view; cases view
    | some p0 =>
      rw [was] at view
      have eq : initGroupView p = initGroupView p0 := Option.some.inj view
      simp only [initGroupView, Prod.mk.injEq] at eq
      exact eq.1.trans (old.group p0 was)

/-- PID 1's task stays settled. -/
theorem phase {k u : KernelData} (same : InitSame k u)
    (calm : ∀ t, k.task? pid1 = some t → Pid1Settled t) :
    ∀ t, u.task? pid1 = some t → Pid1Settled t := by
  intro t found
  have view := same.task
  rw [found] at view
  cases was : k.task? pid1 with
  | none => rw [was] at view; cases view
  | some t0 => exact same.settled t0 t was found (calm t0 was)

theorem process {k u : KernelData} (same : InitSame k u) (old : Pid1ProcessFacts k)
    (calm : ∀ t, k.task? pid1 = some t → Pid1Settled t) :
    Pid1ProcessFacts u := by
  obtain ⟨t0, found, proc, work, filters⟩ := old.task
  obtain ⟨p0, present, alive, leader, keeps⟩ := old.group
  refine ⟨by rw [same.host]; exact old.rootNamespace, same.reaper.trans old.reaper, ?_, ?_⟩
  · have view := same.task
    rw [found] at view
    cases now : u.task? pid1 with
    | none => rw [now] at view; cases view
    | some t =>
      rw [now] at view
      have eq : initTaskView t = initTaskView t0 := Option.some.inj view
      simp only [initTaskView, Prod.mk.injEq] at eq
      obtain ⟨e1, e3, _⟩ := eq
      exact ⟨t, rfl, e1.trans proc, (same.settled t0 t found now (calm t0 found)).idle,
        e3.trans filters⟩
  · have view := same.group
    rw [present] at view
    cases now : u.process? .namespaceInit with
    | none => rw [now] at view; cases view
    | some p =>
      rw [now] at view
      have eq : initGroupView p = initGroupView p0 := Option.some.inj view
      simp only [initGroupView, Prod.mk.injEq] at eq
      obtain ⟨_, e2, e3, e4⟩ := eq
      exact ⟨p, rfl, e2.trans alive, e3.trans leader, e4.trans keeps⟩

theorem noKvm {k u : KernelData} (same : InitSame k u) (old : LinuxUserProofs.VM.NoKvm k) :
    LinuxUserProofs.VM.NoKvm u :=
  ⟨by rw [same.files]; exact old.files, by rw [same.kvm]; exact old.vms⟩

end InitSame

/-- The content of `Pid1Facts`, on a kernel. -/
structure InitFacts (k : KernelData) : Prop where
  quiet : Cleanup.Pid1SignalsQuiet k
  process : Pid1ProcessFacts k
  noKvm : LinuxUserProofs.VM.NoKvm k
  settled : ∀ t, k.task? pid1 = some t → Pid1Settled t

namespace InitSame

theorem facts {k u : KernelData} (same : InitSame k u) (old : InitFacts k) : InitFacts u :=
  ⟨same.quiet old.quiet, same.process old.process old.settled, same.noKvm old.noKvm,
    same.phase old.settled⟩

end InitSame

/-! ## The fatal exit queue of a child process -/

namespace InitSame

expose_eqn LinuxUser.Signal.Pending LinuxUser.KernelData.threadsFrom as threads_from_eq

/-- A listed thread of `pid` is a task of the kernel in that process. -/
theorem threadsInOrder_mem {k : KernelData} {pid : ProcessId} {x : Tid × Task}
    (mem : x ∈ k.threadsInOrder pid) : k.task? x.1 = some x.2 ∧ x.2.process = pid := by
  unfold KernelData.threadsInOrder at mem
  have listed := (List.mergeSort_perm _ _).mem_iff.mp mem
  obtain ⟨present, same⟩ := List.mem_filter.mp listed
  exact ⟨Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp present, by simpa using same⟩

/-- PID 1 is no listed thread of a process other than init. -/
theorem thread_ne_init {k : KernelData} {pid : ProcessId} {x : Tid × Task}
    (init : ∀ t, k.task? pid1 = some t → t.process = .namespaceInit)
    (child : pid ≠ .namespaceInit) (mem : x ∈ k.threadsInOrder pid) : x.1 ≠ pid1 := by
  obtain ⟨found, proc⟩ := threadsInOrder_mem mem
  intro eq
  rw [eq] at found
  exact child (proc.symm.trans (init _ found))

/-- The fact a traversal carries: PID 1's task is in init's thread group. -/
theorem init_of {k u : KernelData} (same : InitSame k u)
    (init : ∀ t, k.task? pid1 = some t → t.process = .namespaceInit) :
    ∀ t, u.task? pid1 = some t → t.process = .namespaceInit := by
  intro t found
  have view := same.procs pid1
  rw [found] at view
  cases was : k.task? pid1 with
  | none => rw [was] at view; cases view
  | some t0 =>
    rw [was] at view
    exact (Option.some.inj view).trans (init t0 was)

private theorem loop_mem {initial : KernelData} {α : Type}
    (items : List α) (start : BitVec 64 × KernelData)
    (body : α → BitVec 64 × KernelData → Id (ForInStep (BitVec 64 × KernelData)))
    (init : InitSame initial start.2)
    (each : ∀ x ∈ items, ∀ p, InitSame initial p.2 →
      match body x p with
      | .done k | .yield k => InitSame initial k.2) :
    InitSame initial (forIn items start body).2 := by
  induction items generalizing start with
  | nil => exact init
  | cons x xs ih =>
    rw [List.forIn_cons]
    have next := each x (List.mem_cons_self ..) start init
    cases tag : body x start with
    | done v => rw [tag] at next; exact next
    | yield v =>
      rw [tag] at next
      exact ih _ next (fun y mem => each y (List.mem_cons_of_mem _ mem))

/-- A departing thread of a child process wakes only its own group's threads. -/
theorem retarget (k : KernelData) (tid : Tid) (t : Task) (mask : BitVec 64)
    (init : ∀ t, k.task? pid1 = some t → t.process = .namespaceInit)
    (child : t.process ≠ .namespaceInit) : InitSame k (k.retargetSignals tid t mask) := by
  unfold KernelData.retargetSignals
  dsimp only [Id.run, bind, pure]
  split
  · exact .refl _
  · apply loop_mem
    · exact .refl _
    · intro x mem p kept
      have listed : x ∈ k.threadsInOrder t.process := by
        have inner := List.mem_of_mem_drop mem
        rw [threads_from_eq] at inner
        rcases List.mem_append.mp inner with a | a
        · exact (List.dropWhile_sublist _).subset a
        · exact (List.takeWhile_sublist _).subset a
      have other : x.1 ≠ pid1 := thread_ne_init init child listed
      obtain ⟨id, peer⟩ := x
      obtain ⟨bits, kernel⟩ := p
      dsimp only
      by_cases noBits : (bits == 0) = true <;>
        simp only [noBits, ite_true, ite_false, Bool.false_eq_true] <;>
        first | exact kept |
        (by_cases wakes : (peer.exitWork.isNone && bits &&& ~~~peer.blockedSignals != 0) = true <;>
          simp only [wakes, ite_true, ite_false, Bool.false_eq_true] <;>
          first | exact kept | exact kept.trans (modifyTask_other _ other _ (by intro _; rfl)))

/-- A thread of a child process starts its exit. -/
theorem begin_thread (k : KernelData) {tid : Tid} (t : Task) (status : ExitStatus) (pf : Bool)
    (init : ∀ t, k.task? pid1 = some t → t.process = .namespaceInit)
    (other : tid ≠ pid1) (child : t.process ≠ .namespaceInit) :
    InitSame k (Syscalls.Exit.beginThread k tid t status pf) := by
  unfold Syscalls.Exit.beginThread
  dsimp only [Id.run, bind, pure]
  split
  · exact .refl _
  · have first := retarget k tid t (~~~t.blockedSignals) init child
    repeat' first
      | exact first.trans (modifyTask_other _ other _ (by intro _; rfl))
      | (refine (first.trans (modifyTask_other _ other _ ?_)).trans (modifyProcess_other _ child _)
         intro _; rfl)
      | split

private theorem group_threads (k : KernelData) (threads : List (Tid × Task)) (status : ExitStatus)
    (init : ∀ t, k.task? pid1 = some t → t.process = .namespaceInit)
    (others : ∀ x ∈ threads, x.1 ≠ pid1 ∧ x.2.process ≠ .namespaceInit) :
    InitSame k (threads.foldl (fun k (id, task) => Exit.beginThread k id task status false) k) := by
  induction threads generalizing k with
  | nil => exact .refl _
  | cons p tail ih =>
    obtain ⟨other, child⟩ := others p (List.mem_cons_self ..)
    have first := begin_thread k p.2 status false init other child
    exact first.trans (ih _ (first.init_of init) (fun y mem => others y (List.mem_cons_of_mem _ mem)))

theorem commit_group {ctx last : Context} {pid status members}
    (init : ∀ t, ctx.kernel.task? pid1 = some t → t.process = .namespaceInit)
    (child : pid ≠ .namespaceInit)
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx =
      .ok (members, last)) : InitSame ctx.kernel last.kernel := by
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases chosen : ctx.kernel.process? pid with
  | none => rw [chosen] at ran; contradiction
  | some group =>
    rw [chosen] at ran
    cases ran
    have marked : InitSame ctx.kernel
        (({ ctx.kernel with pendingExecs := ctx.kernel.pendingExecs.filter fun t _ =>
            !(ctx.kernel.task? t).any (·.process == pid) } : KernelData).modifyProcess pid
          fun p => { p with groupExit := some (group.groupExit.getD status) }) :=
      (same : InitSame ctx.kernel _).trans (modifyProcess_other _ child _)
    refine marked.trans (group_threads _ _ _ (marked.init_of init) ?_)
    intro x mem
    obtain ⟨_, proc⟩ := threadsInOrder_mem mem
    exact ⟨thread_ne_init init child mem, proc ▸ child⟩

/-- With a task of another process present, a fatal signal for a child process only queues the
group's exit. -/
theorem fatal_child {ctx last : Context} {pid status value}
    (init : ∃ t, ctx.kernel.task? pid1 = some t ∧ t.process = .namespaceInit)
    (child : pid ≠ .namespaceInit)
    (ran : (Exit.fatal pid status).run ctx = .ok (value, last)) :
    InitSame ctx.kernel last.kernel := by
  obtain ⟨task, found, process⟩ := init
  have initOf : ∀ t, ctx.kernel.task? pid1 = some t → t.process = .namespaceInit := by
    intro t got
    cases Option.some.inj (found.symm.trans got)
    exact process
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
      have ⟨listed, _⟩ := ChildKept.commit_group commit
      have frame := commit_group initOf child commit
      have less := ChildKept.fewer_threads found (fun eq => child (eq.symm.trans process))
      have noFast : (members.length == mid.kernel.tasks.size) = false := by
        rw [listed, ChildKept.commit_count commit]; exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt less)
      rw [commit] at ran
      dsimp only [bind, Except.bind] at ran
      simp only [noFast, Bool.false_and, Bool.false_eq_true, ite_false] at ran
      cases ran
      first
        | exact frame.trans same
        | exact frame.trans (InitSame.current _ _)

/-- A fatal signal ends a child process. -/
theorem fatal_delivery {s u : KernelState} {pid status es emitted forced}
    (init : ∃ t, s.external.task? pid1 = some t ∧ t.process = .namespaceInit)
    (child : pid ≠ .namespaceInit)
    (step : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es forced =
      .next u emitted) : InitSame s.external u.external := by
  have unchanged : (if forced then s.external.clearUnkillable pid else s.external) = s.external := by
    unfold KernelData.clearUnkillable
    have ne : (pid == ProcessId.namespaceInit) = false := beq_eq_false_iff_ne.mpr child
    simp [ne]
  rw [Files.fatal_delivery_eq] at step
  change (match runOutcome (if forced then s.external.clearUnkillable pid else s.external) []
      (Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u emitted at step
  rw [unchanged] at step
  cases result : runOutcome s.external [] (Exit.fatal pid status) with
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
    exact fatal_child init child executed

end InitSame

/-! ## Default signal delivery -/

namespace InitSame

/-- The fact a traversal carries about the task being delivered to: it is in a child process. -/
theorem child_of {k u : KernelData} (same : InitSame k u) {t : Tid}
    (child : ∀ task, k.task? t = some task → task.process ≠ .namespaceInit) :
    ∀ task, u.task? t = some task → task.process ≠ .namespaceInit := by
  intro task found
  have view := same.procs t
  rw [found] at view
  cases was : k.task? t with
  | none => rw [was] at view; cases view
  | some t0 =>
    rw [was] at view
    rw [Option.some.inj view]
    exact child t0 was

private theorem finish {s u : KernelState} {es out interrupted}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) s es interrupted =
      .next u out) : InitSame s.external u.external := by
  rw [Files.finish_signal_eq] at ran
  cases interrupted with
  | none => cases ran; exact .refl _
  | some v => obtain ⟨_, _⟩ := v; cases ran; exact .refl _

private theorem finish_wake {s u : KernelState} {t es out interrupted} (other : t ≠ pid1)
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := if (s.external.task? t).any (·.sharedSignalWake) then
        s.external.modifyTask t fun task => {task with sharedSignalWake := false} else s.external}
      es interrupted = .next u out) : InitSame s.external u.external := by
  split at ran
  · exact (modifyTask_other _ other _ (by intro _; rfl)).trans (finish ran)
  · exact finish ran

private theorem dequeue {k : KernelData} {tid : Tid} {t : Task} {info : Signal.Info}
    (other : tid ≠ pid1) (found : k.task? tid = some t) (child : t.process ≠ .namespaceInit) :
    InitSame k (Files.dequeueSignal k tid t info) := by
  unfold Files.dequeueSignal
  split
  · exact (setTask_other _ other _ (by rw [found]; rfl)).trans
      (modifyTask_other _ other _ (by intro _; rfl))
  · exact (modifyProcess_other _ child _).trans (modifyTask_other _ other _ (by intro _; rfl))

/-- Default delivery of at most `fuel` signals to a task of a child process. -/
theorem delivery_up_to {p : Machine.Platform} (fuel : Nat) {s u : KernelState} {t es out intr growth}
    (ready : Files.DeliveryReady s.external) (other : t ≠ pid1)
    (child : ∀ task, s.external.task? t = some task → task.process ≠ .namespaceInit)
    (ran : Engine.deliverSignalsUpTo p fuel s t es intr growth = .next u out) :
    InitSame s.external u.external := by
  induction fuel generalizing s with
  | zero =>
    rw [Engine.deliverSignalsUpTo] at ran
    exact finish_wake other ran
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran <;> try exact finish_wake other ran
    rename_i task isTask
    split at ran <;> try exact finish_wake other ran
    rename_i info selected
    split at ran <;> try contradiction
    rename_i proc isProc
    let k := Files.dequeueSignal s.external t task info
    obtain ⟨_, next⟩ := Files.dequeue_signal_frame (info := info) ready isTask
    have isChild := child task isTask
    have prior : InitSame s.external k := dequeue other isTask isChild
    have retry (later : Engine.deliverSignalsUpTo p fuel {s with external := k} t es intr growth =
        .next u out) := prior.trans (ih (s := {s with external := k}) next (prior.child_of child) later)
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
        exact prior.trans (fatal_delivery (s := {s with external := k})
          (Option.map_eq_some_iff.mp next.init) isChild ran)

theorem user_return {s u : KernelState} {tid : Tid} {es out}
    (step : Rseq.onUserReturn tid (.next s es) = .next u out) :
    InitSame s.external u.external := by
  simp only [Rseq.onUserReturn] at step
  cases ran : Rseq.refreshIfNotified s.external tid with
  | error stop => rw [ran] at step; cases stop <;> contradiction
  | ok k =>
    rw [ran] at step; cases step
    unfold Rseq.refreshIfNotified at ran
    split at ran
    · exact Files.refresh_relation InitSame InitSame.refl InitSame.trans copy
        (fun _ _ => modifyTask _ _ _ (by intro _; rfl) (by intro _ h; exact h.clear))
        (fun _ _ => modifyTask _ _ _ (by intro _; rfl) (by intro _ h; exact h.unnotify)) ran
    · cases ran; exact .refl _

private theorem with_refresh {s u : KernelState} {tid out} {result : Step.Result}
    (run : Rseq.onUserReturn tid result = .next u out)
    (preserve : ∀ {v es}, result = .next v es → InitSame s.external v.external) :
    InitSame s.external u.external := by
  cases result with
  | next v es => exact (preserve rfl).trans (user_return run)
  | _ => cases run

/-- Signal delivery to a task of a child process, with default or ignored dispositions. -/
theorem delivery_child {p : Machine.Platform} {s u : KernelState} {t es out intr growth}
    (ready : Files.DeliveryReady s.external) (other : t ≠ pid1)
    (child : ∀ task, s.external.task? t = some task → task.process ≠ .namespaceInit)
    (ran : Engine.deliverSignals p s t es intr growth = .next u out) :
    InitSame s.external u.external := by
  unfold Engine.deliverSignals at ran
  apply with_refresh ran
  intro v emitted dispatch
  split at dispatch
  · split at dispatch <;>
      first | exact delivery_up_to _ ready other child dispatch | exact finish dispatch
  · exact finish dispatch

/-- Signal delivery to PID 1 while its queues are quiet: there is nothing to deliver. -/
theorem delivery_init {p : Machine.Platform} {s u : KernelState} {es out intr growth}
    (quiet : Cleanup.Pid1SignalsQuiet s.external)
    (ran : Engine.deliverSignals p s pid1 es intr growth = .next u out) :
    InitSame s.external u.external := by
  unfold Engine.deliverSignals at ran
  apply with_refresh ran
  intro v emitted dispatch
  split at dispatch
  · rename_i task found
    rw [quiet.not_pending found] at dispatch
    exact finish dispatch
  · exact finish dispatch

end InitSame

/-! ## Scheduling -/

namespace InitSame

/-- Before any signal is delivered a switch also keeps the process table. -/
private structure Switch (k u : KernelData) : Prop where
  same : InitSame k u
  groups : u.processes = k.processes

private theorem Switch.initial (k : KernelData) : Switch k k := ⟨.refl _, rfl⟩

private theorem Switch.current {k u : KernelData} (prior : Switch k u) (current : Option Tid) :
    Switch k {u with current} :=
  ⟨prior.same.trans (InitSame.current _ _), prior.groups⟩

private theorem Switch.set {k u : KernelData} (prior : Switch k u) (tid : Tid) (task : Task)
    {old : Task} (found : k.task? tid = some old) (view : initTaskView task = initTaskView old)
    (idles : Pid1Settled old → Pid1Settled task) :
    Switch k (u.setTask tid task) :=
  ⟨prior.same.setTask task found view idles, prior.groups⟩

private theorem Switch.ready {k u : KernelData} (prior : Switch k u) (old : Files.DeliveryReady k) :
    Files.DeliveryReady u := by
  refine ⟨prior.same.host ▸ old.root, (prior.same.procs _).trans old.init, ?_⟩
  intro id p got
  exact old.actions _ _ (by simpa only [KernelData.process?, prior.groups] using got)

private def switchPost (k : KernelData) : Step.Result → Prop
  | .next u _ => InitSame k u.external
  | _ => True

/-- What the scheduler needs of the source kernel: default dispositions and a live init
(`Files.DeliveryReady`), quiet PID-1 queues, no group exit of init, and every other task in a
child process. -/
structure SwitchReady (k : KernelData) : Prop where
  ready : Files.DeliveryReady k
  quiet : Cleanup.Pid1SignalsQuiet k
  alive : ∀ p, k.process? .namespaceInit = some p → p.groupExit = none
  others : ∀ tid task, k.task? tid = some task → tid ≠ pid1 → task.process ≠ .namespaceInit

private theorem deliver {k : KernelData} {s : KernelState} {p t es intr} (h : Switch k s.external)
    (old : SwitchReady k) : switchPost k (Engine.deliverSignals p s t es intr) := by
  cases run : Engine.deliverSignals p s t es intr with
  | next u out =>
    by_cases init : t = pid1
    · subst init
      exact h.same.trans (delivery_init (h.same.quiet old.quiet) run)
    · refine h.same.trans (delivery_child (h.ready old.ready) init ?_ run)
      exact h.same.child_of (fun task found => old.others t task found init)
  | _ => trivial

private theorem kill {k : KernelData} {s : KernelState} {tid pid status} (h : Switch k s.external)
    (old : SwitchReady k) (child : pid ≠ .namespaceInit) : switchPost k (match
      (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
      | .next u es => if (u.external.task? tid).any (·.exitWork.isSome) then
          .next {u with external.current := some tid} es else .next u es
      | x => x) := by
  cases ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
  | next u es =>
    have ready := h.ready old.ready
    have kept := h.same.trans
      (fatal_delivery (Option.map_eq_some_iff.mp ready.init) child ran)
    dsimp only
    split
    · exact kept.trans (InitSame.current _ _)
    · exact kept
  | _ => trivial

set_option maxHeartbeats 1200000 in
private theorem schedule_post {s : KernelState} (p : Machine.Platform) (t : Tid)
    (old : SwitchReady s.external) : switchPost s.external (Engine.schedule p s t) := by
  unfold Engine.schedule
  simp only [Id.run]
  cases ht : s.external.taskAt? t with
  | none => trivial
  | some ref =>
    dsimp only
    have lookup : s.external.task? t = some ref.task := Option.get_mem ref.present
    by_cases current : (s.external.current == some t) = true
    · rw [ite_eq_left current]
      cases ref.task.phase <;> first | exact InitSame.refl _ | trivial
    rw [ite_eq_right current]
    by_cases busy : (ref.task.phase == .exec && ((s.external.process? ref.task.process).bind (·.groupExit)).isNone &&
      !s.external.onlyThread t ref.task.process) = true
    · rw [ite_eq_left busy]; trivial
    · rw [ite_eq_right busy]
      let finish (k : KernelData) (incoming : Option Machine.ThreadContext)
          (interrupted : Option (BitVec 64 × Syscalls.Errno)) : Step.Result := Id.run do
        let k := {k with current := some t}
        if ref.task.exitWork.isSome then return .next {s with external := k} []
        if let some status := (s.external.process? ref.task.process).bind (·.groupExit) then
          match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) {s with external := k} ref.task.process status [] false with
          | .next next events =>
            if (next.external.task? t).any (·.exitWork.isSome) then
              return .next {next with external.current := some t} events
            return .next next events
          | result => return result
        match incoming with
        | none => return .next {s with external := k} []
        | some context => return Engine.deliverSignals p {context.installUser s with
            external := k.setTask t {ref.task with phase := .user}} t [] interrupted
      have tail (k : KernelData) (kept : Switch s.external k) (i j) :
          switchPost s.external (finish k i j) := by
        have selected := kept.current (some t)
        unfold finish
        simp only [Id.run]
        split
        · exact selected.same
        · rename_i noWork
          have idle : ref.task.exitWork = none := Option.not_isSome_iff_eq_none.mp noWork
          split
          · rename_i status exiting
            have child : ref.task.process ≠ .namespaceInit := by
              intro eq
              rw [eq] at exiting
              cases present : s.external.process? .namespaceInit with
              | none => rw [present] at exiting; cases exiting
              | some group =>
                rw [present, Option.bind_some, old.alive group present] at exiting
                cases exiting
            exact kill (s := {s with external := {k with current := some t}}) selected old child
          · cases i with
            | none => exact selected.same
            | some c =>
              apply deliver (s := {c.installUser s with external := ({k with current := some t} : KernelData).setTask t {ref.task with phase := .user}}) _ old
              exact selected.set t _ lookup (by rfl) (by intro h; exact h.move _ trivial)
      let outgoing (i : Option Machine.ThreadContext) (j : Option (BitVec 64 × Syscalls.Errno)) :
          Step.Result := Id.run do
        let mut kernel := s.external
        if let some current := kernel.current then
          let some task := kernel.task? current | return .reject
          match task.phase with
          | .user =>
            let outgoing := Machine.ThreadContext.capture s
            if outgoing.inShadow then return .reject
            if Machine.debugPending s then return .gap (.feature "a pending debug trap")
            if s.CPL != 3 then return .reject
            kernel := kernel.setTask current { Rseq.scheduleRefresh task with phase := .parked outgoing }
          | .starting _ _ | .exiting _ | .exec => pure ()
          | .parked _ | .syscall _ | .trapped _ | .blocked _ _ | .interrupted _ _ => return .reject
        return finish kernel i j
      have out (i j) : switchPost s.external (outgoing i j) := by
        have parked {tid task} (found : s.external.task? tid = some task)
            (user : task.phase = .user) :
            Switch s.external (s.external.setTask tid {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}) := by
          exact (Switch.initial _).set tid _ found (by rfl)
            (by intro h; exact h.refresh.move _ trivial)
        unfold outgoing
        simp only [Id.run]
        repeat' first | exact tail _ (.initial _) _ _ | exact tail _ (parked (by assumption) (by assumption)) _ _ | trivial | split
      cases ph : ref.task.phase with
      | parked ctx =>
        try simp only [pure_bind]
        exact out (some ctx) none
      | interrupted entry code =>
        try simp only [pure_bind]
        exact out (some (entry.complete code.result)) (some (entry.context.get .rax, code))
      | starting _ _ =>
        try simp only [pure_bind]
        exact out none none
      | exiting _ =>
        try simp only [pure_bind]
        exact out none none
      | exec =>
        try simp only [pure_bind]
        exact out none none
      | blocked _ _ =>
        by_cases ext : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true
        · simp only [ext, ite_true, pure_bind]
          exact out none none
        · simp only [ext]
          trivial
      | user => trivial
      | syscall _ => trivial
      | trapped _ => trivial

/-- Every accepted scheduling decision, including the signals it delivers and a group exit it
queues. -/
theorem schedule {s u : KernelState} {tid es} (old : SwitchReady s.external)
    (step : Engine.step P s (.schedule tid) = .next u es) : InitSame s.external u.external := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  have post := schedule_post P tid old
  rw [step] at post
  exact post

end InitSame

/-! ## The completion of a call -/

namespace InitSame

private theorem deliver_next {k : KernelData} {s u : KernelState} {p t es out intr}
    (h : Switch k s.external) (old : SwitchReady k)
    (ran : Engine.deliverSignals p s t es intr = .next u out) : InitSame k u.external := by
  have post := deliver (p := p) (t := t) (es := es) (intr := intr) h old
  rw [ran] at post
  exact post

/-- The completion of a call whose handler has run: the frame from the handler's kernel to the
successor. The caller returns to user mode and takes its signals, blocks, exits, or starts its
new image. -/
theorem complete {s u : KernelState} {r : Syscalls.Result} {t es}
    (old : SwitchReady r.kernel) (kept : ∀ context fp, r.outcome ≠ .restores context fp)
    (ran : Engine.completeSyscall P s t r = .next u es) : InitSame r.kernel u.external := by
  cases out : r.outcome with
  | returns value =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran
    · exact absurd ran ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
    cases caller : r.kernel.pendingSyscall? t with
    | none => simp [caller] at ran
    | some c =>
      simp only [caller] at ran
      exact deliver_next
        (s := Engine.resumeSyscall {s with external := r.kernel} c
          (Engine.returnFromSyscall c.entry value))
        ((Switch.initial r.kernel).set t _ (TaskAt.lookup c.toTaskAt) (by rfl)
          (by intro h; exact h.move _ trivial))
        old ran
  | blocked =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran
    · cases ran
      exact InitSame.current _ _
    · split at ran <;> try contradiction
      split at ran <;> try contradiction
      cases ran
      exact (modifyTask _ _ _ (by intro _; rfl) (by intro _ h; exact h.refresh)).trans
        (InitSame.current _ _)
  | exits =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    cases ran
    exact .refl _
  | executes entry stack =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    exact deliver_next
      (s := (Loader.startThread P entry stack).installUser {s with external := r.kernel})
      (Switch.initial r.kernel) old ran
  | restores context fp => exact (kept context fp out).elim

end InitSame

/-! ## Running an instruction -/

namespace InitSame

theorem generated {k u : KernelData} (frame : Files.GeneratedExternal k u) : InitSame k u := by
  obtain ⟨b, change⟩ := frame.changes
  rcases change with rfl | ⟨tid, t, trap, _, found, user, rfl⟩
  · exact backing k b
  · exact (backing k b).setTask _ found (by rfl) (by intro h; exact h.move _ trivial)

private theorem repaired {k u : KernelData} {tid trap}
    (ran : Attempt.repairWrite? k tid trap = some u) : InitSame k u := by
  unfold Attempt.repairWrite? at ran
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
  obtain ⟨_, _, t, _, m, _, _, _, after, copied, rfl⟩ := ran
  have kept := cow_page k t.space (trap.cr2.toNat / BackingStore.pageSize)
  rw [copied, Option.getD_some] at kept
  exact kept.trans (modifyTask _ _ _ (by intro _; rfl) (by intro _ h; exact h.move _ trivial))

private theorem grown {k u : KernelData} {tid trap fails}
    (ran : Attempt.growStack? k tid trap fails = some u) : InitSame k u := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := growStack?_eq_some ran
  refine InitSame.trans ?_ (modifyTask _ _ _ (by intro _; rfl) (by intro _ h; exact h.move _ trivial))
  unfold StackGrowth.grow
  split
  · exact .refl _
  · refine InitSame.trans ?_ (modifySpace _ _ _)
    unfold KernelData.mapFreshPages
    exact (same : InitSame k (k.allocateZeroed _).2).trans (modifySpace _ _ _)

/-- The whole attempt: the generated step, each copy-on-write repair and each stack growth. -/
theorem attempt (platform : Files.GeneratedPlatformFrame) {s u : KernelState} {tid}
    (i : StepInputs) (task : KernelData.UserExecution s.external tid)
    (found : (Attempt.run P s task i = .completed u) ∨ (Attempt.run P s task i = .syscall u) ∨
      (∃ trap, Attempt.run P s task i = .trap trap u)) : InitSame s.external u.external :=
  Files.attempt_relation InitSame InitSame.trans
    (fun s u tsc fault step => generated (platform s u tsc fault step)) repaired grown i task found

/-- An unrepaired trap of a task of a child process ends that process. -/
theorem trapped_child {s u : KernelState} {p t trap failing events}
    (ref : KernelData.TaskAt s.external t)
    (init : ∃ task, s.external.task? pid1 = some task ∧ task.process = .namespaceInit)
    (child : ref.task.process ≠ .namespaceInit)
    (defaulted : ∀ proc, s.external.process? ref.task.process = some proc →
      ∀ signal, Engine.forcedHandler proc ref.task signal = none)
    (step : Engine.trapped p s ref trap failing = .next u events) :
    InitSame s.external u.external := by
  unfold Engine.trapped at step
  dsimp only [Id.run, bind, pure] at step
  split at step <;> try contradiction
  rename_i proc present
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i signal chosen
  rw [defaulted proc present signal] at step
  exact fatal_delivery init child step

/-- An accepted run decision: any task's instruction, its arrival at `SYSCALL`, or a child's
unrepaired trap. PID 1's own unrepaired trap is excluded by `noTrap`. -/
theorem run (platform : Files.GeneratedPlatformFrame) {s u : KernelState} {i es}
    (process : Pid1ProcessFacts s.external) (actions : Files.defaultActions s.external)
    (others : ∀ tid task, s.external.task? tid = some task → tid ≠ pid1 →
      task.process ≠ .namespaceInit)
    (noTrap : ∀ (task : KernelData.UserExecution s.external pid1) trap after,
      Attempt.run P s task i ≠ .trap trap after)
    (step : Engine.step P s (.run i) = .next u es) : InitSame s.external u.external := by
  cases curr : s.external.current with
  | none => simp [Engine.step, curr] at step
  | some tid =>
    simp only [Engine.step, curr, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false] at step
    cases user : s.external.userExecution? tid with
    | none => rw [user] at step; contradiction
    | some task =>
      simp only [user] at step
      cases ran : Attempt.run P s task i with
      | completed next =>
        rw [ran] at step; cases step
        exact attempt platform i task (.inl ran)
      | syscall next =>
        simp only [ran] at step
        cases callerFound : next.external.userExecution? tid with
        | none => rw [callerFound] at step; contradiction
        | some caller =>
          rw [callerFound] at step; cases step
          have prior := attempt platform i task (.inr (.inl ran))
          exact prior.trans
            (setTask (.refl _) _ (TaskAt.lookup caller.toTaskAt) (by rfl)
              (by intro h; exact h.move _ trivial))
      | trap fault next =>
        simp only [ran] at step
        cases reached : next.external.taskAt? tid with
        | none => rw [reached] at step; contradiction
        | some ref =>
          rw [reached] at step
          by_cases init : tid = pid1
          · subst init
            exact (noTrap task fault next ran).elim
          · have prior := attempt platform i task (.inr (.inr ⟨_, ran⟩))
            obtain ⟨root, groups, threads⟩ :=
              Files.attempt_processes platform i task (.inr (.inr ⟨fault, ran⟩))
            apply prior.trans
            refine trapped_child ref ?_ ?_ ?_ step
            · obtain ⟨t, found, group, _, _⟩ := process.task
              apply Option.map_eq_some_iff.mp
              rw [threads, found, Option.map_some, group]
            · have before : s.external.task? tid = some task.task := TaskAt.lookup task.toTaskAt
              have now : next.external.task? tid = some ref.task := Option.get_mem ref.present
              have eq := threads tid
              rw [now, before] at eq
              rw [Option.some.inj eq]
              exact others tid task.task before init
            · intro p present sig
              have before : s.external.process? ref.task.process = some p := by
                simpa only [KernelData.process?, groups] using present
              rcases actions _ _ before sig with default | ignored
              · simp [Engine.forcedHandler, default]
              · simp [Engine.forcedHandler, ignored]
      | reject | gap => rw [ran] at step; contradiction

end InitSame

/-! ## The scheduler case of `Pid1Facts` -/

/-- A task other than PID 1 that leads its own thread group is in a child process. -/
theorem others_of_leaders {k : KernelData} (leaders : Procs.TaskLeaders k) :
    ∀ tid task, k.task? tid = some task → tid ≠ pid1 → task.process ≠ .namespaceInit := by
  intro tid task found other eq
  have led := leaders tid task found
  rw [eq] at led
  apply other
  cases tid with | mk v =>
    have same : v = ProcessId.namespaceInit.val := (congrArg ProcessId.val led).symm
    subst same
    rfl

/-- What the scheduler traversal needs, from the machine invariant's fields. -/
theorem InitSame.SwitchReady.of_fields {k : KernelData} (quiet : Cleanup.Pid1SignalsQuiet k)
    (process : Pid1ProcessFacts k) (actions : Files.defaultActions k)
    (leaders : Procs.TaskLeaders k) : InitSame.SwitchReady k := by
  refine ⟨Files.DeliveryReady.of_process process actions, quiet, ?_, others_of_leaders leaders⟩
  intro p found
  obtain ⟨p0, present, alive, _⟩ := process.group
  cases Option.some.inj (present.symm.trans found)
  exact alive

/-- The PID-1 facts across every accepted scheduling decision. -/
theorem pid1Facts_schedule {s u : KernelState} {tid es} (old : InitFacts s.external)
    (actions : Files.defaultActions s.external) (leaders : Procs.TaskLeaders s.external)
    (step : Engine.step P s (.schedule tid) = .next u es) : InitFacts u.external :=
  (InitSame.schedule (.of_fields old.quiet old.process actions leaders) step).facts old

/-- The PID-1 facts across an accepted run decision in which PID 1 takes no unrepaired trap. -/
theorem pid1Facts_run {s u : KernelState} {i es} (old : InitFacts s.external)
    (actions : Files.defaultActions s.external) (leaders : Procs.TaskLeaders s.external)
    (noTrap : ∀ (task : KernelData.UserExecution s.external pid1) trap after,
      Attempt.run P s task i ≠ .trap trap after)
    (step : Engine.step P s (.run i) = .next u es) : InitFacts u.external :=
  (InitSame.run ProvableZdr.Gate.FrameProofs.generatedPlatformFrame old.process actions
    (others_of_leaders leaders) noTrap step).facts old

/-! ## The reply decision -/

/-- What a reply's handler must leave for `Pid1Facts`: the facts on the kernel it returns,
with the dispositions and thread-group leaders the completion's signal delivery reads, and an
outcome that is not the restore of a signal frame. -/
structure InitReply (r : Syscalls.Result) : Prop where
  facts : InitFacts r.kernel
  actions : Files.defaultActions r.kernel
  leaders : Procs.TaskLeaders r.kernel
  kept : ∀ context fp, r.outcome ≠ .restores context fp

namespace InitSame

/-- The facts across an accepted reply, from the effect of each branch's handler: the
branch split is `reply_cases` and the completion frame is `InitSame.complete`. -/
theorem reply {s u : KernelState} {answers es}
    (seccomp : ∀ tid task, s.external.task? tid = some task → task.seccompFilters = [])
    (step : Engine.step P s (.reply answers) = .next u es)
    (notify : ∀ next, s.external.current = none →
      s.external.notifyParent answers = some (next, es) → InitFacts next)
    (handler : ∀ t (call : KernelData.PendingSyscall s.external t) r,
      s.external.pendingSyscall? t = some call →
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
      InitReply r)
    (exiting : ∀ t task work r, s.external.current = some t → s.external.task? t = some task →
      task.phase = .exiting work →
      Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r →
      InitReply r)
    (exec : ∀ t task r, s.external.current = some t → s.external.task? t = some task →
      task.phase = .exec →
      Syscalls.runOutcome s.external answers Syscalls.finishExec (Engine.cpuInfo P) = .ok r →
      InitReply r)
    (starting : ∀ t task context address result, s.external.current = some t →
      s.external.task? t = some task → task.phase = .starting context address →
      Syscalls.run s.external answers (Syscalls.Clone.start address) (Engine.cpuInfo P) =
        .ok result →
      InitReply ⟨.returns 0,
        result.kernel.modifyTask t fun task => {task with phase := .user}, result.events⟩) :
    InitFacts u.external := by
  have finish {t r} (effect : InitReply r)
      (done : Engine.completeSyscall P s t r = .next u es) : InitFacts u.external :=
    (complete (.of_fields effect.facts.quiet effect.facts.process effect.actions effect.leaders)
      effect.kept done).facts effect.facts
  rcases reply_cases seccomp step with ⟨idle, next, got, rfl⟩ |
    ⟨t, current, ⟨call, r, pending, ran, done⟩ | ⟨task, work, r, found, phase, ran, done⟩ |
      ⟨task, r, found, phase, ran, done⟩ | ⟨task, context, address, result, found, phase, ran, done⟩⟩
  · exact notify next idle got
  · exact finish (handler t call r pending ran) done
  · exact finish (exiting t task work r current found phase ran) done
  · exact finish (exec t task r current found phase ran) done
  · have effect := starting t task context address result current found phase ran
    have same := deliver_next
      (s := {context.installUser s with
        external := result.kernel.modifyTask t fun task => {task with phase := .user}})
      (Switch.initial _)
      (.of_fields effect.facts.quiet effect.facts.process effect.actions effect.leaders) done
    exact same.facts effect.facts

end InitSame

end ProvableZdr.Gate.Proof
