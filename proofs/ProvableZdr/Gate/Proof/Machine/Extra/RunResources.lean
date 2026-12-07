import ProvableZdr.Gate.Proof.Machine.Extra.Issue
import ProvableZdr.Gate.Proof.Machine.Extra.Run
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Run
import ProvableZdr.Gate.Proof.Machine.PrefixCore
import ProvableZdr.Gate.Proof.MachineProcsGroupExit

/-! Queue and resource preservation through the edits of an accepted instruction.
Exit staging uses the wait from the member snapshot, including when another member
has already been staged for exit. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

private def waitValid (k : KernelData) : Wait → Prop
  | .socket w => k.sockets.socketWaitValid k.openFiles k.nextPidIdentity w = true
  | _ => True

structure Row (base : KernelData) (id : Tid) (task : Task) : Prop where
  held : ∀ w, task.heldWait = some w → retainedFile base w ∧ waitValid base w
  robust : task.robustHead = 0
  store : ∀ w, task.exitWork = some w → w.childTidStore = none
  start : ∀ ctx addr, task.phase ≠ .starting ctx addr
  blocked : ∀ e w, task.phase = .blocked e w → ∃ old, base.task? id = some old ∧
    old.phase = .blocked e w ∧ old.space = task.space

structure Resources (base k : KernelData) : Prop where
  files : k.openFiles = base.openFiles
  sockets : k.sockets = base.sockets
  pipes : k.pipes = base.pipes
  ident : k.nextPidIdentity = base.nextPidIdentity
  rows : ∀ id t, k.task? id = some t → Row base id t
  signals : ∀ id t p, k.task? id = some t → k.process? t.process = some p →
    ∀ info : Signal.Info, info ∈ t.pendingSignals ∨ info ∈ p.sharedPending → Signal.defaultAction info.number ≠ .stop

theorem Resources.initial {h s} (stop : KernelStop h s) (noStart : NoStarting s.external) :
    Resources s.external s.external := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, stop.signals⟩
  intro id t row
  obtain ⟨robust, store⟩ := stop.exitWork id t row
  refine ⟨?_, robust, store, fun c a => noStart id t c a row, fun e w blocked => ⟨_, row, blocked, rfl⟩⟩
  intro w held
  refine ⟨stop.held id t w row held, ?_⟩
  have valid := List.all_eq_true.mp stop.sockets.1 (id, t) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row)
  cases w <;> simp_all [waitValid]

theorem Resources.tables {b k u : KernelData} (h : Resources b k)
    (tasks : u.tasks = k.tasks) (groups : u.processes = k.processes)
    (files : u.openFiles = k.openFiles) (sockets : u.sockets = k.sockets)
    (pipes : u.pipes = k.pipes) (ident : u.nextPidIdentity = k.nextPidIdentity) : Resources b u :=
  ⟨files.trans h.files, sockets.trans h.sockets, pipes.trans h.pipes, ident.trans h.ident,
    fun id t row => h.rows id t (by simpa only [KernelData.task?, tasks] using row),
    fun id t p row group => h.signals id t p (by simpa only [KernelData.task?, tasks] using row)
      (by simpa only [KernelData.process?, groups] using group)⟩

theorem Resources.set {b k} (h : Resources b k) (id : Tid) {old new : Task}
    (found : k.task? id = some old) (good : Row b id new)
    (owner : new.process = old.process) (sub : new.pendingSignals ⊆ old.pendingSignals) :
    Resources b (k.setTask id new) := by
  refine ⟨h.files, h.sockets, h.pipes, h.ident, ?_, ?_⟩
  · intro key t hit
    rw [task?_setTask] at hit
    split at hit
    · rename_i same; subst key; cases hit; exact good
    · exact h.rows _ _ hit
  · intro key t p hit group i queued
    rw [task?_setTask] at hit
    split at hit
    · cases hit
      exact h.signals _ _ _ found (owner ▸ group) i (queued.imp (fun mem => sub mem) (fun x => x))
    · exact h.signals _ _ _ hit group i queued

theorem Resources.modify {b k} (h : Resources b k) (id : Tid) (f : Task → Task)
    (good : ∀ t, Row b id t → Row b id (f t)) (owner : ∀ t, (f t).process = t.process)
    (sub : ∀ t, (f t).pendingSignals ⊆ t.pendingSignals) : Resources b (k.modifyTask id f) := by
  refine ⟨h.files, h.sockets, h.pipes, h.ident, ?_, ?_⟩
  · intro key t hit
    rw [task?_modifyTask] at hit
    split at hit
    · rename_i same; subst key
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp hit
      exact good _ (h.rows _ _ was)
    · exact h.rows _ _ hit
  · intro key t p hit group i queued
    rw [task?_modifyTask] at hit
    split at hit
    · obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp hit
      exact h.signals _ _ _ was (owner old ▸ group) i (queued.imp (fun mem => sub old mem) (fun x => x))
    · exact h.signals _ _ _ hit group i queued

theorem Resources.group {b k} (h : Resources b k) (pid : ProcessId) (f : Process → Process)
    (sub : ∀ p, (f p).sharedPending ⊆ p.sharedPending) : Resources b (k.modifyProcess pid f) := by
  refine ⟨h.files, h.sockets, h.pipes, h.ident, h.rows, ?_⟩
  intro key t p hit group i queued
  rw [Procs.process?_modifyProcess] at group
  split at group
  · rename_i same; subst pid
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp group
    exact h.signals _ _ _ hit was i (queued.imp (fun x => x) (fun mem => sub old mem))
  · exact h.signals _ _ _ hit group i queued

theorem Row.active {b id} {t : Task} (r : Row b id t) (phase : Task.Phase)
    (kind : phase = .user ∨ (∃ fault, phase = .trapped fault) ∨ ∃ e, phase = .syscall e) :
    Row b id {t with phase} := by
  rcases kind with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
  all_goals
    refine ⟨?_, r.robust, ?_, ?_, ?_⟩ <;> intros <;> first | contradiction | (intro eq; cases eq)

private theorem Resources.beginThread {b k id t} (h : Resources b k) (member : Row b id t)
    (status : ExitStatus) : Resources b (Syscalls.Exit.beginThread k id t status false) := by
  have retarget := Procs.retarget_invariant (Resources b)
    (fun v tid h => h.modify tid _ (fun t r => ⟨r.held, r.robust, r.store, r.start, r.blocked⟩)
      (fun _ => rfl) (fun _ _ mem => mem)) k id t (~~~t.blockedSignals) h
  let work : Task.ExitWork := ⟨status, .cleanup, none, t.heldWait, false⟩
  let retiring := fun task : Task => Rseq.clear {task with phase := .exiting work, pendingSignals := []}
  have marked : Resources b ((k.retargetSignals id t (~~~t.blockedSignals)).modifyTask id retiring) := by
    apply retarget.modify id retiring _ (fun _ => rfl) (fun _ _ mem => by cases mem)
    intro old ro
    refine ⟨fun w held => member.held w held, ro.robust, ?_, ?_, ?_⟩
    · intro w eq; cases eq; rfl
    · intro _ _ eq; cases eq
    · intro _ _ eq; cases eq
  unfold Syscalls.Exit.beginThread
  dsimp only [Id.run, bind, pure]
  split
  · exact h
  · repeat' first
      | exact marked
      | (apply Resources.group marked; exact fun _ _ mem => mem)
      | (exfalso; apply member.start _ _; assumption)
      | split

theorem Resources.groupExit {b k} (h : Resources b k) (pid : ProcessId) (proc : Process)
    (status : ExitStatus) : Resources b (VM.startGroupExitMembers k pid proc status (k.threadsInOrder pid)) := by
  unfold VM.startGroupExitMembers
  dsimp only
  have idle (v : KernelData) (good : Resources b v) : Resources b {v with current := none} :=
    good.tables rfl rfl rfl rfl rfl rfl
  apply idle
  apply List.foldlRecOn (motive := Resources b)
  · apply Resources.group
    · exact h.tables rfl rfl rfl rfl rfl rfl
    · exact fun _ _ mem => mem
  · rintro v hv ⟨id, t⟩ mem
    unfold KernelData.threadsInOrder at mem
    rw [List.mem_mergeSort, List.mem_filter] at mem
    exact hv.beginThread (h.rows _ _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem.1)) _

private theorem Resources.run {b k u} (edits : KernelFrame.RunEdits k u) (h : Resources b k) :
    Resources b u := by
  induction edits with
  | generated frame =>
    obtain ⟨back, rfl | ⟨id, t, trap, _, row, _, rfl⟩⟩ := frame.changes
    · exact h.tables rfl rfl rfl rfl rfl rfl
    · refine Resources.set ?_ id row ?_ rfl (fun _ mem => mem)
      · exact h.tables rfl rfl rfl rfl rfl rfl
      · exact (h.rows _ _ row).active _ (.inr (.inl ⟨_, rfl⟩))
  | repair ok =>
    unfold Attempt.repairWrite? at ok
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨_, _, _, _, _, _, _, _, _, copy, rfl⟩ := ok
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copy
    obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := copy
    refine Resources.modify ?_ _ _ (fun _ r => r.active _ (.inl rfl)) (fun _ => rfl) (fun _ _ mem => mem)
    exact h.tables rfl rfl rfl rfl rfl rfl
  | growth ok =>
    obtain ⟨_, _, t, start, n, perm, kind, _, _, rfl⟩ := growStack?_eq_some ok
    apply Resources.modify _ _ _ (fun _ r => r.active _ (.inl rfl)) (fun _ => rfl) (fun _ _ mem => mem)
    unfold StackGrowth.grow
    split <;> exact h.tables rfl rfl rfl rfl rfl rfl
  | syscall caller entry =>
    have row := Option.get_mem caller.present
    exact h.set _ row ((h.rows _ _ row).active _ (.inr (.inr ⟨_, rfl⟩))) rfl (fun _ mem => mem)
  | groupExit signal _ _ => exact h.groupExit _ _ _
  | trans _ _ first last => exact last (first h)

/-- The six retry forms which copy bytes to or from user memory. -/
def usesBuffers : Wait → Prop
  | .pipeRead .. | .pipeWrite .. | .pipeReadv .. | .pipeWritev .. => True
  | .socket (.vsock (.send _)) | .socket (.vsock (.receive _)) => True
  | _ => False

/-- Memory edits of the running instruction preserve the bounds of a different task's
outstanding transfer. Only a task blocked on one of the six buffer forms is considered. -/
def RunCopyRanges (s u : KernelState) : Prop :=
  ∀ tid before after e w, s.external.task? tid = some before → u.external.task? tid = some after →
    before.phase = .blocked e w → after.phase = .blocked e w → before.space = after.space →
    (tid = pid1 ∨ childExecutable u tid ≠ some 4) → usesBuffers w → waitArgs s tid before e w →
    waitArgs u tid after e w

private theorem noncopy_args {s u id t v e w} (plain : ¬ usesBuffers w)
    (args : waitArgs s id t e w) : waitArgs u id v e w := by
  cases w <;> first | exact args | trivial | exact (plain True.intro).elim | skip
  case socket sock =>
    cases sock <;> first | trivial | skip
    rename_i vs
    cases vs <;> first | trivial | exact (plain True.intro).elim

private theorem run_executable {k u : KernelData} (frame : KernelFrame.Run k u) (space : AddressSpaceId) :
    (u.space? space).bind (·.executable) = (k.space? space).bind (·.executable) := by
  rcases frame.tasks with kept | ⟨id, mid, caller, e, _, kept, _, rfl⟩ <;> exact kept.exe space

/-- Transport the stop field when task rows, kernel storage, saved entries and
blocked byte ranges have been accounted for by an accepted edge. -/
theorem stop_of_resource_rows {h history s u} (stop : KernelStop h s)
    (files : u.external.openFiles = s.external.openFiles) (sockets : u.external.sockets = s.external.sockets)
    (ident : u.external.nextPidIdentity = s.external.nextPidIdentity) (usable : usableFiles u.external)
    (rows : ∀ id t, u.external.task? id = some t → Row s.external id t)
    (signals : ∀ id t p, u.external.task? id = some t → u.external.process? t.process = some p →
      ∀ info : Signal.Info, info ∈ t.pendingSignals ∨ info ∈ p.sharedPending → Signal.defaultAction info.number ≠ .stop)
    (exe : ∀ space, (u.external.space? space).bind (·.executable) = (s.external.space? space).bind (·.executable))
    (debug : ∀ id r, taskResume? u id = some r → Machine.debugPending (r.ctx.installUser u) = false)
    (issue : ∀ id t e, u.external.task? id = some t → entryOf t.phase = some e → issued history id e)
    (copies : RunCopyRanges s u) : KernelStop history u := by
  refine ⟨debug, issue, usable, ⟨?_, ?_⟩, ?_, ?_, signals, ?_, by
    simpa only [SocketOwnership, SocketIdsBelowNext, KernelData.socket?, files,sockets] using stop.ownership⟩
  · apply List.all_eq_true.mpr
    rintro ⟨id, t⟩ member
    have row : u.external.task? id = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    cases held : t.heldWait with
    | none => simp [held]
    | some w =>
      have valid := ((rows id t row).held _ held).2
      cases w <;> simp_all [waitValid, files, sockets, ident]
  · simpa only [socketErrors, KernelData.socket?, sockets] using stop.sockets.2
  · intro id t w row held
    simpa only [retainedFile, files] using ((rows id t row).held _ held).1
  · intro id t e w row blocked scope
    obtain ⟨old, before, prior, space⟩ := (rows id t row).blocked _ _ blocked
    have same : childExecutable u id = childExecutable s id := by
      simpa only [childExecutable, row, before, Option.bind_some, space] using exe t.space
    obtain ⟨args, reset, child⟩ := stop.blocked _ _ _ _ before prior (same ▸ scope)
    refine ⟨?_, ?_, child⟩
    · by_cases uses : usesBuffers w
      · exact copies id old t e w before row prior blocked space scope uses args
      · exact noncopy_args uses args
    · simpa only [resetError, sockets, files] using reset
  · intro id t row
    exact ⟨(rows id t row).robust, (rows id t row).store⟩

/-- Transport the stop field when task rows, kernel storage, saved entries and
blocked byte ranges have been accounted for by an accepted edge. -/
theorem Resources.stop_at {h history s u} (resources : Resources s.external u.external) (stop : KernelStop h s)
    (exe : ∀ space, (u.external.space? space).bind (·.executable) = (s.external.space? space).bind (·.executable))
    (debug : ∀ id r, taskResume? u id = some r → Machine.debugPending (r.ctx.installUser u) = false)
    (issue : ∀ id t e, u.external.task? id = some t → entryOf t.phase = some e → issued history id e)
    (copies : RunCopyRanges s u) : KernelStop history u :=
  stop_of_resource_rows stop resources.files resources.sockets resources.ident (by
    simpa only [usableFiles,KernelData.pipe?,KernelData.socket?,resources.files,resources.pipes,resources.sockets] using stop.files)
    resources.rows resources.signals exe debug issue copies


/-- Keep the usual single-edge statement for callers carrying resources directly
from the source of their accepted edge. -/
theorem Resources.stop {h s u d es} (resources : Resources s.external u.external) (stop : KernelStop h s)
    (exe : ∀ space, (u.external.space? space).bind (·.executable) = (s.external.space? space).bind (·.executable))
    (debug : ∀ id r, taskResume? u id = some r → Machine.debugPending (r.ctx.installUser u) = false)
    (issue : ∀ id t e, u.external.task? id = some t → entryOf t.phase = some e → issued (h ++ [⟨s,d,u,es⟩]) id e)
    (copies : RunCopyRanges s u) : KernelStop (h ++ [⟨s,d,u,es⟩]) u :=
  resources.stop_at stop exe debug issue copies

/-- The run frame supplies the storage edits and the executable of each address space. -/
theorem run_of_copy_ranges {h s u i es} (stop : KernelStop h s) (mi : MachineInv s) (noStart : NoStarting s.external)
    (step : Engine.step P s (.run i) = .next u es) (copies : RunCopyRanges s u) :
    KernelStop (h ++ [⟨s, .run i, u, es⟩]) u := by
  have frame := KernelFrame.run mi step
  exact ((Resources.initial stop noStart).run frame.edits).stop stop (run_executable frame) (run_debug stop mi step)
    (fun _ _ _ row entry => run_issue stop mi step row entry) copies

end ProvableZdr.Gate.Proof.Extra.KernelStop
