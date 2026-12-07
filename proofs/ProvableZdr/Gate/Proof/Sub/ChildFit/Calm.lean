import ProvableZdr.Gate.Proof.Machine.ChildWalk
import LinuxUserProofs.VM.Close
import LinuxUserProofs.VM.OpenFresh

/-!
# A walker for socket output and the NSM log

`GateChildHandlers` asks that the handler of a call of the gate child (and each stage of its exit)
emits no socket output and keeps the NSM log. Handlers append events only at a few places
(`setKernelAndEmit`, and the explicit `events` updates of `dup2`, `close`, `execve` and the exit's
notification), and the only socket output among them is the final release of a socket description
(`KernelData.releaseOpenFile` erases the socket; `setReleased` emits its output,
`KernelData.releaseOutputs`). That release does not happen while a descriptor table names the
description (`KernelData.openFileHeld`).

`T` is PID 1's descriptor table, fixed for the whole walk.

* `Silent es`: no event of `es` is a socket output.
* `Pinned T k`: every socket description of `k` is named by a descriptor of table `T`.
* `Keeps T k u`: the NSM log, table `T`, the VMs, the open descriptions' targets (no new
  description) and each task's descriptor table survive from `k` to `u`; no new task, and PID 1's
  task stays.
* `Fit T k`: `Pinned`, `VM.NoKvm`, no task but PID 1 uses table `T`, PID 1 is not selected, and
  PID 1's task exists with table `T`.
* `Calm T op`: every successful run of `op` from a `Fit` kernel ends `Fit`, keeps `Keeps` and appends
  only silent events. `CalmFrom T o op` is the same for a step that read the kernel `o` earlier.
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildFit
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs
open scoped LinuxUserProofs.VM.FileTableOrder

/-! ## Silent events -/

/-- No event is a socket output. -/
def Silent (es : List Event) : Prop := ∀ e ∈ es, ∀ id op, e ≠ .socketOutput id op

theorem Silent.nil : Silent [] := by intro e mem; cases mem

theorem Silent.append {xs ys : List Event} (a : Silent xs) (b : Silent ys) : Silent (xs ++ ys) := by
  intro e mem
  rcases List.mem_append.mp mem with left | right
  · exact a e left
  · exact b e right

/-- A list with no socket-output event has no socket output. -/
theorem Silent.output {es : List Event} (quiet : Silent es) :
    es.filterMap installed.vsock.output = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro e mem
  cases e with
  | socketOutput id op => exact (quiet _ mem id op rfl).elim
  | _ => rfl

theorem Silent.single {e : Event} (other : ∀ id op, e ≠ .socketOutput id op) : Silent [e] := by
  intro x mem
  rw [List.mem_singleton.mp mem]
  exact other

/-! ## Table `T` pins every socket -/

/-- A descriptor of table `T` names `id`. -/
def Named (T : FileTableId) (k : KernelData) (id : OpenFileId) : Prop :=
  ∃ table fd entry, k.fileTable? T = some table ∧ table.descriptors.get? fd = some entry ∧
    entry.openFileId = id

/-- Every socket description is named by a descriptor of table `T`. -/
def Pinned (T : FileTableId) (k : KernelData) : Prop :=
  ∀ id file sock, k.openFiles.openFiles.get? id = some file → file.target = .socket sock →
    Named T k id

/-- A description that a descriptor names is held. -/
theorem Named.held {T : FileTableId} {k : KernelData} {id : OpenFileId} (named : Named T k id) :
    k.openFileHeld id = true := by
  obtain ⟨table, fd, entry, found, slot, eq⟩ := named
  unfold KernelData.openFileHeld KernelData.openFileHeldByDescriptorOrWait
  have row : (T, table) ∈ k.fileTables.toList := by
    apply Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr
    simpa only [KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?] using found
  have slotRow : (fd, entry) ∈ table.descriptors.toList := by
    apply Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr
    simpa only [Std.TreeMap.get?_eq_getElem?] using slot
  have hit : (k.fileTables.toList.any fun (_, table) =>
      table.descriptors.toList.any fun (_, entry) => entry.openFileId == id) = true :=
    List.any_eq_true.mpr ⟨_, row, List.any_eq_true.mpr ⟨_, slotRow, by simp [eq]⟩⟩
  simp [hit]

/-- A pinned socket description is held. -/
theorem Pinned.held {T : FileTableId} {k : KernelData} (pinned : Pinned T k) {id : OpenFileId}
    {file : OpenFile} {sock : SocketId} (found : k.openFiles.openFiles.get? id = some file)
    (target : file.target = .socket sock) : k.openFileHeld id = true :=
  (pinned id file sock found target).held

/-! ## What a calm step keeps -/

/-- No new open description, and each survivor keeps its target up to its payload. -/
def OpenKept (k u : KernelData) : Prop :=
  ∀ id after, u.openFiles.openFiles.get? id = some after →
    ∃ before, k.openFiles.openFiles.get? id = some before ∧ TargetKept before.target after.target

theorem OpenKept.refl (k : KernelData) : OpenKept k k :=
  fun _ file found => ⟨file, found, .refl _⟩

theorem OpenKept.trans {a b c : KernelData} (ab : OpenKept a b) (bc : OpenKept b c) :
    OpenKept a c := by
  intro id last found
  obtain ⟨mid, was, late⟩ := bc id last found
  obtain ⟨first, origin, early⟩ := ab id mid was
  exact ⟨first, origin, early.trans late⟩

theorem OpenKept.of_files {k u : KernelData} (kept : FilesKept k u) : OpenKept k u :=
  fun id after found =>
    let ⟨before, was, _, target⟩ := kept.opened id after found
    ⟨before, was, target⟩

theorem OpenKept.of_eq {k u : KernelData} (files : u.openFiles = k.openFiles) : OpenKept k u :=
  fun _ file found => ⟨file, files ▸ found, .refl _⟩

/-- A socket target is kept exactly. -/
theorem TargetKept.socket {before after : OpenTarget} {sock : SocketId}
    (kept : TargetKept before after) (target : after = .socket sock) : before = .socket sock := by
  rcases kept with same | ⟨_, _, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, _, bad, _⟩
  · exact same.symm.trans target
  all_goals (rw [target] at bad; cases bad)

/-- A KVM target is kept exactly. -/
theorem TargetKept.kvm {before after : OpenTarget} {o}
    (kept : TargetKept before after) (target : after = .driver (.kvm o)) :
    before = .driver (.kvm o) := by
  rcases kept with same | ⟨_, _, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, _, bad, _⟩
  · exact same.symm.trans target
  all_goals (rw [target] at bad; cases bad)

/-- No new task, and each task keeps its descriptor table. -/
def TasksKept (k u : KernelData) : Prop :=
  ∀ tid t, u.task? tid = some t → ∃ t0, k.task? tid = some t0 ∧ t.fileTable = t0.fileTable

theorem TasksKept.refl (k : KernelData) : TasksKept k k := fun _ t found => ⟨t, found, rfl⟩

theorem TasksKept.trans {a b c : KernelData} (ab : TasksKept a b) (bc : TasksKept b c) :
    TasksKept a c := by
  intro tid t found
  obtain ⟨mid, was, same⟩ := bc tid t found
  obtain ⟨first, origin, same'⟩ := ab tid mid was
  exact ⟨first, origin, same.trans same'⟩

theorem TasksKept.of_eq {k u : KernelData} (tasks : u.tasks = k.tasks) : TasksKept k u :=
  fun _ t found => ⟨t, by simpa only [KernelData.task?, tasks] using found, rfl⟩

/-- What a calm step keeps. -/
structure Keeps (T : FileTableId) (k u : KernelData) : Prop where
  nsm : u.drivers.nsmRequests = k.drivers.nsmRequests
  table : u.fileTable? T = k.fileTable? T
  files : OpenKept k u
  vms : u.drivers.kvm.vms = k.drivers.kvm.vms
  tasks : TasksKept k u
  /-- PID 1's task stays. -/
  init : ∀ t0, k.task? pid1 = some t0 → ∃ t, u.task? pid1 = some t

namespace Keeps

variable {T : FileTableId}

theorem refl (k : KernelData) : Keeps T k k := ⟨rfl, rfl, .refl k, rfl, .refl k, fun t0 h => ⟨t0, h⟩⟩

theorem trans {a b c : KernelData} (ab : Keeps T a b) (bc : Keeps T b c) : Keeps T a c :=
  ⟨bc.nsm.trans ab.nsm, bc.table.trans ab.table, ab.files.trans bc.files, bc.vms.trans ab.vms,
    ab.tasks.trans bc.tasks, fun t0 h => (ab.init t0 h).elim fun _ h1 => bc.init _ h1⟩

/-- A step that keeps the NSM log, the descriptor tables, the open descriptions, the VMs and the
tasks. -/
theorem of_eq {k u : KernelData} (nsm : u.drivers.nsmRequests = k.drivers.nsmRequests)
    (tables : u.fileTables = k.fileTables) (files : u.openFiles = k.openFiles)
    (vms : u.drivers.kvm.vms = k.drivers.kvm.vms) (tasks : u.tasks = k.tasks) : Keeps T k u :=
  ⟨nsm, by simp only [KernelData.fileTable?, tables], .of_eq files, vms, .of_eq tasks,
    fun t0 h => ⟨t0, by simpa only [KernelData.task?, tasks] using h⟩⟩

/-- A step that touches no task (ChildWalk's `Quiet`), with the NSM log and the VMs. -/
theorem of_quiet {k u : KernelData} (quiet : Quiet k u) (nsm : u.drivers.nsmRequests = k.drivers.nsmRequests)
    (vms : u.drivers.kvm.vms = k.drivers.kvm.vms) : Keeps T k u :=
  ⟨nsm, by simp only [KernelData.fileTable?, quiet.tables], .of_files quiet.files, vms,
    .of_eq quiet.tasks, fun t0 h => ⟨t0, by simpa only [KernelData.task?, quiet.tasks] using h⟩⟩

theorem setTask {k : KernelData} {tid : Tid} {old new : Task} (found : k.task? tid = some old)
    (table : new.fileTable = old.fileTable) : Keeps T k (k.setTask tid new) := by
  refine ⟨rfl, rfl, .refl _, rfl, ?_, fun t0 h => ?_⟩
  rotate_left
  · rw [task?_setTask]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨t0, h⟩
  intro other t got
  rw [task?_setTask] at got
  split at got
  · rename_i eq
    subst eq
    cases got
    exact ⟨old, found, table⟩
  · exact ⟨t, got, rfl⟩

theorem modifyTask (k : KernelData) (tid : Tid) (f : Task → Task)
    (table : ∀ t, (f t).fileTable = t.fileTable) : Keeps T k (k.modifyTask tid f) := by
  refine ⟨rfl, rfl, .refl _, rfl, ?_, fun t0 h => ?_⟩
  rotate_left
  · rw [task?_modifyTask]
    split
    · rename_i eq
      subst eq
      rw [h]
      exact ⟨_, rfl⟩
    · exact ⟨t0, h⟩
  intro other t got
  rw [task?_modifyTask] at got
  split at got
  · rename_i eq
    subst eq
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp got
    exact ⟨old, was, table old⟩
  · exact ⟨t, got, rfl⟩

theorem modifyProcess (k : KernelData) (pid : ProcessId) (f : Process → Process) :
    Keeps T k (k.modifyProcess pid f) := of_eq rfl rfl rfl rfl rfl

theorem openFiles (k : KernelData) (next : OpenFileTable)
    (kept : FilesKept k {k with openFiles := next}) : Keeps T k {k with openFiles := next} :=
  ⟨rfl, rfl, .of_files kept, rfl, .refl k, fun t0 h => ⟨t0, h⟩⟩

theorem modifyFileTable (k : KernelData) (id : FileTableId) (f : FileTable → FileTable)
    (other : id ≠ T) : Keeps T k (k.modifyFileTable id f) := by
  refine ⟨rfl, ?_, .refl _, rfl, .refl k, fun t0 h => ⟨t0, h⟩⟩
  simp only [KernelData.fileTable?, KernelData.modifyFileTable, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_modify]
  have ne : compare id T ≠ .eq := fun eq => other (Std.LawfulEqCmp.eq_of_compare eq)
  simp [ne]

theorem eraseTable (k : KernelData) (id : FileTableId) (other : id ≠ T) :
    Keeps T k {k with fileTables := k.fileTables.erase id} := by
  refine ⟨rfl, ?_, .refl _, rfl, .refl k, fun t0 h => ⟨t0, h⟩⟩
  simp only [KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase]
  have ne : compare id T ≠ .eq := fun eq => other (Std.LawfulEqCmp.eq_of_compare eq)
  simp [ne]

theorem pinned {k u : KernelData} (keeps : Keeps T k u) (pinned : Pinned T k) : Pinned T u := by
  intro id file sock found target
  obtain ⟨before, was, kept⟩ := keeps.files id file found
  obtain ⟨table, fd, entry, row, slot, eq⟩ :=
    pinned id before sock was (TargetKept.socket kept target)
  exact ⟨table, fd, entry, keeps.table.trans row, slot, eq⟩

theorem noKvm {k u : KernelData} (keeps : Keeps T k u) (clean : VM.NoKvm k) : VM.NoKvm u := by
  refine ⟨fun id file found o target => ?_, by rw [keeps.vms]; exact clean.vms⟩
  obtain ⟨before, was, kept⟩ := keeps.files id file found
  exact clean.files id before was o (TargetKept.kvm kept target)

end Keeps

/-- The kernel facts a calm step keeps: table `T` pins every socket, no KVM object, no task but
PID 1 uses table `T`, PID 1 is not selected, and PID 1's task exists with table `T`. -/
structure Fit (T : FileTableId) (k : KernelData) : Prop where
  pinned : Pinned T k
  clean : VM.NoKvm k
  own : ∀ tid t, tid ≠ pid1 → k.task? tid = some t → t.fileTable ≠ T
  cur : ∀ tid, k.current = some tid → tid ≠ pid1
  /-- PID 1's task exists, with table `T`. -/
  init : ∃ t, k.task? pid1 = some t ∧ t.fileTable = T

namespace Fit

variable {T : FileTableId}

theorem keeps {k u : KernelData} (fit : Fit T k) (keeps : Keeps T k u)
    (cur : ∀ tid, u.current = some tid → tid ≠ pid1) : Fit T u := by
  refine ⟨keeps.pinned fit.pinned, keeps.noKvm fit.clean, fun tid t child found => ?_, cur, ?_⟩
  rotate_left
  · obtain ⟨t0, h0, table⟩ := fit.init
    obtain ⟨t, h⟩ := keeps.init t0 h0
    obtain ⟨t1, was, same⟩ := keeps.tasks pid1 t h
    cases h0.symm.trans was
    exact ⟨t, h, same.trans table⟩
  obtain ⟨t0, was, same⟩ := keeps.tasks tid t found
  rw [same]
  exact fit.own tid t0 child was

theorem same {k u : KernelData} (fit : Fit T k) (keeps : Keeps T k u)
    (current : u.current = k.current) : Fit T u :=
  fit.keeps keeps (fun tid selected => fit.cur tid (current ▸ selected))

/-- The selected task's descriptor table is not `T`. -/
theorem table {k : KernelData} (fit : Fit T k) {tid : Tid} {t : Task}
    (current : k.current = some tid) (found : k.task? tid = some t) : t.fileTable ≠ T :=
  fit.own tid t (fit.cur tid current) found

theorem uncurrent {k u : KernelData} (fit : Fit T k) (keeps : Keeps T k u)
    (none : u.current = none) : Fit T u :=
  fit.keeps keeps (fun tid selected => by rw [none] at selected; cases selected)

end Fit

/-! ## The walker -/

/-- The events of `last` are those of `ctx` and silent ones. -/
def Emits (ctx last : Context) : Prop :=
  ∃ more, last.events = ctx.events ++ more ∧ Silent more

theorem Emits.refl (ctx : Context) : Emits ctx ctx := ⟨[], by simp, .nil⟩

theorem Emits.of_eq {ctx last : Context} (same : last.events = ctx.events) : Emits ctx last :=
  ⟨[], by simp [same], .nil⟩

theorem Emits.trans {a b c : Context} (ab : Emits a b) (bc : Emits b c) : Emits a c := by
  obtain ⟨m1, e1, s1⟩ := ab
  obtain ⟨m2, e2, s2⟩ := bc
  exact ⟨m1 ++ m2, by rw [e2, e1, List.append_assoc], s1.append s2⟩

/-- Every successful run of `op` from a `Fit` kernel ends `Fit`, keeps `Keeps` and appends only
silent events. -/
def Calm (T : FileTableId) {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx v last}, Fit T ctx.kernel → op.run ctx = .ok (v, last) →
    Fit T last.kernel ∧ Keeps T ctx.kernel last.kernel ∧ Emits ctx last

/-- The same, for a step of a handler that read the kernel `o` earlier. -/
def CalmFrom (T : FileTableId) (o : KernelData) {α : Type} (op : SysM α) : Prop :=
  Fit T o → ∀ {ctx v last}, Fit T ctx.kernel → Keeps T o ctx.kernel →
    op.run ctx = .ok (v, last) → Fit T last.kernel ∧ Keeps T o last.kernel ∧ Emits ctx last

namespace Calm

variable {T : FileTableId}

theorem bind {α β : Type} {a : SysM α} {f : α → SysM β}
    (first : Calm T a) (rest : ∀ x, Calm T (f x)) : Calm T (a >>= f) := by
  intro ctx v last held ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  obtain ⟨g1, k1, e1⟩ := first held left
  obtain ⟨g2, k2, e2⟩ := rest x g1 right
  exact ⟨g2, k1.trans k2, e1.trans e2⟩

theorem ret {α : Type} (x : α) : Calm T (pure x : SysM α) := by
  rintro ctx _ _ held ⟨⟩
  exact ⟨held, .refl _, .refl _⟩

theorem stop {α : Type} (err : Stop) : Calm T (throw err : SysM α) := by
  rintro _ _ _ _ ⟨⟩

theorem getState : Calm T (get : SysM Context) := by
  rintro ctx _ _ held ⟨⟩
  exact ⟨held, .refl _, .refl _⟩

theorem answer : Calm T readAnswer := by
  rintro ⟨k, answers, events, failed, cpu⟩ _ _ held ran
  cases answers <;> cases ran
  exact ⟨held, .refl _, .refl _⟩

theorem branch {α : Type} (c : Prop) [Decidable c] (yes no : SysM α) (left : Calm T yes)
    (right : Calm T no) : Calm T (if c then yes else no) := by
  split <;> assumption

theorem update (f : KernelData → KernelData)
    (frame : ∀ k, Fit T k → Fit T (f k) ∧ Keeps T k (f k)) : Calm T (modifyKernel f) := by
  rintro ctx _ _ held ⟨⟩
  obtain ⟨g, k⟩ := frame ctx.kernel held
  exact ⟨g, k, .of_eq rfl⟩

/-- A kernel update that keeps the selected task. -/
theorem update_same (f : KernelData → KernelData) (current : ∀ k, (f k).current = k.current)
    (frame : ∀ k, Fit T k → Keeps T k (f k)) : Calm T (modifyKernel f) :=
  update f fun k fit => ⟨fit.same (frame k fit) (current k), frame k fit⟩

/-- One structural step of a walk. -/
macro "calm_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Calm.getState
  | with_reducible exact Calm.answer
  | with_reducible apply Calm.ret
  | with_reducible apply Calm.stop
  | with_reducible refine Calm.bind ?_ (fun _ => ?_)
  | with_reducible apply Calm.branch
  | split)

theorem current : Calm T getCurrent := by unfold getCurrent; repeat' calm_step
theorem task : Calm T getCurrentTask := by unfold getCurrentTask; repeat' calm_step
theorem space : Calm T getAddressSpace := by unfold getAddressSpace; repeat' calm_step
theorem process : Calm T getProcess := by unfold getProcess; repeat' calm_step
theorem table : Calm T getFileTable := by unfold getFileTable; repeat' calm_step
theorem entry : Calm T getSyscallEntry := by
  unfold getSyscallEntry
  repeat' first | with_reducible exact task | calm_step
theorem errors (es : List Errno) : Calm T (readErrorAnswer? es) := by
  unfold readErrorAnswer?; repeat' calm_step
theorem required {α : Type} (r : Recorded α) (fact : MissingFact) : Calm T (r.require fact) := by
  unfold Recorded.require liftRequire
  repeat' calm_step

/-- An update of the selected task that keeps its descriptor table. -/
theorem modify_current (f : Task → Task) (table : ∀ t, (f t).fileTable = t.fileTable) :
    Calm T (modifyCurrentTask f) := by
  intro ctx value last held ran
  obtain ⟨tid, task, current, found, kernel⟩ := run_modifyCurrentTask ran
  have keeps : Keeps T ctx.kernel (ctx.kernel.setTask tid (f task)) :=
    Keeps.setTask found (table task)
  have events : last.events = ctx.events := by
    unfold modifyCurrentTask at ran
    obtain ⟨_, c1, first, rest1⟩ := run_bind_ok ran
    obtain ⟨eq1, _⟩ := run_getCurrent first
    subst eq1
    obtain ⟨_, c2, second, rest2⟩ := run_bind_ok rest1
    obtain ⟨eq2, _⟩ := run_getCurrentTask second
    subst eq2
    cases rest2
    rfl
  rw [kernel]
  exact ⟨held.same keeps rfl, keeps, .of_eq events⟩

/-- A handler parks its caller on a wait. -/
theorem blocking (wait : Wait) : Calm T (block wait) := by
  unfold block
  refine bind entry (fun e => ?_)
  refine bind ?_ (fun _ => ret _)
  apply modify_current
  intro
  rfl

/-- A loop over a list whose every step is calm. -/
theorem loop {α β : Type} (items : List α) (init : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x ∈ items, ∀ b, Calm T (f x b)) : Calm T (forIn items init f) := by
  induction items generalizing init with
  | nil => exact ret init
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine bind (each x (List.mem_cons_self ..) init) (fun step => ?_)
    cases step with
    | done b => exact ret b
    | yield b => exact ih b (fun y mem => each y (List.mem_cons_of_mem _ mem))

theorem grow_frame (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    Keeps T k (StackGrowth.grow k id start count permissions kind) ∧
      (StackGrowth.grow k id start count permissions kind).current = k.current := by
  have quiet := Quiet.grow k id start count permissions kind
  refine ⟨.of_quiet quiet ?_ ?_, quiet.current⟩ <;>
  · unfold StackGrowth.grow
    split
    · rfl
    · rfl

/-- A call whose copies may grow a stack runs again on the grown kernel. -/
theorem growing {α : Type} {body : SysM α} (keeps : Calm T body) : Calm T (growingStacks body) := by
  intro ctx v next held ran
  obtain ⟨origin, hOrigin⟩ : ∃ origin, origin = ctx.kernel := ⟨_, rfl⟩
  rw [← hOrigin]
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  have start : Fit T ctx.kernel ∧ Keeps T origin ctx.kernel := by
    subst hOrigin; exact ⟨held, .refl _⟩
  clear hOrigin
  generalize ctx.kernel = state at ran start
  generalize ctx.answers = answers at ran
  clear fuelEq held
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · exact ih _ ⟨start.1.same (grow_frame (T := T) ..).1 (grow_frame (T := T) ..).2,
          start.2.trans (grow_frame ..).1⟩ _ ran
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      obtain ⟨g, k, e⟩ := keeps start.1 accepted
      exact ⟨g, start.2.trans k, e⟩
    · contradiction

end Calm

namespace CalmFrom

variable {T : FileTableId} {o : KernelData}

theorem of_calm {α : Type} {op : SysM α} (run : Calm T op) : CalmFrom T o op := by
  intro _ ctx v last held prior ran
  obtain ⟨g, k, e⟩ := run held ran
  exact ⟨g, prior.trans k, e⟩

theorem seq {α β : Type} {op : SysM α} {f : α → SysM β}
    (first : CalmFrom T o op) (next : ∀ v, CalmFrom T o (f v)) : CalmFrom T o (op >>= f) := by
  intro origin ctx last value held prior ran
  obtain ⟨v, mid, read, rest⟩ := run_bind_ok ran
  obtain ⟨g1, k1, e1⟩ := first origin held prior read
  obtain ⟨g2, k2, e2⟩ := next v origin g1 k1 rest
  exact ⟨g2, k2, e1.trans e2⟩

theorem getContext {α : Type} (f : Context → SysM α)
    (next : ∀ ctx, Fit T ctx.kernel → Keeps T o ctx.kernel → CalmFrom T o (f ctx)) :
    CalmFrom T o (get >>= f) :=
  fun origin {ctx _ _} held prior ran =>
    next ctx held prior origin held prior
      (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

theorem set {u : KernelData} (frame : Fit T o → Fit T u ∧ Keeps T o u) :
    CalmFrom T o (setKernel u) := by
  rintro origin _ _ _ _ _ ⟨⟩
  obtain ⟨g, k⟩ := frame origin
  exact ⟨g, k, .of_eq rfl⟩

/-- An emitting transition computed from the earlier kernel `o`. -/
theorem emit (r : Except Stop (KernelData × List Event))
    (frame : Fit T o → ∀ u es, r = .ok (u, es) → Fit T u ∧ Keeps T o u ∧ Silent es) :
    CalmFrom T o (setKernelAndEmit r) := by
  intro origin ctx v last _ _ ran
  unfold setKernelAndEmit at ran
  cases r with
  | error err => cases ran
  | ok pair =>
    obtain ⟨u, es⟩ := pair
    cases ran
    obtain ⟨g, k, s⟩ := frame origin u es rfl
    exact ⟨g, k, es, rfl, s⟩

theorem branch {α : Type} (c : Prop) [Decidable c] (yes no : SysM α)
    (left : CalmFrom T o yes) (right : CalmFrom T o no) : CalmFrom T o (if c then yes else no) := by
  split <;> assumption

/-- A handler whose every step is carried from its own starting kernel. -/
theorem calm {α : Type} {op : SysM α} (carried : ∀ k, CalmFrom T k op) : Calm T op :=
  fun {ctx _ _} held ran => carried ctx.kernel held held (.refl _) ran

end CalmFrom

/-! ## Results -/

/-- A calm handler run from a `Fit` kernel gives a result with no socket output and the NSM log
kept. -/
theorem Calm.result {T : FileTableId} {k : KernelData} {answers : List Answer} {cpu : CpuInfo}
    {body : SysM Outcome} {r : Result} (calm : Calm T body) (fit : Fit T k)
    (done : runOutcome k answers body cpu = .ok r) :
    r.events.filterMap installed.vsock.output = [] ∧ r.kernel.drivers.nsmRequests = k.drivers.nsmRequests := by
  unfold runOutcome at done
  cases eq : body.run { kernel := k, answers := answers, cpu := cpu } with
  | error stop => rw [eq] at done; cases done
  | ok pair =>
    obtain ⟨out, ctx⟩ := pair
    rw [eq] at done
    obtain ⟨_, keeps, more, events, quiet⟩ := calm fit eq
    have result : r = { outcome := out, kernel := ctx.kernel, events := ctx.events } := by
      rw [show ∀ (x : Outcome × Context) (f : Outcome × Context → Except Stop Result),
        (Except.ok x >>= f) = f x from fun _ _ => rfl] at done
      dsimp only at done
      split at done
      · first
          | cases done
          | simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at done
      · cases done; rfl
    subst result
    refine ⟨?_, keeps.nsm⟩
    dsimp only
    rw [events]
    exact quiet.output

end ProvableZdr.Gate.Proof.Sub.ChildFit
