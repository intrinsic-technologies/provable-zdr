import ProvableZdr.Gate.LinuxLemmas.ExecveTrace
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.Logs
import ProvableZdr.Gate.Proof.Sub.ChildFit.Pieces
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers

/-!
# Piece F: the child's `execve` emits no socket output and keeps the NSM log

`execve` 59 of a gate child reads up to the point of no return (path, file, strings, loader
choices) and writes only an rseq refresh on its caller. It then completes alone in its group
(`Execve.complete`): it retasks the caller, runs the robust-list cleanup, and either dies
(`Exit.fatal`, `FatalCalm`) or installs the new image under a fresh descriptor table and releases
the old one (`KernelData.releaseDeparted`). That release drops the child's close-on-exec copies of
the session socket; with table `T` (PID 1's) naming every socket description it emits nothing
(`release_departed`).

The install gives the caller a new descriptor table, so the step is not `Keeps` (each task keeps
its table). `Hush T S op` asks less: from a `Fit` kernel satisfying `S`, a run ends `Fit`, keeps
the NSM log and appends silent events (`Trail`). That is all `QuietResult` needs; the dispatch
wrapper's tail is `Calm` (`DispatchCalm`).
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildAssembly
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk Execs
open ProvableZdr.Gate.Proof.Sub.ChildFit
open ProvableZdr.Gate.Proof.Extra.EngineReplay (QuietResult)
open scoped LinuxUserProofs.VM.FileTableOrder

variable {T : FileTableId}

/-- Release outputs depend on the starting kernel only through its sockets. -/
theorem silent_release {K C u : KernelData} (same : K.sockets = C.sockets)
    (silent : Silent (KernelData.releaseOutputs K u)) : Silent (KernelData.releaseOutputs C u) := by
  rw [← KernelData.releaseOutputs_congr same]; exact silent

/-! ## The weaker walker -/

/-- From `ctx` to `c`: `Fit` at `c`, the NSM log kept, and only silent events appended. -/
def Trail (T : FileTableId) (ctx c : Context) : Prop :=
  Fit T c.kernel ∧ c.kernel.drivers.nsmRequests = ctx.kernel.drivers.nsmRequests ∧ Emits ctx c

namespace Trail

theorem trans {a b c : Context} (ab : Trail T a b) (bc : Trail T b c) : Trail T a c :=
  ⟨bc.1, bc.2.1.trans ab.2.1, ab.2.2.trans bc.2.2⟩

theorem calm {α : Type} {op : SysM α} {ctx c c' : Context} {x : α} (trail : Trail T ctx c)
    (calm : Calm T op) (ran : op.run c = .ok (x, c')) : Trail T ctx c' := by
  obtain ⟨fit, keeps, emits⟩ := calm trail.1 ran
  exact trail.trans ⟨fit, keeps.nsm, emits⟩

theorem reads {α : Type} {op : SysM α} {ctx c c' : Context} {x : α} (trail : Trail T ctx c)
    (reads : Reads op) (logs : Logs op) (ran : op.run c = .ok (x, c')) :
    Trail T ctx c' ∧ c'.kernel = c.kernel :=
  ⟨trail.calm (Calm.of_reads reads logs) ran, reads ran⟩

end Trail

/-- From a `Fit` kernel that satisfies `S`, every successful run of `op` ends `Fit`, keeps the NSM
log and appends only silent events. -/
def Hush (T : FileTableId) (S : KernelData → Prop) {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx v last}, Fit T ctx.kernel → S ctx.kernel → op.run ctx = .ok (v, last) → Trail T ctx last

namespace Hush

variable {S : KernelData → Prop}

/-- A call whose copies may grow a stack, from kernels `S` that a growth keeps. -/
theorem growing {α : Type} {body : SysM α}
    (grows : ∀ k id start count permissions kind, S k →
      S (StackGrowth.grow k id start count permissions kind))
    (inner : Hush T S body) : Hush T S (growingStacks body) := by
  intro ctx v next fit held ran
  obtain ⟨origin, hOrigin⟩ : ∃ origin, origin = ctx.kernel := ⟨_, rfl⟩
  suffices h : Fit T next.kernel ∧ next.kernel.drivers.nsmRequests = origin.drivers.nsmRequests ∧
      Emits ctx next by
    subst hOrigin; exact h
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  have start : Fit T ctx.kernel ∧ S ctx.kernel ∧ ctx.kernel.drivers.nsmRequests = origin.drivers.nsmRequests := by
    subst hOrigin; exact ⟨fit, held, rfl⟩
  clear hOrigin
  generalize ctx.kernel = state at ran start
  generalize ctx.answers = answers at ran
  clear fuelEq fit held
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · exact ih _ ⟨start.1.same (Calm.grow_frame (T := T) ..).1 (Calm.grow_frame (T := T) ..).2,
          grows _ _ _ _ _ _ start.2.1,
          ((Calm.grow_frame (T := T) ..).1.nsm).trans start.2.2⟩ _ ran
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      obtain ⟨g, nsm, e⟩ := inner start.1 start.2.1 accepted
      exact ⟨g, nsm.trans start.2.2, e⟩
    · contradiction

/-- The catalog's return wrapper: its tail is calm (`DispatchCalm`). -/
theorem dispatch (calmTail : DispatchCalm) {body : SysM Outcome} (inner : Hush T S body) :
    Hush T S (withDriverReleaseOnReturn body) := by
  intro ctx v last fit held ran
  unfold withDriverReleaseOnReturn at ran
  obtain ⟨o, mid, first, rest⟩ := run_bind_ok ran
  have trail := inner fit held first
  have tail : (withDriverReleaseOnReturn (pure o)).run mid = .ok (v, last) := by
    unfold withDriverReleaseOnReturn
    first
      | exact rest
      | simpa only [StateT.run_bind, StateT.run_pure, pure_bind] using rest
  exact trail.calm (calmTail T (pure o) (Calm.ret o)) tail

end Hush

/-- A body that is `Hush` from its starting kernel gives a result with no socket output and the
NSM log kept. -/
theorem quiet_of_hush {S : KernelData → Prop} {k : KernelData} {answers : List Answer}
    {cpu : CpuInfo} {body : SysM Outcome} {r : Result} (hush : Hush T S body) (fit : Fit T k)
    (held : S k) (done : runOutcome k answers body cpu = .ok r) :
    r.events.filterMap installed.vsock.output = [] ∧ r.kernel.drivers.nsmRequests = k.drivers.nsmRequests := by
  unfold runOutcome at done
  cases eq : body.run { kernel := k, answers := answers, cpu := cpu } with
  | error stop => rw [eq] at done; cases done
  | ok pair =>
    obtain ⟨out, ctx⟩ := pair
    rw [eq] at done
    obtain ⟨_, nsm, more, events, quiet⟩ := hush fit held eq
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
    refine ⟨?_, nsm⟩
    dsimp only
    rw [events]
    exact quiet.output

/-! ## `execve`'s reads leave the events -/

/-- A step that keeps the kernel and the log leaves the events. -/
theorem Logs.of_calm {α : Type} {op : SysM α} (calm : LinuxLemmas.Execve.Trace.Calm op) : Logs op :=
  fun ran => congrArg Prod.snd (calm ran)

/-! ## The commit -/

/-- The caller's task replaced through an erase and an insert, keeping its descriptor table. -/
theorem Keeps.retask {k u : KernelData} {tid : Tid} {old new : Task} (found : k.task? tid = some old)
    (table : new.fileTable = old.fileTable) (nsm : u.drivers.nsmRequests = k.drivers.nsmRequests)
    (tables : u.fileTables = k.fileTables) (files : u.openFiles = k.openFiles)
    (vms : u.drivers.kvm.vms = k.drivers.kvm.vms) (tasks : u.tasks = (k.tasks.erase tid).insert tid new) :
    Keeps T k u := by
  have lookup (x : Tid) : u.task? x = if tid = x then some new else k.task? x := by
    simp only [KernelData.task?, tasks, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase, tid_compare_eq]
    split
    · rfl
    · rfl
  refine ⟨nsm, by simp only [KernelData.fileTable?, tables], .of_eq files, vms,
    fun x t got => ?_, fun t0 h => ?_⟩
  · rw [lookup] at got
    split at got
    · rename_i same
      subst same
      cases got
      exact ⟨old, found, table⟩
    · exact ⟨t, got, rfl⟩
  · rw [lookup]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨t0, h⟩

/-- What the commit keeps after its first write, for a caller `tid` of group `p`: the caller
selected and still of group `p`, PID 1 of group `p1`, and table `T` present. -/
structure Placed (T : FileTableId) (tid : Tid) (p p1 : ProcessId) (g : KernelData) : Prop where
  current : g.current = some tid
  caller : ∀ t, g.task? tid = some t → t.process = p
  init : ∀ t, g.task? pid1 = some t → t.process = p1
  table : (g.fileTable? T).isSome = true

namespace Placed

variable {tid : Tid} {p p1 : ProcessId}

theorem store {k u : KernelData} (placed : Placed T tid p p1 k)
    (edits : KernelFrame.StoreEdits k u) : Placed T tid p p1 u := by
  obtain ⟨_, tables, _, _, tasks, current⟩ := store_fields edits
  have lookup (x : Tid) : u.task? x = k.task? x := by simp only [KernelData.task?, tasks]
  refine ⟨current.trans placed.current, fun t got => placed.caller t ((lookup _).symm.trans got),
    fun t got => placed.init t ((lookup _).symm.trans got), ?_⟩
  simp only [KernelData.fileTable?, tables]
  exact placed.table

theorem modifyTask {k : KernelData} (placed : Placed T tid p p1 k) (x : Tid) (f : Task → Task)
    (process : ∀ t, (f t).process = t.process) : Placed T tid p p1 (k.modifyTask x f) := by
  have kept : ∀ y t, (k.modifyTask x f).task? y = some t →
      ∃ t0, k.task? y = some t0 ∧ t.process = t0.process := by
    intro y t got
    rw [task?_modifyTask] at got
    split at got
    · rename_i eq
      subst eq
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp got
      exact ⟨old, was, process old⟩
    · exact ⟨t, got, rfl⟩
  refine ⟨placed.current, fun t got => ?_, fun t got => ?_, placed.table⟩
  · obtain ⟨t0, was, same⟩ := kept _ t got
    exact same.trans (placed.caller t0 was)
  · obtain ⟨t0, was, same⟩ := kept _ t got
    exact same.trans (placed.init t0 was)

theorem setTask {k : KernelData} (placed : Placed T tid p p1 k) {x : Tid} {t0 : Task}
    (found : k.task? x = some t0) (new : Task) (process : new.process = t0.process) :
    Placed T tid p p1 (k.setTask x new) := by
  have kept : ∀ y t, (k.setTask x new).task? y = some t →
      ∃ t1, k.task? y = some t1 ∧ t.process = t1.process := by
    intro y t got
    rw [task?_setTask] at got
    split at got
    · rename_i eq
      subst eq
      cases got
      exact ⟨t0, found, process⟩
    · exact ⟨t, got, rfl⟩
  refine ⟨placed.current, fun t got => ?_, fun t got => ?_, placed.table⟩
  · obtain ⟨t1, was, same⟩ := kept _ t got
    exact same.trans (placed.caller t1 was)
  · obtain ⟨t1, was, same⟩ := kept _ t got
    exact same.trans (placed.init t1 was)

end Placed

/-- The kernel the install builds before the release: a new task for the caller under a fresh
descriptor table. Table `T` is untouched, so `Fit` holds. -/
theorem fit_installed {g u : KernelData} {leader : Tid} {fresh : Task} {table : FileTable}
    (fit : Fit T g) (child : leader ≠ pid1) (tabled : (g.fileTable? T).isSome = true)
    (tasks : u.tasks = g.tasks.insert leader fresh)
    (tables : u.fileTables = g.fileTables.insert fresh.fileTable table)
    (files : u.openFiles = g.openFiles) (kvm : u.drivers.kvm = g.drivers.kvm) (current : u.current = g.current)
    (above : fresh.fileTable.val = 1 + g.fileTables.foldl (fun n id _ => max n id.val) 0) :
    Fit T u := by
  obtain ⟨tb, found⟩ := Option.isSome_iff_exists.mp tabled
  have below := table_below_fold g T tb found
  have ne : fresh.fileTable ≠ T := by
    intro eq
    rw [eq] at above
    omega
  have tableT : u.fileTable? T = g.fileTable? T := by
    simp only [KernelData.fileTable?, tables, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert]
    rw [if_neg (fun eq => ne (Std.LawfulEqCmp.eq_of_compare eq))]
  have lookup (x : Tid) : u.task? x = if leader = x then some fresh else g.task? x := by
    simp only [KernelData.task?, tasks, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert, tid_compare_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro id file sock got target
    rw [files] at got
    obtain ⟨tb', fd, entry, row, slot, eq⟩ := fit.pinned id file sock got target
    exact ⟨tb', fd, entry, tableT.trans row, slot, eq⟩
  · exact ⟨fun id file got o => fit.clean.files id file (files ▸ got) o,
      by rw [kvm]; exact fit.clean.vms⟩
  · intro x t other got
    rw [lookup] at got
    split at got
    · cases got
      exact ne
    · exact fit.own x t other got
  · intro x selected
    rw [current] at selected
    exact fit.cur x selected
  · obtain ⟨t, got, tbl⟩ := fit.init
    exact ⟨t, by rw [lookup, if_neg child]; exact got, tbl⟩

/-- A loader failure past the point of no return: a silent `execLoaderDeath` event, then the
group's fatal exit (`FatalCalm`), for a caller of group `pid` with PID 1 elsewhere. -/
theorem fatal_hush (fatal : FatalCalm) (file : FileId) {pid : ProcessId} :
    Hush T (fun g => (∀ t, g.currentTask? = some t → t.process = pid) ∧
        ∀ t, g.task? pid1 = some t → t.process ≠ pid)
      ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file) := by
  intro ctx v last fit held ran
  obtain ⟨isPid, apart⟩ := held
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.fatal))))
  intro ran
  obtain ⟨running, c1, gotTask, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, cur⟩ := run_getCurrentTask gotTask
  rw [eq1] at ran
  have same := isPid running cur
  obtain ⟨_, c2, logged, ran⟩ := run_bind_ok ran
  cases logged
  obtain ⟨_, c3, cleared, ran⟩ := run_bind_ok ran
  cases cleared
  have step : Keeps T ctx.kernel (ctx.kernel.clearUnkillable running.process) ∧
      (ctx.kernel.clearUnkillable running.process).tasks = ctx.kernel.tasks ∧
      (ctx.kernel.clearUnkillable running.process).current = ctx.kernel.current := by
    unfold KernelData.clearUnkillable
    split
    · exact ⟨Keeps.modifyProcess _ _ _, rfl, rfl⟩
    · exact ⟨.refl _, rfl, rfl⟩
  obtain ⟨keeps, tasks, current⟩ := step
  obtain ⟨fit', keeps', emits'⟩ := fatal T running.process _ (fit.same keeps current)
    (fun t got => by
      rw [same]
      exact apart t (by simpa only [KernelData.task?, tasks] using got)) ran
  exact ⟨fit', keeps'.nsm.trans keeps.nsm,
    Emits.trans ⟨[.execLoaderDeath running.process file], rfl, Silent.single (fun _ _ => nofun)⟩
      emits'⟩

set_option maxHeartbeats 3200000 in
/-- `Execve.complete` for a caller other than PID 1 that leads its group, with PID 1 in another
group: the retask and the cleanup are calm, a loader failure is the group's fatal exit, and the
install builds a `Fit` kernel whose release of the caller's old resources is silent. -/
theorem complete_hush (fatal : FatalCalm) {k1 : KernelData} {tid : Tid} {task init : Task}
    {work : PendingExec} (current : k1.current = some tid) (found : k1.task? tid = some task)
    (child : tid ≠ pid1) (leader : task.process.leaderTid = tid)
    (initFound : k1.task? pid1 = some init) (apart : init.process ≠ task.process)
    (tabled : (k1.fileTable? T).isSome = true) :
    Hush T (fun g => g = k1) (Execve.complete work) := by
  intro ctx v last fit atK ran
  subst atK
  have differs : task.fileTable ≠ T := fit.own tid task child found
  unfold Execve.complete at ran
  obtain ⟨caller, c1, gotCurrent, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, selected⟩ := run_getCurrent gotCurrent
  rw [eq1] at ran
  clear eq1 gotCurrent c1
  have e1 : caller = tid := Option.some.inj (selected.symm.trans current)
  rw [e1] at ran
  obtain ⟨running, c2, gotTask, ran⟩ := run_bind_ok ran
  obtain ⟨eq2, cur⟩ := run_getCurrentTask gotTask
  rw [eq2] at ran
  clear eq2 gotTask c2
  have e2 : running = task := by
    simpa [KernelData.currentTask?, current, found] using cur.symm
  rw [e2] at ran
  have ran := Transfers.run_get_bind ran
  try dsimp only at ran
  have ran := Walk.run_unless ran
  simp only [leader, beq_self_eq_true, ite_true] at ran
  obtain ⟨_, c3, set, ran⟩ := run_bind_ok ran
  have tasks3 : c3.kernel.tasks =
      (ctx.kernel.tasks.erase tid).insert tid { task with threadOrder := 0 } := by
    cases set; rfl
  have keeps3 : Keeps T ctx.kernel c3.kernel :=
    Keeps.retask (new := { task with threadOrder := 0 }) found rfl (by cases set; rfl)
      (by cases set; rfl) (by cases set; rfl) (by cases set; rfl) tasks3
  have current3 : c3.kernel.current = some tid := by cases set; rfl
  have trail3 : Trail T ctx c3 :=
    ⟨fit.keeps keeps3 (fun x selected => by
      rw [current3] at selected
      cases selected
      exact child), keeps3.nsm, .of_eq (by cases set; rfl)⟩
  have lookup3 (x : Tid) : c3.kernel.task? x =
      if tid = x then some { task with threadOrder := 0 } else ctx.kernel.task? x := by
    simp only [KernelData.task?, tasks3, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase, tid_compare_eq]
    split
    · rfl
    · rfl
  have placed3 : Placed T tid task.process init.process c3.kernel := by
    refine ⟨current3, fun t got => ?_, fun t got => ?_, ?_⟩
    · rw [lookup3, if_pos rfl] at got
      cases got
      rfl
    · rw [lookup3, if_neg child] at got
      obtain rfl := Option.some.inj (initFound.symm.trans got)
      rfl
    · have tables : c3.kernel.fileTables = ctx.kernel.fileTables := by cases set; rfl
      simp only [KernelData.fileTable?, tables]
      exact tabled
  obtain ⟨_, c4, cleaned, ran⟩ := run_bind_ok ran
  obtain ⟨fit4, keeps4, emits4, _, placed4⟩ :=
    Calm.cleanup_keeps (Placed T tid task.process init.process)
      (fun placed edits => placed.store edits)
      (fun {g} x placed => by
        obtain ⟨f, kept, eq⟩ := wakeWaiter_fields g x
        rw [eq]
        exact placed.modifyTask x f (fun t => (kept t).2))
      _ _ _ trail3.1 placed3 cleaned
  have trail4 : Trail T ctx c4 := trail3.trans ⟨fit4, keeps4.nsm, emits4⟩
  obtain ⟨_, c5, modded, ran⟩ := run_bind_ok ran
  have trail5 := trail4.calm (Calm.modify_current
    (fun t => Rseq.clear { t with robustHead := 0, clearChildTid := 0 }) (fun _ => rfl)) modded
  obtain ⟨tid', task4, cur4, found4, kernel5⟩ := run_modifyCurrentTask modded
  have e4 : tid' = tid := Option.some.inj (cur4.symm.trans placed4.current)
  rw [e4] at found4 kernel5
  have placed5 : Placed T tid task.process init.process c5.kernel := by
    rw [kernel5]
    exact placed4.setTask found4 _ rfl
  have fatalHere : ∀ {c : Context} {o : Outcome} {file : FileId}, Trail T ctx c →
      Placed T tid task.process init.process c.kernel →
      ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run c =
        .ok (o, last) → Trail T ctx last := by
    intro c o file trail placed ran
    refine trail.trans (fatal_hush fatal file (pid := task.process) trail.1 ⟨?_, ?_⟩ ran)
    · intro t got
      simp only [KernelData.currentTask?, placed.current, Option.bind_some] at got
      exact placed.caller t got
    · intro t got same
      exact apart ((placed.init t got).symm.trans same)
  cases work with
  | killed file _ =>
    dsimp only at ran
    exact fatalHere trail5 placed5 ran
  | install file executable input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed, c6, asked, ran⟩ := run_bind_ok ran
    obtain ⟨trail6, same6⟩ := trail5.reads (reads_allocationFailed _)
      (Logs.of_calm (LinuxLemmas.Execve.Trace.Calm.readIfNext _)) asked
    have placed6 : Placed T tid task.process init.process c6.kernel := same6 ▸ placed5
    cases failed with
    | true =>
      simp only [ite_true] at ran
      exact fatalHere trail6 placed6 ran
    | false =>
      simp only [Bool.false_eq_true, ite_false] at ran
      have ran := Transfers.run_get_bind ran
      obtain ⟨files, c7, gotTable, ran⟩ := run_bind_ok ran
      obtain ⟨eq7, _⟩ := Transfers.run_getFileTable gotTable
      rw [eq7] at ran
      obtain ⟨proc, c8, gotProc, ran⟩ := run_bind_ok ran
      obtain ⟨trail8, same8⟩ := trail6.reads reads_getProcess Logs.process gotProc
      obtain ⟨cur9, c9, gotCur, ran⟩ := run_bind_ok ran
      obtain ⟨eq9, _⟩ := run_getCurrentTask gotCur
      rw [eq9] at ran
      obtain ⟨u, c10, lifted, ran10⟩ := run_bind_ok ran
      have released := KernelData.releaseDepartedE_of_ok (run_liftM_gap_ok lifted).1
      obtain ⟨_, same10⟩ := run_liftM_gap_ok lifted
      subst same10
      obtain ⟨_, c11, setRun, tail⟩ := run_bind_ok ran10
      rw [setReleased_run] at setRun
      cases setRun
      cases tail
      have go := fun fitb => release_departed (T := T) fitb differs released
      obtain ⟨fit10, keeps10, _, silent⟩ := go (fit_installed trail6.1 child placed6.table
        (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl))
      refine trail8.trans ⟨fit10, ?_, _, rfl, silent_release (by rw [same8]) silent⟩
      rw [keeps10.nsm, same8]

/-! ## `execve` -/

set_option maxHeartbeats 3200000 in
/-- `execve` by a caller other than PID 1 that leads its group and is alone in it, with PID 1 in
another group, from the kernel `k0` the handler starts in. -/
theorem execute_hush (fatal : FatalCalm) {k0 : KernelData} {tid : Tid} {task init : Task}
    {raw : RawArguments} (current : k0.current = some tid) (found : k0.task? tid = some task)
    (child : tid ≠ pid1) (leader : task.process.leaderTid = tid)
    (only : ∀ other t, k0.task? other = some t → other = tid ∨ other = pid1)
    (initFound : k0.task? pid1 = some init) (apart : init.process ≠ task.process)
    (tabled : (k0.fileTable? T).isSome = true) :
    Hush T (fun g => g = k0) (Execve.execute raw) := by
  have currentTask0 : ∀ g, g = k0 → g.currentTask? = some task := by
    rintro g rfl
    simp [KernelData.currentTask?, current, found]
  have current1 : ∀ g, g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) → g.current = some tid := by
    rintro g rfl
    exact current
  have leaf : ∀ work, Hush T (fun g => g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)))
      (Execve.complete work) := by
    intro work
    have found1 : (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? tid =
        some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by rw [task?_setTask, if_pos rfl]
    have initFound1 : (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? pid1 = some init := by
      rw [task?_setTask, if_neg child]
      exact initFound
    intro ctx v last fit held ran
    exact complete_hush (k1 := k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)))
      (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (work := work) fatal current found1 child leader
      initFound1 apart tabled fit held ran
  have alone : ∀ other t, k0.task? other = some t → t.process = task.process → other = tid := by
    intro other t got same
    rcases only other t got with mine | isInit
    · exact mine
    · subst isInit
      obtain rfl : init = t := Option.some.inj (initFound.symm.trans got)
      exact (apart same).elim
  have peersEmpty : ((k0.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty =
      true := by
    rw [List.isEmpty_iff, List.filter_eq_nil_iff]
    rintro ⟨a, b⟩ mem
    unfold KernelData.threadsInOrder at mem
    obtain ⟨listed, grouped⟩ := List.mem_filter.mp (List.mem_mergeSort.mp mem)
    have was : k0.task? a = some b := by
      simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
    have same : b.process = task.process := by simpa using grouped
    simp [alone a b was same]
  have setRow (t' : Task) (table : t'.fileTable = task.fileTable) {c last : Context}
      (fit : Fit T c.kernel) (held : c.kernel = k0) (kernel : last.kernel = k0.setTask tid t')
      (events : last.events = c.events) : Trail T c last := by
    have keeps : Keeps T k0 (k0.setTask tid t') := Keeps.setTask found table
    rw [held] at fit
    refine ⟨?_, ?_, .of_eq events⟩
    · rw [kernel]; exact fit.same keeps rfl
    · rw [kernel, held]; exact keeps.nsm
  intro ctx v last fit held ran
  rcases LinuxLemmas.Execve.Trace.execute_cases current found peersEmpty held ran with
    ⟨_, _, events, kernel | ⟨_, kernel⟩ | kernel⟩ | ⟨work, mid, kernelMid, eventsMid, ran⟩
  · refine ⟨?_, ?_, .of_eq events⟩
    · rw [kernel]; rw [held] at fit; exact fit
    · rw [kernel, held]
  · exact setRow (LinuxLemmas.Execve.limitCleared task) rfl fit held kernel events
  · exact setRow (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) rfl fit held kernel events
  · have trail := setRow (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) rfl fit held
      kernelMid eventsMid
    exact trail.trans (leaf work trail.1 kernelMid ran)

/-- The kernels a stack growth reaches from `k0`: the same tasks, selection and descriptor
tables. -/
def Grown (k0 g : KernelData) : Prop :=
  g.tasks = k0.tasks ∧ g.current = k0.current ∧ g.fileTables = k0.fileTables

theorem Grown.grow {k0 g : KernelData} (grown : Grown k0 g) (id : AddressSpaceId)
    (start count : Nat) (permissions : AddressSpace.Permissions)
    (kind : AddressSpace.BackingKind) : Grown k0 (StackGrowth.grow g id start count permissions kind) := by
  have quiet := Quiet.grow g id start count permissions kind
  exact ⟨quiet.tasks.trans grown.1, quiet.current.trans grown.2.1, quiet.tables.trans grown.2.2⟩

theorem execute_grown (fatal : FatalCalm) {k0 : KernelData} {tid : Tid} {task init : Task}
    {raw : RawArguments} (current : k0.current = some tid) (found : k0.task? tid = some task)
    (child : tid ≠ pid1) (leader : task.process.leaderTid = tid)
    (only : ∀ other t, k0.task? other = some t → other = tid ∨ other = pid1)
    (initFound : k0.task? pid1 = some init) (apart : init.process ≠ task.process)
    (tabled : (k0.fileTable? T).isSome = true) :
    Hush T (Grown k0) (Execve.execute raw) := by
  intro ctx v last fit grown ran
  obtain ⟨tasks, cur, tables⟩ := grown
  have lookup : ∀ x, ctx.kernel.task? x = k0.task? x := fun x => by
    simp only [KernelData.task?, tasks]
  exact execute_hush fatal (k0 := ctx.kernel) (cur.trans current) ((lookup tid).trans found) child
    leader (fun other t got => only other t ((lookup other).symm.trans got))
    ((lookup pid1).trans initFound) apart
    (by simp only [KernelData.fileTable?, tables]; exact tabled) fit rfl ran

/-- Piece F, given the exit and dispatch statements of `Pieces.lean` (`FatalCalm`, `DispatchCalm`)
and `FitAt`. -/
theorem execveQuietAt (fatal : FatalCalm) (calmTail : DispatchCalm)
    {s : KernelState} {tid : Tid} {answers : List Answer} {r : Result}
    (call : KernelData.PendingSyscall s.external tid) (mi : MachineInv s) (child : tid ≠ pid1)
    (table : ∃ init, s.external.task? pid1 = some init ∧ Fit init.fileTable s.external)
    (number : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    QuietResult s r := by
  obtain ⟨init, initFound, fit⟩ := table
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  obtain ⟨_, only, init', initFound', holds, _, apart⟩ := KernelFrame.childApart mi found child
  obtain rfl : init = init' := Option.some.inj (initFound.symm.trans initFound')
  obtain ⟨index, facts⟩ := mi.procs
  obtain ⟨_, _, ⟨files, tableOf⟩, _⟩ := KernelFrame.task_resources facts.tasks initFound holds
  have leader : call.task.process.leaderTid = tid := by
    rw [facts.leaders tid call.task found]
    rfl
  rw [number] at ran
  have which : catalog.lookup 59 = some (fun raw => growingStacks (Execve.execute raw)) := rfl
  unfold Syscalls.execute at ran
  rw [which] at ran
  dsimp only at ran
  have body : Hush init.fileTable (Grown s.external) (withDriverReleaseOnReturn (growingStacks
      (Execve.execute (Engine.syscallArguments call.entry.context)))) := Hush.dispatch calmTail (Hush.growing (T := init.fileTable)
    (fun g id start count permissions kind grown => grown.grow id start count permissions kind)
    (execute_grown fatal (raw := Engine.syscallArguments call.entry.context) current found child
      leader only initFound apart (by rw [tableOf]; rfl)))
  exact quiet_of_hush body fit ⟨rfl, rfl, rfl⟩ ran

theorem execvePiece (fatal : FatalCalm) (calmTail : DispatchCalm) (fitAt : FitAt) :
    ExecvePiece := by
  intro held h s w tid answers r call inv mi child _ selected _ number ran
  exact execveQuietAt fatal calmTail call mi child (fitAt held inv mi child selected) number ran

end ProvableZdr.Gate.Proof.Sub.ChildAssembly
