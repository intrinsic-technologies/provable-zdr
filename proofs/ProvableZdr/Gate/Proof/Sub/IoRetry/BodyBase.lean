import ProvableZdr.Gate.Proof.Sub.IoRetry.Body
import ProvableZdr.Gate.Proof.Machine.PeerPagesResume

/-! # Retried transfers: the walk state of the chosen body

`Edit tid sp k u` is what one step of a retried transfer may change between the kernels `k` and
`u`: the rows of `BodyPost` other than the caller's own. `St g tid task ph k` carries it from the
kernel `g` before the retry, with the caller's row and a phase predicate `ph` on the selection and
the caller's phase (`running`, `exited`, `outPhase`). -/

namespace ProvableZdr.Gate.Proof.Sub.IoRetry
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Extra.KernelStop (IoDescriptions)

namespace BodyWalk

theorem targetKept_trans {a b c : OpenTarget} (ab : TargetKept a b) (bc : TargetKept b c) : TargetKept a c := by
  unfold TargetKept at *
  rcases ab with rfl | ⟨x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩
  · exact bc
  all_goals rcases bc with rfl | ⟨x', y', rfl, h⟩ | ⟨x', y', rfl, h⟩ | ⟨x', y', rfl, h⟩
  all_goals first
    | (cases h; done)
    | exact Or.inr (Or.inl ⟨_, _, rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl⟩))

theorem socks_trans {k m u : KernelData} (a : IoRetrySockets k m) (b : IoRetrySockets m u) : IoRetrySockets k u := by
  refine ⟨b.next.trans a.next, fun sid => (b.present sid).trans (a.present sid), ?_,
    fun w v => b.waits w (a.waits w v)⟩
  intro sid s' hit
  obtain ⟨s, mid, fail⟩ := b.errors sid s' hit
  obtain ⟨s0, first, fail0⟩ := a.errors sid s mid
  exact ⟨s0, first, fun p e h => fail0 p e (fail p e h)⟩

theorem descs_trans {k m u : KernelData} (a : IoDescriptions k m) (b : IoDescriptions m u) : IoDescriptions k u := by
  refine ⟨?_, ?_, fun p h => b.pipes p (a.pipes p h)⟩
  · intro id before hit
    obtain ⟨mid, hm, st, tk⟩ := a.kept id before hit
    obtain ⟨after, hu, st', tk'⟩ := b.kept id mid hm
    exact ⟨after, hu, st'.trans st, targetKept_trans tk tk'⟩
  · intro id after hu hk
    cases hm : m.openFiles.openFiles.get? id with
    | none => exact b.added id after hu hm
    | some mid =>
      obtain ⟨np, ns, ne⟩ := a.added id mid hm hk
      obtain ⟨after', hu', _, tk⟩ := b.kept id mid hm
      rw [hu] at hu'
      cases hu'
      rcases tk with eq | ⟨x, y, e1, e2⟩ | ⟨x, y, e1, e2⟩ | ⟨x, y, e1, e2⟩
      · rw [eq]; exact ⟨np, ns, ne⟩
      · exact absurd e2 (ne y)
      all_goals exact ⟨fun p h => OpenTarget.noConfusion (e1.symm.trans h),
        fun i h => OpenTarget.noConfusion (e1.symm.trans h), fun e h => OpenTarget.noConfusion (e1.symm.trans h)⟩

/-- What one step of the body may change, besides the caller's row (`tid`) and its space (`sp`). -/
structure Edit (tid : Tid) (sp : AddressSpaceId) (k u : KernelData) : Prop where
  groups : ∀ pid p', u.process? pid = some p' → ∃ p, k.process? pid = some p ∧ p'.sharedPending = p.sharedPending
  exe : ∀ sid, (u.space? sid).bind (·.executable) = (k.space? sid).bind (·.executable)
  others : ∀ id, id ≠ tid → u.task? id = k.task? id
  peers : ∀ sid, sid ≠ sp → u.space? sid = k.space? sid
  fs : u.fileSystem = k.fileSystem
  ident : u.nextPidIdentity = k.nextPidIdentity
  tables : u.fileTables = k.fileTables
  sockets : tid ≠ pid1 → ∀ sid, u.socket? sid = k.socket? sid
  socks : IoRetrySockets k u
  descriptions : IoDescriptions k u

namespace Edit
variable {tid : Tid} {sp : AddressSpaceId}

theorem trans {k m u : KernelData} (a : Edit tid sp k m) (b : Edit tid sp m u) : Edit tid sp k u := by
  refine ⟨?_, fun sid => (b.exe sid).trans (a.exe sid), fun id ne => (b.others id ne).trans (a.others id ne),
    fun sid ne => (b.peers sid ne).trans (a.peers sid ne), b.fs.trans a.fs, b.ident.trans a.ident,
    b.tables.trans a.tables, fun child sid => (b.sockets child sid).trans (a.sockets child sid),
    socks_trans a.socks b.socks, descs_trans a.descriptions b.descriptions⟩
  intro pid p' hit
  obtain ⟨p, mid, eq⟩ := b.groups pid p' hit
  obtain ⟨p0, first, eq0⟩ := a.groups pid p mid
  exact ⟨p0, first, eq.trans eq0⟩

/-- A step that changes no row the frame reads except, possibly, the pipes it keeps. -/
theorem of_rows {k u : KernelData} (procs : u.processes = k.processes := by rfl)
    (spaces : u.spaces = k.spaces := by rfl) (tasks : u.tasks = k.tasks := by rfl)
    (fs : u.fileSystem = k.fileSystem := by rfl) (ident : u.nextPidIdentity = k.nextPidIdentity := by rfl)
    (tables : u.fileTables = k.fileTables := by rfl) (sockets : u.sockets = k.sockets := by rfl)
    (files : u.openFiles = k.openFiles := by rfl)
    (pipes : ∀ p, (k.pipe? p).isSome = true → (u.pipe? p).isSome = true := by exact fun _ h => h) :
    Edit tid sp k u := by
  refine ⟨fun pid p' hit => ⟨p', by simpa only [KernelData.process?, procs] using hit, rfl⟩,
    fun sid => by simp only [KernelData.space?, spaces], fun id _ => by simp only [KernelData.task?, tasks],
    fun sid _ => by simp only [KernelData.space?, spaces], fs, ident, tables,
    fun _ sid => by simp only [KernelData.socket?, sockets], ?_, ?_⟩
  · refine ⟨by rw [sockets], fun sid => by simp only [KernelData.socket?, sockets], ?_, ?_⟩
    · intro sid s' hit
      exact ⟨s', by simpa only [KernelData.socket?, sockets] using hit, fun _ _ e => e⟩
    · intro w v
      rw [sockets, files, ident]; exact v
  · refine ⟨fun id b hit => ⟨b, by rw [files]; exact hit, rfl, Or.inl rfl⟩, fun id a hu hk => ?_, pipes⟩
    rw [files, hk] at hu; cases hu

theorem setPipe (k : KernelData) (id : PipeId) (p : LinuxUser.Pipe) :
    Edit tid sp k {k with pipes := k.pipes.insert id p} := by
  refine of_rows (pipes := fun q h => ?_)
  change ((k.pipes.insert id p).get? q).isSome = true
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
  split
  · rfl
  · exact h

end Edit

/-! ## Epoll payload updates -/

def epollEdit (f : Epoll.State → Epoll.State) (o : OpenFile) : OpenFile :=
  match o.target.testEpoll with
  | .is state => { o with target := .epoll (f state) }
  | .isNot | .unknown => o

theorem get?_mapEpolls (t : OpenFileTable) (f : Epoll.State → Epoll.State) (id : OpenFileId) :
    (t.mapEpolls f).openFiles.get? id = (t.openFiles.get? id).map (epollEdit f) := by
  simp only [OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
  rfl

theorem epollEdit_status (f : Epoll.State → Epoll.State) (o : OpenFile) : (epollEdit f o).status = o.status := by
  unfold epollEdit; split <;> rfl

theorem epollEdit_target (f : Epoll.State → Epoll.State) (o : OpenFile) :
    (epollEdit f o).target = o.target ∨ ∃ a b, (epollEdit f o).target = .epoll a ∧ o.target = .epoll b := by
  unfold epollEdit
  cases h : o.target <;> simp [OpenTarget.testEpoll, h]

theorem epollEdit_kept (f : Epoll.State → Epoll.State) (o : OpenFile) : TargetKept o.target (epollEdit f o).target := by
  rcases epollEdit_target f o with eq | ⟨a, b, e1, e2⟩
  · exact Or.inl eq
  · exact Or.inr (Or.inl ⟨a, b, e1, e2⟩)

theorem waitSocket?_mapEpolls (table : SocketTable) (files : OpenFileTable) (f : Epoll.State → Epoll.State)
    (file : OpenFileId) : table.waitSocket? (files.mapEpolls f) file = table.waitSocket? files file := by
  unfold SocketTable.waitSocket?
  rw [get?_mapEpolls]
  cases files.openFiles.get? file with
  | none => rfl
  | some o =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
    have st : OpenFile.hasFlag (epollEdit f o) Files.OpenFlags.O_PATH = o.hasFlag Files.OpenFlags.O_PATH := by
      unfold OpenFile.hasFlag; rw [epollEdit_status]
    rcases epollEdit_target f o with eq | ⟨a, b, e1, e2⟩
    · rw [st, eq]
    · rw [st, e1, e2]

theorem waitValid_mapEpolls (table : SocketTable) (files : OpenFileTable) (f : Epoll.State → Epoll.State)
    (n : Nat) (w : SocketWait) :
    table.socketWaitValid (files.mapEpolls f) n w = table.socketWaitValid files n w := by
  cases w with
  | vsock v => cases v <;> simp only [SocketTable.socketWaitValid, waitSocket?_mapEpolls]

theorem Edit.mapEpolls {tid : Tid} {sp : AddressSpaceId} (k : KernelData) (f : Epoll.State → Epoll.State) :
    Edit tid sp k {k with openFiles := k.openFiles.mapEpolls f} := by
  refine ⟨fun _ p h => ⟨p, h, rfl⟩, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, fun _ _ => rfl,
    ⟨rfl, fun _ => rfl, fun _ s h => ⟨s, h, fun _ _ e => e⟩, ?_⟩, ?_⟩
  · intro w v
    change k.sockets.socketWaitValid (k.openFiles.mapEpolls f) k.nextPidIdentity w = true
    rw [waitValid_mapEpolls]; exact v
  · refine ⟨fun id b hit => ⟨epollEdit f b, ?_, epollEdit_status f b, epollEdit_kept f b⟩, fun id a hu hk => ?_,
      fun _ h => h⟩
    · change (k.openFiles.mapEpolls f).openFiles.get? id = _
      rw [get?_mapEpolls, hit]; rfl
    · change (k.openFiles.mapEpolls f).openFiles.get? id = _ at hu
      rw [get?_mapEpolls, hk] at hu; cases hu

/-! ## Rows edited in place -/

theorem Edit.of_fields {tid : Tid} {sp : AddressSpaceId} {k u : KernelData}
    (groups : ∀ pid p', u.process? pid = some p' → ∃ p, k.process? pid = some p ∧ p'.sharedPending = p.sharedPending)
    (others : ∀ id, id ≠ tid → u.task? id = k.task? id)
    (spaces : u.spaces = k.spaces) (fs : u.fileSystem = k.fileSystem)
    (ident : u.nextPidIdentity = k.nextPidIdentity) (tables : u.fileTables = k.fileTables)
    (sockets : u.sockets = k.sockets) (files : u.openFiles = k.openFiles) (pipes : u.pipes = k.pipes) :
    Edit tid sp k u := by
  refine ⟨groups, fun sid => by simp only [KernelData.space?, spaces], others,
    fun sid _ => by simp only [KernelData.space?, spaces], fs, ident, tables,
    fun _ sid => by simp only [KernelData.socket?, sockets], ?_, ?_⟩
  · refine ⟨by rw [sockets], fun sid => by simp only [KernelData.socket?, sockets], ?_, ?_⟩
    · intro sid s' hit
      exact ⟨s', by simpa only [KernelData.socket?, sockets] using hit, fun _ _ e => e⟩
    · intro w v
      rw [sockets, files, ident]; exact v
  · refine ⟨fun id b hit => ⟨b, by rw [files]; exact hit, rfl, Or.inl rfl⟩, fun id a hu hk => ?_,
      fun p h => by simpa only [KernelData.pipe?, pipes] using h⟩
    rw [files, hk] at hu; cases hu

theorem Edit.setTask {tid : Tid} {sp : AddressSpaceId} (k : KernelData) (t : Task) :
    Edit tid sp k (k.setTask tid t) :=
  Edit.of_fields (fun _ p h => ⟨p, h, rfl⟩) (fun id ne => by rw [task?_setTask, ite_eq_right (Ne.symm ne)])
    rfl rfl rfl rfl rfl rfl rfl

theorem Edit.modifyTask {tid : Tid} {sp : AddressSpaceId} (k : KernelData) (f : Task → Task) :
    Edit tid sp k (k.modifyTask tid f) :=
  Edit.of_fields (fun _ p h => ⟨p, h, rfl⟩) (fun id ne => by rw [task?_modifyTask, ite_eq_right (Ne.symm ne)])
    rfl rfl rfl rfl rfl rfl rfl

theorem groups_modifyProcess {k : KernelData} (pid : ProcessId) (f : Process → Process)
    (keep : ∀ p, (f p).sharedPending = p.sharedPending) :
    ∀ q p', (k.modifyProcess pid f).process? q = some p' → ∃ p, k.process? q = some p ∧ p'.sharedPending = p.sharedPending := by
  intro q p' h
  rw [Procs.process?_modifyProcess] at h
  split at h
  · rename_i same
    subst same
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨p, hp, keep p⟩
  · exact ⟨p', h, rfl⟩

/-! ## Copies to user memory -/

private theorem space?_modifySpace' (k : KernelData) (id j : AddressSpaceId) (f : AddressSpace → AddressSpace) :
    (k.modifySpace id f).space? j = if id = j then (k.space? j).map f else k.space? j := by
  change (k.spaces.modify id f)[j]? = if id = j then Option.map f k.spaces[j]? else k.spaces[j]?
  rw [Std.TreeMap.getElem?_modify]
  by_cases same : id = j
  · subst j
    simp
  · simp [same]

theorem copyFilePage_peer {k u : KernelData} {id page} (h : k.copyFilePage id page = some u) {sid}
    (ne : sid ≠ id) : u.space? sid = k.space? sid := by
  unfold KernelData.copyFilePage at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨sp, _, ⟨mapping, b⟩, _, eq⟩ := h
  cases eq
  rw [space?_modifySpace', ite_eq_right (Ne.symm ne)]
  rfl

theorem copyFilePages_peer (k : KernelData) (id : AddressSpaceId) (address count : Nat) {sid}
    (ne : sid ≠ id) : (k.copyFilePages id address count).space? sid = k.space? sid := by
  have go (page pages : Nat) (base : KernelData) :
      (KernelData.copyFilePages.go id base page pages).space? sid = base.space? sid := by
    induction pages generalizing page base with
    | zero => rfl
    | succ _ ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | rfl | split
      rw [ih]
      cases h : base.copyFilePage id page with
      | none => rfl
      | some next => exact copyFilePage_peer h ne
  unfold KernelData.copyFilePages
  split
  · rfl
  · exact go _ _ _

theorem copy_peer {k u : KernelData} {addr bytes} (ran : k.copyToUser addr bytes = some u) {t : Task}
    (cur : k.currentTask? = some t) {sid} (ne : sid ≠ t.space) : u.space? sid = k.space? sid := by
  unfold KernelData.copyToUser at ran
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
  obtain ⟨t', hit, _, _, b, _, rfl⟩ := ran
  rw [cur] at hit
  cases hit
  exact copyFilePages_peer k t.space addr bytes.length ne

theorem Edit.of_memory {tid : Tid} {sp : AddressSpaceId} {k u : KernelData} (frame : Procs.MemoryFrame k u)
    (exe : ∀ sid, (u.space? sid).bind (·.executable) = (k.space? sid).bind (·.executable))
    (peers : ∀ sid, sid ≠ sp → u.space? sid = k.space? sid) : Edit tid sp k u := by
  cases frame
  exact ⟨fun _ p h => ⟨p, h, rfl⟩, exe, fun _ _ => rfl, peers, rfl, rfl, rfl, fun _ _ => rfl,
    ⟨rfl, fun _ => rfl, fun _ s h => ⟨s, h, fun _ _ e => e⟩, fun _ v => v⟩,
    ⟨fun _ b h => ⟨b, h, rfl, Or.inl rfl⟩, fun _ _ h n => (Option.some_ne_none _ (h.symm.trans n)).elim, fun _ h => h⟩⟩

theorem Edit.copy {tid : Tid} {k u : KernelData} {addr bytes} (ran : k.copyToUser addr bytes = some u) {t : Task}
    (cur : k.currentTask? = some t) : Edit tid t.space k u :=
  Edit.of_memory (Procs.MemoryFrame.copy ran) (ChildKept.copy ran).exe (fun _ ne => copy_peer ran cur ne)

/-! ## The walk state -/

/-- A predicate on the selection and the caller's phase. -/
abbrev Phase := Option Tid → Task.Phase → Prop

abbrev running (tid : Tid) (entry : SyscallEntry) : Phase := fun cur ph => cur = some tid ∧ ph = .syscall entry
abbrev exited (tid : Tid) : Phase := fun _ ph =>
  tid ≠ pid1 ∧ ∃ work : Task.ExitWork, ph = .exiting work ∧ work.childTidStore = none ∧ work.wait = none
abbrev blockedOn (tid : Tid) (entry : SyscallEntry) : Phase := fun cur ph => cur = some tid ∧ ∃ w, ph = .blocked entry w

def outPhase (tid : Tid) (entry : SyscallEntry) : Outcome → Phase
  | .returns _ => running tid entry
  | .blocked => blockedOn tid entry
  | .exits => exited tid
  | .restores _ _ => fun _ _ => False
  | .executes _ _ => fun _ _ => False

/-- The kernel `k` of the body, relative to the kernel `g` before the retry. -/
structure St (g : KernelData) (tid : Tid) (task : Task) (ph : Phase) (k : KernelData) : Prop where
  edit : Edit tid task.space g k
  ready : Files.DeliveryReady k
  vsock : OnlyVsockSockets k
  self : ∃ new, k.task? tid = some new ∧ new.process = task.process ∧ new.space = task.space ∧
    new.robustHead = task.robustHead ∧
    (∀ i ∈ new.pendingSignals, i ∈ task.pendingSignals ∨ i.number = Signal.SIGPIPE) ∧ ph k.current new.phase

theorem St.post {g : KernelData} {tid task entry out k} (h : St g tid task (outPhase tid entry out) k) :
    BodyPost g tid task entry out k := by
  obtain ⟨new, row, p, s, r, sig, phs⟩ := h.self
  refine ⟨h.edit.groups, h.edit.exe, h.edit.others, h.edit.peers, h.edit.fs, h.edit.ident, h.edit.tables,
    h.edit.sockets, h.edit.socks, h.edit.descriptions, ⟨new, row, p, s, r, sig, ?_⟩⟩
  cases out <;> exact phs

theorem St.step {g : KernelData} {tid task} {ph : Phase} {k u : KernelData} (h : St g tid task ph k)
    (e : Edit tid task.space k u) (tasks : u.tasks = k.tasks) (current : u.current = k.current)
    (ready : Files.DeliveryReady u) (vsock : OnlyVsockSockets u) : St g tid task ph u := by
  obtain ⟨new, row, p, s, r, sig, phs⟩ := h.self
  refine ⟨h.edit.trans e, ready, vsock, new, ?_, p, s, r, sig, ?_⟩
  · simpa only [KernelData.task?, tasks] using row
  · rw [current]; exact phs

theorem ready_setTask {k : KernelData} {i : Tid} {t u : Task} (r : Files.DeliveryReady k)
    (row : k.task? i = some t) (proc : u.process = t.process) : Files.DeliveryReady (k.setTask i u) := by
  refine ⟨r.root, ?_, r.actions⟩
  rw [task?_setTask]
  split
  · rename_i same
    have was : k.task? pid1 = some t := same ▸ row
    simpa only [was, Option.map_some, proc] using r.init
  · exact r.init

/-- The kernel the retry starts from. -/
theorem started {g : KernelData} {tid task entry wait} (src : BodySource g tid task entry wait) :
    St g tid task (running tid entry) (Resume.started g tid task entry) := by
  refine ⟨Edit.of_fields (fun _ p h => ⟨p, h, rfl⟩) ?_ rfl rfl rfl rfl rfl rfl rfl, ?_, src.sockets, ?_⟩
  · intro id ne
    unfold Resume.started
    rw [task?_setTask, ite_eq_right (Ne.symm ne)]
    rfl
  · exact ready_setTask (k := {g with current := some tid}) (u := {task with phase := .syscall entry})
      ⟨src.ready.root, src.ready.init, src.ready.actions⟩ src.found rfl
  · refine ⟨{task with phase := .syscall entry}, ?_, rfl, rfl, rfl, fun i h => Or.inl h, rfl, rfl⟩
    unfold Resume.started
    rw [task?_setTask, ite_eq_left rfl]

/-! ## Steps of the walk -/

section
variable {g : KernelData} {tid : Tid} {task : Task} {entry : SyscallEntry}

/-- A body that starts with selection `ph` and ends in the post-state of its outcome. -/
def Ends (g : KernelData) (tid : Tid) (task : Task) (entry : SyscallEntry) (ph : Phase) (act : SysM Outcome) : Prop :=
  ∀ {ctx out next}, St g tid task ph ctx.kernel → act.run ctx = .ok (out, next) →
    St g tid task (outPhase tid entry out) next.kernel

theorem Ends.seq {ph : Phase} {α} {act : SysM α} {f : α → SysM Outcome}
    (one : Files.WriteActions.KernelKeeps (St g tid task ph) act) (two : ∀ v, Ends g tid task entry ph (f v)) :
    Ends g tid task entry ph (act >>= f) := by
  intro ctx out next h ran
  obtain ⟨v, mid, r1, r2⟩ := run_bind_ok ran
  exact two v (one h r1) r2

theorem Ends.bindPure {ph : Phase} {act : SysM Outcome} (one : Ends g tid task entry ph act) :
    Ends g tid task entry ph (act >>= fun x => pure x) := by
  intro ctx out next h ran
  obtain ⟨v, mid, r1, r2⟩ := run_bind_ok ran
  cases r2
  exact one h r1

theorem Ends.stop {ph : Phase} (e : Stop) : Ends g tid task entry ph (throw e) := by
  rintro _ _ _ _ ⟨⟩

theorem Ends.ret (v : BitVec 64) : Ends g tid task entry (running tid entry) (pure (.returns v)) := by
  rintro _ _ _ h ⟨⟩; exact h

theorem Ends.exits : Ends g tid task entry (exited tid) (pure .exits) := by
  rintro _ _ _ h ⟨⟩; exact h

theorem Ends.block (w : Wait) : Ends g tid task entry (running tid entry) (block w) := by
  intro c out next h ran
  obtain ⟨rfl, i, t, en, sel, row, phase, eq⟩ := Contracts.Attempt.block_run_frame ran
  obtain ⟨new, row', p, s, r, sig, cur, ph⟩ := h.self
  have ii : i = tid := Option.some.inj (sel.symm.trans cur)
  rw [ii] at row eq
  have tt : t = new := Option.some.inj (row.symm.trans row')
  rw [tt] at phase eq
  have ee : en = entry := (Task.Phase.syscall.inj (ph.symm.trans phase)).symm
  rw [ee] at eq
  rw [eq]
  refine ⟨h.edit.trans (Edit.setTask _ _), ready_setTask h.ready row' rfl, h.vsock, ?_⟩
  refine ⟨{new with phase := .blocked entry w}, ?_, p, s, r, sig, cur, w, rfl⟩
  rw [task?_setTask, ite_eq_left rfl]

variable {ph : Phase}
local notation "Keeps" => Files.WriteActions.KernelKeeps (St g tid task ph)

theorem keeps_read {α : Type} {act : SysM α} (r : Walk.Reads act) : Keeps act :=
  fun h ran => r ran ▸ h

theorem keeps_put {k : KernelData} (h : St g tid task ph k) :
    Files.WriteActions.KernelKeeps (St g tid task ph) (setKernel k) := by
  rintro _ _ _ _ ⟨⟩; exact h

theorem keeps_inspect {α} {f : Context → SysM α}
    (rest : ∀ c, St g tid task ph c.kernel → Files.WriteActions.KernelKeeps (St g tid task ph) (f c)) :
    Files.WriteActions.KernelKeeps (St g tid task ph) (get >>= f) :=
  fun {ctx _ _} h ran => rest ctx h h (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

theorem keeps_setPipe (id : PipeId) (p : LinuxUser.Pipe) :
    Keeps ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  rintro _ _ _ h ⟨⟩
  exact h.step (Edit.setPipe _ id p) rfl rfl ⟨h.ready.root, h.ready.init, h.ready.actions⟩ h.vsock

theorem keeps_notifyReaders (id : PipeId) :
    Keeps ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  rintro _ _ _ h ⟨⟩
  exact h.step (Edit.mapEpolls _ _) rfl rfl ⟨h.ready.root, h.ready.init, h.ready.actions⟩ h.vsock

theorem keeps_notifyWriters (id : PipeId) :
    Keeps ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  rintro _ _ _ h ⟨⟩
  exact h.step (Edit.mapEpolls _ _) rfl rfl ⟨h.ready.root, h.ready.init, h.ready.actions⟩ h.vsock

end

end BodyWalk
end ProvableZdr.Gate.Proof.Sub.IoRetry
