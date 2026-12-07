import ProvableZdr.Gate.Proof.Machine.ChildReply
import ProvableZdr.Gate.Proof.Machine.HandlerTasks
import ProvableZdr.Gate.Proof.Files.Dispatch
import ProvableZdr.Gate.Contracts.Coverage.KernelWalk

/-! # Walking a syscall handler for the child fields

`Handled k u` is what an ordinary handler leaves: `ChildReplied`, and a kernel whose signal
dispositions are still default and whose init is alive. `Walk.Action op` says every successful
run of `op` satisfies it, and `Walk.From origin op` carries it from a kernel read earlier in the
same handler; the two compose along the handler's binds. `Quiet k u` is the common case of a step
that touches no task: user-memory copies, stack growth, an offset, the driver sweep. The scheme
follows `SetterFrame`, with these footprints. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

theorem run_bind_ok {α β : Type} {a : SysM α} {f : α → SysM β} {ctx last : Context} {v : β}
    (ran : (a >>= f).run ctx = .ok (v, last)) :
    ∃ x mid, a.run ctx = .ok (x, mid) ∧ (f x).run mid = .ok (v, last) := by
  rw [StateT.run_bind] at ran
  cases first : a.run ctx with
  | error stop => rw [first] at ran; cases ran
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [first] at ran
    exact ⟨x, mid, rfl, ran⟩

/-! ## The reply relation composes -/

theorem ChildReplied.refl (k : KernelData) : ChildReplied k k := (ChildKept.refl k).replied

theorem ChildReplied.trans {a b c : KernelData} (ab : ChildReplied a b) (bc : ChildReplied b c) :
    ChildReplied a c := by
  refine ⟨fun id => (bc.exe id).trans (ab.exe id), ab.tables.trans bc.tables,
    ab.files.trans bc.files, ?_⟩
  intro tid new found
  obtain ⟨mid, was, space, table, calls, waits, late⟩ := bc.tasks tid new found
  obtain ⟨old, first, space', table', calls', waits', early⟩ := ab.tasks tid mid was
  refine ⟨old, first, space.trans space', table.trans table', ?_, ?_, fun none => late (early none)⟩
  · intro entry pending
    obtain ⟨between, selected⟩ := calls entry pending
    obtain ⟨before, earlier⟩ := calls' entry between
    exact ⟨before, fun current => earlier (selected current)⟩
  · intro entry waiting
    rcases waits entry waiting with waited | ⟨between, selected⟩
    · exact waits' entry waited
    · obtain ⟨before, earlier⟩ := calls' entry between
      exact .inr ⟨before, earlier selected⟩

/-! ## Steps that touch no task -/

/-- A step that leaves the task and process tables, the selected task, the descriptor tables and
the host facts as they were, keeps every executable, and creates no open description. -/
structure Quiet (k u : KernelData) : Prop where
  tasks : u.tasks = k.tasks
  processes : u.processes = k.processes
  host : u.hostFacts = k.hostFacts
  current : u.current = k.current
  tables : u.fileTables = k.fileTables
  exe : ∀ id, (u.space? id).bind (·.executable) = (k.space? id).bind (·.executable)
  files : FilesKept k u

namespace Quiet

theorem refl (k : KernelData) : Quiet k k := ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, .refl k⟩

theorem trans {a b c : KernelData} (ab : Quiet a b) (bc : Quiet b c) : Quiet a c :=
  ⟨bc.tasks.trans ab.tasks, bc.processes.trans ab.processes, bc.host.trans ab.host,
    bc.current.trans ab.current, bc.tables.trans ab.tables,
    fun id => (bc.exe id).trans (ab.exe id), ab.files.trans bc.files⟩

/-- A change outside every table the relation reads. -/
theorem same {k u : KernelData} (tasks : u.tasks = k.tasks := by rfl)
    (processes : u.processes = k.processes := by rfl) (host : u.hostFacts = k.hostFacts := by rfl)
    (current : u.current = k.current := by rfl) (tables : u.fileTables = k.fileTables := by rfl)
    (spaces : u.spaces = k.spaces := by rfl) (files : u.openFiles = k.openFiles := by rfl)
    (execs : k.pendingExecs.isEmpty = true → u.pendingExecs.isEmpty = true := by
      exact fun none => none) :
    Quiet k u :=
  ⟨tasks, processes, host, current, tables, fun id => by simp only [KernelData.space?, spaces],
    .of_eq files execs⟩

theorem kept {k u : KernelData} (quiet : Quiet k u) : ChildKept k u := by
  refine ⟨quiet.exe, .of_eq quiet.tables, quiet.files, ?_, fun _ _ _ _ _ selected => quiet.current ▸ selected⟩
  intro tid new found
  exact ⟨new, by simpa only [KernelData.task?, quiet.tasks] using found, .refl _⟩

theorem backing (k : KernelData) (b : BackingStore) : Quiet k {k with backing := b} := same

theorem modifySpace (k : KernelData) (id : AddressSpaceId) (f : AddressSpace → AddressSpace)
    (keeps : ∀ space, (f space).executable = space.executable) : Quiet k (k.modifySpace id f) :=
  ⟨rfl, rfl, rfl, rfl, rfl, (ChildKept.modifySpace k id f keeps).exe, .refl _⟩

/-- Replace the open descriptions by ones that are no more and of the same kinds. -/
theorem openFiles (k : KernelData) (next : OpenFileTable)
    (files : FilesKept k {k with openFiles := next}) : Quiet k {k with openFiles := next} :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, files⟩

theorem cow_page (k : KernelData) (sid : AddressSpaceId) (page : Nat) :
    Quiet k ((k.copyFilePage sid page).getD k) := by
  cases h : k.copyFilePage sid page with
  | none => exact .refl k
  | some next =>
    unfold KernelData.copyFilePage at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨sp, _, ⟨mapping, b⟩, _, eq⟩ := h
    cases eq
    exact (backing k b).trans (modifySpace _ _ _ (fun _ => rfl))

theorem cow_pages (k : KernelData) (sid : AddressSpaceId) (address count : Nat) :
    Quiet k (k.copyFilePages sid address count) := by
  have go (page pages : Nat) (base : KernelData) :
      Quiet base (KernelData.copyFilePages.go sid base page pages) := by
    induction pages generalizing page base with
    | zero => exact .refl _
    | succ _ ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | exact Quiet.refl _ | exact (cow_page _ _ _).trans (ih _ _) | split
  unfold KernelData.copyFilePages
  split <;> first | exact Quiet.refl _ | apply go

/-- A copy to user memory: copy-on-write of the pages it reaches, then the bytes. -/
theorem copy {k next : KernelData} {addr bytes} (ok : k.copyToUser addr bytes = some next) :
    Quiet k next := by
  unfold KernelData.copyToUser at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  obtain ⟨task, _, space, _, b, _, rfl⟩ := ok
  exact (cow_pages k task.space addr bytes.length).trans (backing _ b)

theorem unmapPages_executable (space : AddressSpace) (start count : Nat) :
    (space.unmapPages start count).executable = space.executable := by
  unfold AddressSpace.unmapPages
  split <;> rfl

theorem mapRegion_executable (space : AddressSpace) (start : Nat)
    (region : AddressSpace.Region) (pageAt : Nat → AddressSpace.Page) :
    (space.mapRegion start region pageAt).executable = space.executable := by
  unfold AddressSpace.mapRegion
  split
  · rfl
  · exact unmapPages_executable space start region.pageCount

theorem unmapPages (k : KernelData) (id : AddressSpaceId) (start count : Nat) :
    Quiet k (k.unmapPages id start count) :=
  modifySpace k id _ (fun space => unmapPages_executable space start count)

theorem splitAt_executable (space : AddressSpace) (page : Nat) :
    (space.splitAt page).executable = space.executable := by
  unfold AddressSpace.splitAt
  split
  · rfl
  · split <;> rfl

theorem splitRange_executable (space : AddressSpace) (start count : Nat) :
    (space.splitRange start count).executable = space.executable := by
  unfold AddressSpace.splitRange
  split
  · rfl
  · rw [splitAt_executable, splitAt_executable]

theorem modifyRegions_executable (space : AddressSpace) (start count : Nat)
    (change : AddressSpace.Region → AddressSpace.Region) :
    (space.modifyRegions start count change).executable = space.executable := by
  unfold AddressSpace.modifyRegions
  dsimp only
  split
  · rfl
  · show (if _ then _ else _ : AddressSpace).executable = _
    repeat' first | rfl | rw [splitAt_executable] | split

theorem splitRange (k : KernelData) (id : AddressSpaceId) (start count : Nat) :
    Quiet k (k.modifySpace id (·.splitRange start count)) :=
  modifySpace k id _ (fun space => splitRange_executable space start count)

theorem protectPages (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (permissions : AddressSpace.Permissions) :
    Quiet k (k.modifySpace id (·.protectPages start count permissions)) :=
  modifySpace k id _ (fun space => modifyRegions_executable space start count _)

theorem mapFreshPages (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (down : Bool) :
    Quiet k (k.mapFreshPages id start count permissions kind down) := by
  unfold KernelData.mapFreshPages
  exact (same : Quiet k (k.allocateZeroed _).2).trans
    (modifySpace (k.allocateZeroed _).2 _ _ (fun space => mapRegion_executable space _ _ _))

/-- A stack grows under a kernel copy. -/
theorem grow (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    Quiet k (StackGrowth.grow k id start count permissions kind) := by
  unfold StackGrowth.grow
  split
  · exact .refl _
  · refine Quiet.trans ?_ (modifySpace _ _ _ ?_)
    · unfold KernelData.mapFreshPages
      exact (same : Quiet k (k.allocateZeroed _).2).trans
        (modifySpace (k.allocateZeroed _).2 _ _ (fun space => mapRegion_executable space _ _ _))
    · intro space
      split
      · dsimp only
        split <;> rfl
      · rfl

end Quiet

/-! ## What a handler leaves -/

/-- PID 1's pending call, when PID 1 is selected, is not `fork` (57). A handler that blocks its
caller keeps PID 1's saved context (`Coverage.Kept`) only under this: coverage's `PhaseKept` does
not let a pending `fork` block. -/
def NotFork (k : KernelData) : Prop :=
  ∀ task entry, k.current = some pid1 → k.task? pid1 = some task → task.phase = .syscall entry →
    (Engine.syscallNumber entry.context).toNat ≠ 57

theorem NotFork.of_replied {k u : KernelData} (plain : NotFork k) (replied : ChildReplied k u) :
    NotFork u := by
  intro task entry selected found pending
  obtain ⟨old, was, _, _, calls, _, _⟩ := replied.tasks pid1 task found
  obtain ⟨before, chosen⟩ := calls entry pending
  exact plain old entry (chosen selected) was before

structure Handled (k u : KernelData) : Prop where
  replied : ChildReplied k u
  ready : Files.DeliveryReady k → Files.DeliveryReady u
  /-- Coverage's frame of PID 1's saved context (`Coverage.Kept`). -/
  kept : NotFork k → Coverage.Kept k u
  tasks : HandlerTasks k u

namespace Handled

theorem refl (k : KernelData) : Handled k k := ⟨.refl k, id, fun _ => .refl k, .same rfl⟩

theorem trans {a b c : KernelData} (ab : Handled a b) (bc : Handled b c) : Handled a c :=
  ⟨ab.replied.trans bc.replied, fun ready => bc.ready (ab.ready ready),
    fun plain => (ab.kept plain).trans (bc.kept (plain.of_replied ab.replied)), ab.tasks.trans bc.tasks⟩

theorem of_quiet {k u : KernelData} (quiet : Quiet k u) : Handled k u := by
  refine ⟨quiet.kept.replied, fun ready => ⟨quiet.host ▸ ready.root, ?_, ?_⟩,
    fun _ => Coverage.Kept.same quiet.tasks quiet.current, .same quiet.tasks⟩
  · simpa only [KernelData.task?, quiet.tasks] using ready.init
  · intro pid p got
    exact ready.actions pid p (by simpa only [KernelData.process?, quiet.processes] using got)

end Handled

namespace Walk

/-- Every successful run of `op` leaves `Handled`. -/
def Action {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx next value}, op.run ctx = .ok (value, next) → Handled ctx.kernel next.kernel

/-- From a kernel `origin` read earlier in the handler: `op` keeps `Handled origin`. -/
def From (origin : KernelData) {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx last value}, Handled origin ctx.kernel → op.run ctx = .ok (value, last) →
    Handled origin last.kernel

theorem bind {α β : Type} {a : SysM α} {f : α → SysM β}
    (first : Action a) (rest : ∀ x, Action (f x)) : Action (a >>= f) := by
  intro ctx last value ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  exact (first left).trans (rest x right)

theorem ret {α : Type} (x : α) : Action (pure x : SysM α) := by
  rintro _ _ _ ⟨⟩; exact .refl _

theorem stop {α : Type} (err : Stop) : Action (throw err : SysM α) := by
  rintro _ _ _ ⟨⟩

theorem getState : Action (get : SysM Context) := by
  rintro _ _ _ ⟨⟩; exact .refl _

theorem answer : Action readAnswer := by
  rintro ⟨k, answers, events, failed, cpu⟩ _ _ ran
  cases answers <;> cases ran; exact .refl _

theorem update (f : KernelData → KernelData) (footprint : ∀ k, Handled k (f k)) :
    Action (modifyKernel f) := by
  rintro ctx _ _ ⟨⟩
  exact footprint ctx.kernel

theorem branch {α : Type} (c : Prop) [Decidable c] (yes no : SysM α) (left : Action yes)
    (right : Action no) : Action (if c then yes else no) := by
  split <;> assumption

/-- One structural step of a walk. -/
macro "walk_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Walk.getState
  | with_reducible exact Walk.answer
  | with_reducible apply Walk.ret
  | with_reducible apply Walk.stop
  | with_reducible refine Walk.bind ?_ (fun _ => ?_)
  | with_reducible apply Walk.branch
  | split)

theorem current : Action getCurrent := by unfold getCurrent; repeat' walk_step
theorem task : Action getCurrentTask := by unfold getCurrentTask; repeat' walk_step
theorem space : Action getAddressSpace := by unfold getAddressSpace; repeat' walk_step
theorem process : Action getProcess := by unfold getProcess; repeat' walk_step
theorem table : Action getFileTable := by unfold getFileTable; repeat' walk_step
theorem entry : Action getSyscallEntry := by
  unfold getSyscallEntry
  repeat' first | with_reducible exact task | walk_step
theorem succeeds (err : Errno) : Action (readSucceedsOr err) := by
  unfold readSucceedsOr; repeat' walk_step
theorem errors (es : List Errno) : Action (readErrorAnswer? es) := by
  unfold readErrorAnswer?; repeat' walk_step
theorem required {α : Type} (r : Recorded α) (fact : MissingFact) : Action (r.require fact) := by
  unfold Recorded.require liftRequire
  repeat' walk_step

namespace From

theorem of_action {k : KernelData} {α : Type} {op : SysM α} (run : Action op) : From k op :=
  fun prior result => prior.trans (run result)

theorem seq {k : KernelData} {α β : Type} {op : SysM α} {f : α → SysM β}
    (first : From k op) (next : ∀ v, From k (f v)) : From k (op >>= f) := by
  intro ctx last value prior ran
  obtain ⟨v, mid, read, rest⟩ := run_bind_ok ran
  exact next v (first prior read) rest

theorem getContext {k : KernelData} {α : Type} (f : Context → SysM α)
    (next : ∀ ctx, Handled k ctx.kernel → From k (f ctx)) : From k (get >>= f) :=
  fun {ctx _ _} prior ran =>
    next ctx prior prior (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

theorem set {k u : KernelData} (frame : Handled k u) : From k (setKernel u) := by
  rintro _ _ _ _ ⟨⟩; exact frame

theorem effect {k : KernelData} (e : LinuxUser.Syscalls.Effect) (frame : Handled k e.kernel) :
    From k (applyEffect e) := by
  rintro _ _ _ _ ⟨⟩; exact frame

theorem branch {k : KernelData} {α : Type} (c : Prop) [Decidable c] (yes no : SysM α)
    (left : From k yes) (right : From k no) : From k (if c then yes else no) := by
  split <;> assumption

/-- A handler whose every step is carried from its own starting kernel. -/
theorem action {α : Type} {op : SysM α} (carried : ∀ k, From k op) : Action op :=
  fun {ctx _ _} ran => carried ctx.kernel (.refl _) ran

end From

/-- A call whose copies may grow a stack runs again on the grown kernel. -/
theorem growing {α : Type} {body : SysM α} (keeps : Action body) : Action (growingStacks body) := by
  intro ctx next v ran
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · rename_i stack mapping
        exact (Handled.of_quiet (Quiet.grow ..)).trans (ih _ _ ran)
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact keeps accepted
    · contradiction

end Walk

/-! ## Open descriptions: payload updates and releases -/

theorem FilesKept.insert {k : KernelData} {id : OpenFileId} {old new : OpenFile}
    (found : k.openFiles.openFiles.get? id = some old) (status : new.status = old.status)
    (target : TargetKept old.target new.target) :
    FilesKept k {k with openFiles := k.openFiles.insert id new} := by
  refine ⟨?_, fun none => none⟩
  intro other after got
  simp only [OpenFileTable.insert, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at got
  split at got
  · rename_i eq
    cases got
    obtain rfl : id = other := Std.LawfulEqCmp.eq_of_compare eq
    exact ⟨old, found, status, target⟩
  · exact ⟨after, by simpa only [Std.TreeMap.get?_eq_getElem?] using got, rfl, .refl _⟩

private theorem mapped_file (f : Epoll.State → Epoll.State) (before : OpenFile) :
    let after : OpenFile := match before.target.testEpoll with
      | .is state => { before with target := .epoll (f state) }
      | .isNot | .unknown => before
    after.status = before.status ∧ TargetKept before.target after.target := by
  rcases before with ⟨target, offset, status⟩
  cases target <;> first | exact ⟨rfl, .refl _⟩ | exact ⟨rfl, .inr (.inl ⟨_, _, rfl, rfl⟩)⟩

theorem FilesKept.mapEpolls (k : KernelData) (f : Epoll.State → Epoll.State) :
    FilesKept k {k with openFiles := k.openFiles.mapEpolls f} := by
  refine ⟨?_, fun none => none⟩
  intro id after got
  simp only [OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at got
  obtain ⟨before, was, rfl⟩ := Option.map_eq_some_iff.mp got
  exact ⟨before, by simpa only [Std.TreeMap.get?_eq_getElem?] using was, (mapped_file f before).1,
    (mapped_file f before).2⟩

theorem FilesKept.erase (k : KernelData) (id : OpenFileId) :
    FilesKept k {k with openFiles := k.openFiles.erase id} := by
  refine ⟨?_, fun none => none⟩
  intro other after got
  simp only [OpenFileTable.erase, OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_map, Std.TreeMap.getElem?_erase] at got
  obtain ⟨before, was, rfl⟩ := Option.map_eq_some_iff.mp got
  split at was
  · contradiction
  · exact ⟨before, by simpa only [Std.TreeMap.get?_eq_getElem?] using was, (mapped_file _ before).1,
      (mapped_file _ before).2⟩

namespace Quiet

theorem notifyReady (k : KernelData) (file : OpenFileId) (events : BitVec 32) :
    Quiet k (k.notifyReady file events) := openFiles k _ (FilesKept.mapEpolls k _)

/-- A file position moves. -/
theorem offset {k : KernelData} {table : FileTable}
    (desc : LinuxUser.Syscalls.Files.DescriptorContext k table) (n : Nat) :
    Quiet k (k.setOpenFileOffset desc.entry.openFileId desc.openFile n) :=
  openFiles k _ (FilesKept.insert desc.openFilePresent rfl (.refl _))

theorem eraseFile (k : KernelData) (id : OpenFileId) :
    Quiet k {k with openFiles := k.openFiles.erase id} := openFiles k _ (FilesKept.erase k id)

theorem consume (k : KernelData) (id : OpenFileId) : Quiet k (k.consumeEventfdCounter id).2 := by
  unfold KernelData.consumeEventfdCounter
  split
  · rename_i file found
    split
    · rename_i state tested
      refine openFiles k _ (FilesKept.insert found rfl ?_)
      rcases file with ⟨target, offset, status⟩
      cases target <;> first | exact .inr (.inr (.inl ⟨_, _, rfl, rfl⟩)) | cases tested
    · exact .refl _
    · exact .refl _
  · exact .refl _

theorem modifyKvmVm (k : KernelData) (id : KvmVmId) (f : Kvm.Vm → Kvm.Vm) :
    Quiet k (k.modifyKvmVm id f) := same

theorem irq (k : KernelData) (vm : KvmVmId) : Quiet k (k.releaseKvmVmIrqfds vm) := by
  unfold KernelData.releaseKvmVmIrqfds
  split
  · exact .refl _
  · try dsimp only
    refine Quiet.trans ?_ (modifyKvmVm _ _ _)
    apply List.foldlRecOn (motive := fun u => Quiet k u) _ _ (.refl _)
    intro u before reg _
    try dsimp only
    split
    · exact (before.trans (consume u reg.openFileId)).trans (notifyReady _ _ _)
    · exact before.trans (consume u reg.openFileId)

theorem releaseKvmFiles (k : KernelData) : Quiet k k.releaseKvmFiles := by
  unfold KernelData.releaseKvmFiles
  apply List.foldlRecOn (motive := fun u => Quiet k u) _ _ (.refl _)
  rintro u prior ⟨id, f⟩ _
  dsimp only
  repeat first
    | exact prior
    | exact prior.trans (eraseFile u id)
    | exact (prior.trans (irq u _)).trans (eraseFile _ id)
    | split

theorem releaseKvm (k : KernelData) (space : AddressSpaceId) («slots» : KvmVmId → Bool) :
    Quiet k (k.releaseKvm space «slots») := by
  unfold KernelData.releaseKvm
  apply List.foldlRecOn (motive := fun u => Quiet k u) _ _ (releaseKvmFiles k)
  rintro u prior ⟨id, vm⟩ _
  dsimp only
  split
  · exact prior
  · unfold KernelData.destroyKvmVm
    repeat first
      | exact prior.trans same
      | exact (prior.trans (unmapPages ..)).trans same
      | split

end Quiet

/-! ## The current task -/

theorem run_getCurrent {ctx last : Context} {tid : Tid} (ran : getCurrent.run ctx = .ok (tid, last)) :
    last = ctx ∧ ctx.kernel.current = some tid := by
  unfold getCurrent at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  split at ran <;> cases ran
  exact ⟨rfl, by assumption⟩

theorem run_getCurrentTask {ctx last : Context} {task : Task}
    (ran : getCurrentTask.run ctx = .ok (task, last)) :
    last = ctx ∧ ctx.kernel.currentTask? = some task := by
  unfold getCurrentTask at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  split at ran <;> cases ran
  exact ⟨rfl, by assumption⟩

/-- Replace the current task by one in the same process, address space and descriptor table
whose saved entry, if any, is the one the call had pending. -/
theorem Handled.setCurrent {k : KernelData} {tid : Tid} {task new : Task}
    (current : k.current = some tid) (found : k.task? tid = some task)
    (space : new.space = task.space) (table : new.fileTable = task.fileTable)
    (group : new.process = task.process)
    (calls : ∀ entry, new.phase = .syscall entry → task.phase = .syscall entry)
    (waits : ∀ entry, ChildWaiting new.phase entry →
      ChildWaiting task.phase entry ∨ task.phase = .syscall entry)
    (rseq : task.rseq = none → new.rseq = none := by exact fun none => none)
    (saved : NotFork k → tid = pid1 → Coverage.PhaseKept task.phase new.phase)
    (filters : new.seccompFilters = task.seccompFilters := by rfl)
    (user : new.phase = .user → task.phase = .user := by first | exact id | exact fun h => by cases h)
    (fault : new.signalFault = task.signalFault := by rfl) :
    Handled k (k.setTask tid new) := by
  refine ⟨⟨fun _ => rfl, .refl _, .refl _, ?_⟩, fun ready => ⟨ready.root, ?_, ready.actions⟩,
    fun plain => ⟨Coverage.Pid1Kept.setTask k tid new
      (fun same => ⟨task, same ▸ found, saved plain same⟩), id⟩, HandlerTasks.setTask found (Prod.ext filters fault) user⟩
  · intro other present got
    rw [task?_setTask] at got
    split at got
    · rename_i eq; subst eq
      cases got
      exact ⟨task, found, space, table, fun entry pending => ⟨calls entry pending, fun c => c⟩,
        fun entry waiting => (waits entry waiting).imp id (fun pending => ⟨pending, current⟩), rseq⟩
    · exact ⟨present, got, rfl, rfl, fun _ pending => ⟨pending, fun c => c⟩,
        fun _ waiting => .inl waiting, fun none => none⟩
  · rw [task?_setTask]
    split
    · rename_i eq; subst eq
      have old := ready.init
      rw [found] at old
      simpa only [Option.map_some, group] using old
    · exact ready.init

theorem run_getSyscallEntry {ctx last : Context} {entry : SyscallEntry}
    (ran : getSyscallEntry.run ctx = .ok (entry, last)) :
    last = ctx ∧ ∃ task, ctx.kernel.currentTask? = some task ∧ task.phase = .syscall entry := by
  unfold getSyscallEntry at ran
  obtain ⟨task, c1, first, rest⟩ := run_bind_ok ran
  obtain ⟨eq, found⟩ := run_getCurrentTask first
  subst eq
  split at rest
  · cases rest
    exact ⟨rfl, task, found, by assumption⟩
  · cases rest

theorem run_modifyCurrentTask {f : Task → Task} {ctx last : Context} {v : Unit}
    (ran : (modifyCurrentTask f).run ctx = .ok (v, last)) :
    ∃ tid task, ctx.kernel.current = some tid ∧ ctx.kernel.task? tid = some task ∧
      last.kernel = ctx.kernel.setTask tid (f task) := by
  unfold modifyCurrentTask at ran
  obtain ⟨tid, c1, first, rest1⟩ := run_bind_ok ran
  obtain ⟨eq1, current⟩ := run_getCurrent first
  subst eq1
  obtain ⟨task, c2, second, rest2⟩ := run_bind_ok rest1
  obtain ⟨eq2, found⟩ := run_getCurrentTask second
  subst eq2
  refine ⟨tid, task, current, ?_, ?_⟩
  · simpa only [KernelData.currentTask?, current, Option.bind_some] using found
  · cases rest2
    rfl

namespace Walk

theorem modify_current (f : Task → Task)
    (space : ∀ t, (f t).space = t.space) (table : ∀ t, (f t).fileTable = t.fileTable)
    (group : ∀ t, (f t).process = t.process)
    (calls : ∀ t entry, (f t).phase = .syscall entry → t.phase = .syscall entry)
    (waits : ∀ t entry, ChildWaiting (f t).phase entry →
      ChildWaiting t.phase entry ∨ t.phase = .syscall entry)
    (rseq : ∀ t, t.rseq = none → (f t).rseq = none := by exact fun _ none => none)
    (saved : ∀ t, Coverage.PhaseKept t.phase (f t).phase := by
      exact fun _ => Coverage.PhaseKept.refl _)
    (filters : ∀ t, (f t).seccompFilters = t.seccompFilters := by exact fun _ => rfl)
    (user : ∀ t, (f t).phase = .user → t.phase = .user := by exact fun _ h => h)
    (fault : ∀ t, (f t).signalFault = t.signalFault := by exact fun _ => rfl) :
    Action (modifyCurrentTask f) := by
  intro ctx last value ran
  obtain ⟨tid, task, current, found, kernel⟩ := run_modifyCurrentTask ran
  rw [kernel]
  exact Handled.setCurrent current found (space task) (table task) (group task) (calls task)
    (waits task) (rseq task) (fun _ _ => saved task) (filters task) (user task) (fault task)

/-- A handler parks its caller on a wait: the caller keeps the entry it had pending. -/
theorem blocking (wait : Wait) : Action (block wait) := by
  intro ctx last value ran
  unfold block at ran
  obtain ⟨entry, c1, first, rest1⟩ := run_bind_ok ran
  obtain ⟨eq, held, running, phase⟩ := run_getSyscallEntry first
  subst eq
  obtain ⟨u, c2, second, rest2⟩ := run_bind_ok rest1
  obtain ⟨tid, task, current, found, kernel⟩ := run_modifyCurrentTask second
  cases rest2
  rw [kernel]
  have same : held = task := by
    have lookup : c1.kernel.task? tid = some held := by
      simpa only [KernelData.currentTask?, current, Option.bind_some] using running
    exact Option.some.inj (lookup.symm.trans found)
  subst same
  refine Handled.setCurrent current found rfl rfl rfl
    (fun _ bad => Task.Phase.noConfusion bad) (fun e waiting => .inr ?_) (saved := ?_)
  · rcases waiting with ⟨_, same⟩ | ⟨_, bad⟩
    · cases same; exact phase
    · exact Task.Phase.noConfusion bad
  · intro plain same
    rw [phase]
    exact Or.inr ⟨rfl, plain held entry (same ▸ current) (same ▸ found) phase⟩

/-- A loop over a list whose every step is an action. -/
theorem loop {α β : Type} (items : List α) (init : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x b, Action (f x b)) : Action (forIn items init f) := by
  induction items generalizing init with
  | nil => exact ret init
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine bind (each x init) (fun step => ?_)
    cases step with
    | done b => exact ret b
    | yield b => exact ih b

/-- The driver sweep that follows a call returning to user mode. -/
theorem driver (space : AddressSpaceId) : Action (Driver.releaseUnheld space) := by
  apply From.action
  intro k
  unfold Driver.releaseUnheld Kvm.releaseUnheld
  refine From.getContext _ (fun ctx saved => ?_)
  refine From.seq (From.of_action (loop _ _ _ (fun id acc => ?_)))
    (fun failed => From.set (saved.trans (.of_quiet (Quiet.releaseKvm ..))))
  unfold Kvm.ApicSlotDeletion.read
  repeat' first | with_reducible exact succeeds _ | walk_step

/-! ## Handlers with a result to track -/

/-- Every successful run of `op` leaves `Handled`, and its value satisfies `post`. -/
def Yields {α : Type} (op : SysM α) (post : α → Prop) : Prop :=
  ∀ {ctx next value}, op.run ctx = .ok (value, next) → Handled ctx.kernel next.kernel ∧ post value

/-- A handler's outcome is neither the restore of a signal frame nor `execve`'s. -/
def NoRestore (out : Outcome) : Prop :=
  (∀ context fp, out ≠ .restores context fp) ∧ ∀ entry stack, out ≠ .executes entry stack

namespace Yields

theorem bind {α β : Type} {a : SysM α} {f : α → SysM β} {post : β → Prop}
    (first : Action a) (rest : ∀ x, Yields (f x) post) : Yields (a >>= f) post := by
  intro ctx last value ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  obtain ⟨handled, good⟩ := rest x right
  exact ⟨(first left).trans handled, good⟩

theorem bind_post {α β : Type} {a : SysM α} {f : α → SysM β} {mid : α → Prop} {post : β → Prop}
    (first : Yields a mid) (rest : ∀ x, mid x → Yields (f x) post) : Yields (a >>= f) post := by
  intro ctx last value ran
  obtain ⟨x, between, left, right⟩ := run_bind_ok ran
  obtain ⟨early, known⟩ := first left
  obtain ⟨handled, good⟩ := rest x known right
  exact ⟨early.trans handled, good⟩

theorem ret {α : Type} {post : α → Prop} (x : α) (good : post x) : Yields (pure x : SysM α) post := by
  rintro _ _ _ ⟨⟩; exact ⟨.refl _, good⟩

theorem stop {α : Type} {post : α → Prop} (err : Stop) : Yields (throw err : SysM α) post := by
  rintro _ _ _ ⟨⟩

theorem returns (value : BitVec 64) : Yields (pure (Outcome.returns value) : SysM Outcome) NoRestore :=
  ret _ (⟨fun _ _ => nofun, fun _ _ => nofun⟩)

theorem blocked : Yields (pure Outcome.blocked : SysM Outcome) NoRestore :=
  ret _ (⟨fun _ _ => nofun, fun _ _ => nofun⟩)

theorem exits : Yields (pure Outcome.exits : SysM Outcome) NoRestore :=
  ret _ (⟨fun _ _ => nofun, fun _ _ => nofun⟩)

theorem branch {α : Type} {post : α → Prop} (c : Prop) [Decidable c] (yes no : SysM α)
    (left : Yields yes post) (right : Yields no post) : Yields (if c then yes else no) post := by
  split <;> assumption

theorem blocking (wait : Wait) : Yields (block wait) NoRestore := by
  intro ctx last value ran
  refine ⟨Walk.blocking wait ran, ?_⟩
  unfold block at ran
  obtain ⟨_, _, _, rest⟩ := run_bind_ok ran
  obtain ⟨_, _, _, tail⟩ := run_bind_ok rest
  cases tail
  exact ⟨fun _ _ => nofun, fun _ _ => nofun⟩

theorem returning {body : RawArguments → SysM (BitVec 64)} {raw : RawArguments}
    (footprint : Action (body raw)) : Yields (Handler.returning body raw) NoRestore := by
  intro ctx last value ran
  unfold Handler.returning at ran
  rw [StateT.run_map] at ran
  cases inner : (body raw).run ctx with
  | error stop => rw [inner] at ran; cases ran
  | ok pair =>
    obtain ⟨v, mid⟩ := pair
    rw [inner] at ran
    cases ran
    exact ⟨footprint inner, ⟨fun _ _ => nofun, fun _ _ => nofun⟩⟩

theorem growing {α : Type} {body : SysM α} {post : α → Prop} (keeps : Yields body post) :
    Yields (growingStacks body) post := by
  intro ctx next v ran
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · rename_i stack mapping
        obtain ⟨handled, good⟩ := ih _ _ ran
        exact ⟨(Handled.of_quiet (Quiet.grow ..)).trans handled, good⟩
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact keeps accepted
    · contradiction

/-- A catalog dispatch: the handler, then the driver sweep if it returns. -/
theorem dispatch_at {k : KernelData} {nr : BitVec 64} {raw answers cpu result} {handler : Handler}
    {post : Outcome → Prop} (which : catalog.lookup nr = some handler)
    (footprint : ∀ {last out},
      (handler raw).run { kernel := k, answers := answers, cpu := cpu } = .ok (out, last) →
      Handled k last.kernel ∧ post out)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) :
    Handled k result.kernel ∧ post result.outcome := by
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
      · first
          | cases done
          | simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at done
      · cases done; exact ⟨rfl, rfl⟩
    rw [shape.1, shape.2]
    unfold withDriverReleaseOnReturn at eq
    obtain ⟨inner, mid, bodyRan, rest⟩ := run_bind_ok eq
    obtain ⟨handled, good⟩ := footprint bodyRan
    dsimp only at rest
    split at rest
    · obtain ⟨caller, c1, got, rest1⟩ := run_bind_ok rest
      obtain ⟨same, _⟩ := run_getCurrentTask got
      subst same
      obtain ⟨_, c2, sweep, tail⟩ := run_bind_ok rest1
      cases tail
      exact ⟨handled.trans (driver _ sweep), good⟩
    · cases rest
      exact ⟨handled, good⟩

theorem dispatch {k : KernelData} {nr : BitVec 64} {raw answers cpu result} {handler : Handler}
    {post : Outcome → Prop} (which : catalog.lookup nr = some handler)
    (footprint : Yields (handler raw) post)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) :
    Handled k result.kernel ∧ post result.outcome :=
  dispatch_at which (fun ran => footprint ran) done

end Yields

/-- A handler tail carried from an earlier kernel: `Handled origin` is kept and the outcome is not
a signal-frame restore. -/
def Ends (origin : KernelData) (op : SysM Outcome) : Prop :=
  ∀ {ctx last out}, Handled origin ctx.kernel → op.run ctx = .ok (out, last) →
    Handled origin last.kernel ∧ NoRestore out

namespace Ends

theorem seq {k : KernelData} {α : Type} {op : SysM α} {f : α → SysM Outcome}
    (first : From k op) (rest : ∀ v, Ends k (f v)) : Ends k (op >>= f) := by
  intro ctx last out prior ran
  obtain ⟨v, mid, read, tail⟩ := run_bind_ok ran
  exact rest v (first prior read) tail

theorem getContext {k : KernelData} (f : Context → SysM Outcome)
    (next : ∀ ctx, Handled k ctx.kernel → Ends k (f ctx)) : Ends k (get >>= f) :=
  fun {ctx _ _} prior ran =>
    next ctx prior prior (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

theorem of_yields {k : KernelData} {op : SysM Outcome} (yields : Yields op NoRestore) : Ends k op :=
  fun prior ran => ⟨prior.trans (yields ran).1, (yields ran).2⟩

theorem yields {op : SysM Outcome} (carried : ∀ k, Ends k op) : Yields op NoRestore :=
  fun {ctx _ _} ran => carried ctx.kernel (.refl _) ran

theorem returns {k : KernelData} (value : BitVec 64) :
    Ends k (pure (Outcome.returns value) : SysM Outcome) := of_yields (Yields.returns value)

theorem stop {k : KernelData} (err : Stop) : Ends k (throw err : SysM Outcome) := by
  rintro _ _ _ _ ⟨⟩

theorem blocking {k : KernelData} (wait : Wait) : Ends k (block wait) :=
  of_yields (Yields.blocking wait)

theorem branch {k : KernelData} (c : Prop) [Decidable c] (yes no : SysM Outcome)
    (left : Ends k yes) (right : Ends k no) : Ends k (if c then yes else no) := by
  split <;> assumption

/-- `return ← op`. -/
theorem bind_pure {k : KernelData} {op : SysM Outcome} («ends» : Ends k op) :
    Ends k (op >>= fun out => pure out) := by
  intro ctx last out prior ran
  obtain ⟨v, mid, first, rest⟩ := run_bind_ok ran
  cases rest
  exact «ends» prior first

end Ends

/-- One structural step of a handler tail carried from an earlier kernel. -/
macro "ends_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Walk.Ends.returns _
  | with_reducible exact Walk.Ends.blocking _
  | with_reducible apply Walk.Ends.stop
  | with_reducible refine Walk.Ends.getContext _ (fun _ saved => ?_)
  | with_reducible refine Walk.Ends.bind_pure ?_
  | with_reducible refine Walk.Ends.seq ?_ (fun _ => ?_)
  | with_reducible apply Walk.Ends.branch)

/-- One structural step of a walk that ends in an outcome. -/
macro "yields_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Walk.Yields.blocking _
  | with_reducible exact Walk.Yields.returns _
  | with_reducible exact Walk.Yields.blocked
  | with_reducible exact Walk.Yields.exits
  | with_reducible apply Walk.Yields.stop
  | with_reducible refine Walk.Yields.bind_post (Walk.Yields.blocking _) (fun _ good => Walk.Yields.ret _ good)
  | with_reducible refine Walk.Yields.bind ?_ (fun _ => ?_)
  | with_reducible apply Walk.Yields.branch)

end Walk

end ProvableZdr.Gate.Proof
