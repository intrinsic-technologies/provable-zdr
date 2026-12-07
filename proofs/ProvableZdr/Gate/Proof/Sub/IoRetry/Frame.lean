import ProvableZdr.Gate.Proof.Sub.IoRetry.Body

/-! # Retried transfers: assembly

`ioRetryFrame_of`: from `BodyFrames`, `RetryGrowthOwn` and two source facts (every reference of
the transfer wait is held by a descriptor; a child's transfer is a pipe transfer), the resume
step keeps `IoRetryFrame`. The step is stack growth of the caller's space (`Grown`), one retry
(`Resume.RetryTrace`: started, chosen body, recorded outcome, restored selection, release of the
wait's unheld references) and the driver sweep, which a KVM-free kernel skips. -/

namespace ProvableZdr.Gate.Proof.Sub.IoRetry
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Extra.KernelStop (IoDescriptions)

/-- A descriptor of some table names the open description `file`. -/
def Retains (k : KernelData) (file : OpenFileId) : Prop :=
  ∃ id table fd desc, k.fileTable? id = some table ∧ table.descriptors.get? fd = some desc ∧
    desc.openFileId = file

theorem Retains.held {k : KernelData} {file} (ref : Retains k file) : k.openFileHeld file = true := by
  obtain ⟨id, table, fd, entry, found, look, rfl⟩ := ref
  exact TwoProcessFrame.held_of_descriptor k found look

theorem Retains.of_tables {k u : KernelData} {file} (ref : Retains k file)
    (same : u.fileTables = k.fileTables) : Retains u file := by
  obtain ⟨id, table, fd, entry, found, look, eq⟩ := ref
  exact ⟨id, table, fd, entry, by simpa only [KernelData.fileTable?, same] using found, look, eq⟩

/-! ## Stack growth -/

/-- Stack growth of space `sid` from `k` to `g`: only `sid` and the backing store change. -/
structure Grown (sid : AddressSpaceId) (k g : KernelData) : Prop where
  tasks : g.tasks = k.tasks
  processes : g.processes = k.processes
  current : g.current = k.current
  fileTables : g.fileTables = k.fileTables
  openFiles : g.openFiles = k.openFiles
  sockets : g.sockets = k.sockets
  pipes : g.pipes = k.pipes
  fs : g.fileSystem = k.fileSystem
  ident : g.nextPidIdentity = k.nextPidIdentity
  peers : ∀ j, j ≠ sid → g.space? j = k.space? j
  exe : ∀ j, (g.space? j).bind (·.executable) = (k.space? j).bind (·.executable)

namespace Grown

theorem refl (sid : AddressSpaceId) (k : KernelData) : Grown sid k k :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem trans {sid : AddressSpaceId} {a b c : KernelData} (ab : Grown sid a b) (bc : Grown sid b c) :
    Grown sid a c :=
  ⟨bc.tasks.trans ab.tasks, bc.processes.trans ab.processes, bc.current.trans ab.current,
    bc.fileTables.trans ab.fileTables, bc.openFiles.trans ab.openFiles, bc.sockets.trans ab.sockets,
    bc.pipes.trans ab.pipes, bc.fs.trans ab.fs, bc.ident.trans ab.ident,
    fun j ne => (bc.peers j ne).trans (ab.peers j ne), fun j => (bc.exe j).trans (ab.exe j)⟩

private theorem space?_modify (k : KernelData) (id j : AddressSpaceId) (f : AddressSpace → AddressSpace)
    (ne : id ≠ j) : (k.modifySpace id f).space? j = k.space? j := by
  change (k.spaces.modify id f)[j]? = k.spaces[j]?
  rw [Std.TreeMap.getElem?_modify]
  simp [ne]

theorem grow (k : KernelData) (sid : AddressSpaceId) (start count perm kind) :
    Grown sid k (StackGrowth.grow k sid start count perm kind) := by
  have quiet := Quiet.grow k sid start count perm kind
  unfold StackGrowth.grow
  split
  · exact refl sid k
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j ne => ?_, ?_⟩
    · rw [space?_modify _ _ _ _ (Ne.symm ne)]
      unfold KernelData.mapFreshPages
      exact space?_modify _ _ _ _ (Ne.symm ne)
    · intro j
      have e := quiet.exe j
      unfold StackGrowth.grow at e
      simpa only [show (count == 0) = false from by simpa using ‹¬(count == 0) = true›,
        Bool.false_eq_true, ite_false] using e

end Grown

/-! ## One retry -/

/-- The tables a recorded outcome, a restored selection and an empty release leave as the body
left them. -/
structure SameTables (final mid : KernelData) : Prop where
  processes : final.processes = mid.processes
  spaces : final.spaces = mid.spaces
  fs : final.fileSystem = mid.fileSystem
  ident : final.nextPidIdentity = mid.nextPidIdentity
  sockets : final.sockets = mid.sockets
  openFiles : final.openFiles = mid.openFiles
  pipes : final.pipes = mid.pipes
  fileTables : final.fileTables = mid.fileTables

theorem IoRetrySockets.over {g mid final : KernelData} (socks : IoRetrySockets g mid)
    (sockets : final.sockets = mid.sockets) (files : final.openFiles = mid.openFiles)
    (ident : final.nextPidIdentity = mid.nextPidIdentity) : IoRetrySockets g final := by
  obtain ⟨next, present, errors, waits⟩ := socks
  refine ⟨by rw [sockets]; exact next, fun sid => ?_, fun sid sock' got => ?_, fun w valid => ?_⟩
  · simpa only [KernelData.socket?, sockets] using present sid
  · exact errors sid sock' (by simpa only [KernelData.socket?, sockets] using got)
  · rw [sockets, files, ident]; exact waits w valid

theorem IoRetrySockets.under {k g u : KernelData} (socks : IoRetrySockets g u)
    (sockets : g.sockets = k.sockets) (files : g.openFiles = k.openFiles)
    (ident : g.nextPidIdentity = k.nextPidIdentity) : IoRetrySockets k u := by
  obtain ⟨next, present, errors, waits⟩ := socks
  refine ⟨by rw [next, sockets], fun sid => ?_, fun sid sock' got => ?_, fun w valid => ?_⟩
  · simpa only [KernelData.socket?, sockets] using present sid
  · simpa only [KernelData.socket?, sockets] using errors sid sock' got
  · exact waits w (by rw [sockets, files, ident]; exact valid)

theorem descriptions_over {g mid final : KernelData} (descs : IoDescriptions g mid)
    (files : final.openFiles = mid.openFiles) (pipes : final.pipes = mid.pipes) : IoDescriptions g final := by
  obtain ⟨kept, added, live⟩ := descs
  refine ⟨fun id before was => ?_, fun id after got none => ?_, fun p old => ?_⟩
  · rw [files]; exact kept id before was
  · exact added id after (by rw [files] at got; exact got) none
  · simpa only [KernelData.pipe?, pipes] using live p old

theorem descriptions_under {k g u : KernelData} (descs : IoDescriptions g u)
    (files : g.openFiles = k.openFiles) (pipes : g.pipes = k.pipes) : IoDescriptions k u := by
  obtain ⟨kept, added, live⟩ := descs
  refine ⟨fun id before was => ?_, fun id after got none => ?_, fun p old => ?_⟩
  · exact kept id before (by rw [files]; exact was)
  · exact added id after got (by rw [files]; exact none)
  · exact live p (by simpa only [KernelData.pipe?, pipes] using old)

/-- The frame of one retry from the body's post-state and the recorded caller. -/
theorem frame_of_final {g mid final : KernelData} {tid task entry out}
    (post : BodyPost g tid task entry out mid) (same : SameTables final mid)
    (sel : ∀ id, final.current = some id → g.current = some id)
    (others : ∀ id, id ≠ tid → final.task? id = mid.task? id)
    (self : ∃ new, final.task? tid = some new ∧ new.process = task.process ∧ new.space = task.space ∧
      new.robustHead = task.robustHead ∧
      (∀ i ∈ new.pendingSignals, i ∈ task.pendingSignals ∨ i.number = Signal.SIGPIPE) ∧
      (∀ w, new.exitWork = some w → w.childTidStore = none ∧ w.wait = none) ∧
      RetryPhase tid entry new.phase) :
    IoRetryFrame g final tid task entry := by
  have space (j) : final.space? j = mid.space? j := by simp only [KernelData.space?, same.spaces]
  refine ⟨⟨sel, fun pid p' got => post.groups pid p' (by simpa only [KernelData.process?, same.processes] using got),
    fun j => (space j) ▸ post.exe j, fun id ne => (others id ne).trans (post.others id ne),
    fun j ne => (space j).trans (post.peers j ne), same.fs.trans post.fs, same.ident.trans post.ident,
    self, fun child sid => ?_⟩, post.socks.over same.sockets same.openFiles same.ident,
    descriptions_over post.descriptions same.openFiles same.pipes⟩
  simpa only [KernelData.socket?, same.sockets] using post.sockets child sid

private theorem releaseOrder_nil {wait : Wait} (transfer : TransferWait wait) {held : OpenFileId → Bool}
    (all : ∀ f ∈ wait.references, held f = true) : wait.releaseOrder held = [] := by
  rcases transfer with ⟨f,_,_,rfl⟩ | ⟨f,_,_,rfl⟩ | ⟨f,_,_,_,rfl⟩ | ⟨f,_,_,_,rfl⟩ | ⟨it,rfl⟩ | ⟨it,rfl⟩ <;>
    simp_all [Wait.releaseOrder, Wait.references, SocketWait.references]

set_option maxHeartbeats 1000000 in
/-- One retry of a transfer whose wait references a descriptor holds keeps `IoRetryFrame`. -/
theorem trace_frame (bodies : BodyFrames) {g u : KernelData} {tid task entry wait}
    (src : BodySource g tid task entry wait) (retained : ∀ f ∈ wait.references, Retains g f)
    (trace : Resume.RetryTrace g u tid task entry wait) : IoRetryFrame g u tid task entry := by
  cases trace with
  | @intro body c mid out committed es pick start ran rec release =>
  have post := bodies src pick start ran
  obtain ⟨new, row, proc, space, robust, pending, phase⟩ := post.self
  -- the release finds every reference held by a descriptor and releases nothing
  have tables : committed.fileTables = mid.kernel.fileTables := by
    cases rec <;> rfl
  have done : u = {committed with current := Resume.restoredSelection g committed out} := by
    have held : ∀ f ∈ wait.references,
        ({committed with current := Resume.restoredSelection g committed out} : KernelData).openFileHeld f = true :=
      fun f mem => ((retained f mem).of_tables (tables.trans post.tables)).held
    dsimp only at release
    rw [releaseOrder_nil src.transfer held] at release
    simp only [KernelData.releaseOpenFilesChecked, List.foldlM_nil, pure, Except.pure] at release
    cases release
    rfl
  subst done
  clear release tables
  have selOf (out' : Outcome) (k' : KernelData) (id : Tid)
      (got : Resume.restoredSelection g k' out' = some id) : g.current = some id := by
    unfold Resume.restoredSelection at got
    split at got
    · exact Option.eq_some_of_filter_eq_some got
    · exact got
  cases rec with
  | returns tid' task' value cur found' =>
    simp only [OutPhase] at phase
    obtain ⟨on, -⟩ := phase
    obtain rfl : tid' = tid := Option.some.inj (cur.symm.trans on)
    obtain rfl : task' = new := Option.some.inj (found'.symm.trans row)
    refine frame_of_final post ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun id h => selOf (.returns value) (mid.kernel.setTask tid' (Resume.returnedTask task' entry wait value)) id h) (fun id ne => ?_) ?_
    · change (mid.kernel.setTask tid' _).task? id = _
      simp only [task?_setTask, Ne.symm ne, ↓reduceIte]
    · refine ⟨Resume.returnedTask task' entry wait value, ?_, proc, space, robust, pending, ?_, ?_⟩
      · change (mid.kernel.setTask tid' _).task? tid' = _
        simp only [task?_setTask, ↓reduceIte]
      · intro w got
        unfold Resume.returnedTask Task.exitWork at got
        revert got
        cases Errno.restartCode? value <;> intro got <;> cases got
      · unfold Resume.returnedTask RetryPhase
        dsimp only
        split
        · exact .inr (.inl ⟨_, rfl⟩)
        · exact .inl ⟨_, rfl⟩
  | blocked task' entry' reason cur ph =>
    simp only [OutPhase] at phase
    obtain ⟨on, w, blocked⟩ := phase
    refine frame_of_final post ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun id h => selOf .blocked mid.kernel id h) (fun id ne => rfl) ?_
    refine ⟨new, row, proc, space, robust, pending, ?_, .inr (.inr (.inl ⟨w, blocked⟩))⟩
    intro w' got
    simp [Task.exitWork, blocked] at got
  | exits =>
    simp only [OutPhase] at phase
    obtain ⟨child, work, exiting, store, held⟩ := phase
    refine frame_of_final post ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun id h => selOf .exits mid.kernel id h) (fun id ne => rfl) ?_
    refine ⟨new, row, proc, space, robust, pending, ?_, .inr (.inr (.inr ⟨child, work, exiting⟩))⟩
    intro w' got
    simp only [Task.exitWork, exiting, Option.some.injEq] at got
    subst got
    exact ⟨store, held⟩


/-! ## The whole step -/

/-- Growth of the caller's own space keeps the frame of the retry after it. -/
theorem IoRetryFrame.under {k g u : KernelData} {tid task entry} (grown : Grown task.space k g)
    (frame : IoRetryFrame g u tid task entry) : IoRetryFrame k u tid task entry := by
  obtain ⟨⟨cur, groups, exe, others, peers, fs, ident, self, sockets⟩, socks, descs⟩ := frame
  refine ⟨⟨fun id h => ?_, fun pid p' got => ?_, fun j => (exe j).trans (grown.exe j),
    fun id ne => (others id ne).trans (by simp only [KernelData.task?, grown.tasks]),
    fun j ne => (peers j ne).trans (grown.peers j ne), fs.trans grown.fs, ident.trans grown.ident, self,
    fun child sid => (sockets child sid).trans (by simp only [KernelData.socket?, grown.sockets])⟩,
    socks.under grown.sockets grown.openFiles grown.ident, descriptions_under descs grown.openFiles grown.pipes⟩
  · rw [← grown.current]; exact cur id h
  · obtain ⟨p, got', eq⟩ := groups pid p' got
    exact ⟨p, by simpa only [KernelData.process?, grown.processes] using got', eq⟩

/-- The resources `PeerPagesResume` carries through a retry. -/
abbrev Carried (k : KernelData) : Prop :=
  peerPages k ∧ Files.DeliveryReady k ∧ VM.NoKvm k ∧ OnlyVsockSockets k

/-- One attempt (no stack growth) of the resume of a blocked transfer keeps `IoRetryFrame`. -/
theorem attempt (bodies : BodyFrames) {tid : Tid} {c last : Context} {v} {task entry wait}
    (held : Carried c.kernel) (found : c.kernel.task? tid = some task)
    (blocked : task.phase = .blocked entry wait) (transfer : TransferWait wait)
    (solo : ∀ id t, c.kernel.task? id = some t → t.process = task.process → id = tid)
    (childPipe : tid ≠ pid1 → (∃ f b n, wait = .pipeRead f b n) ∨ (∃ f bs n, wait = .pipeReadv f bs n) ∨
      (∃ f b n d, wait = .pipeWrite f b n d) ∨ (∃ f bs n d, wait = .pipeWritev f bs n d))
    (retained : ∀ f ∈ wait.references, Retains c.kernel f)
    (ran : (withDriverReleaseOnCompletion tid (resumeStep tid)).run c = .ok (v, last)) :
    IoRetryFrame c.kernel last.kernel tid task entry := by
  have waits : ∀ t e w, c.kernel.task? tid = some t → t.phase = .blocked e w → GateWait w := by
    intro t e w got ph
    obtain rfl : task = t := Option.some.inj (found.symm.trans got)
    obtain ⟨rfl, rfl⟩ := Task.Phase.blocked.inj (blocked.symm.trans ph)
    exact transfer.gate
  unfold withDriverReleaseOnCompletion at ran
  have tail := Transfers.run_get_bind ran
  split at tail
  rotate_left
  · cases tail
  obtain ⟨value, mid, act, tail⟩ := run_bind_ok tail
  obtain ⟨t, e, w, found', phase, away, _, trace⟩ := Resume.resumeStep_trace held.2.1 held.2.2.2 waits act
  obtain rfl : task = t := Option.some.inj (found.symm.trans found')
  obtain ⟨rfl, rfl⟩ := Task.Phase.blocked.inj (blocked.symm.trans phase)
  have frame := trace_frame bodies
    ⟨found, blocked, transfer, away, held.2.1, held.2.2.1, held.2.2.2, solo, childPipe⟩ retained trace
  have state := ((privconst% ProvableZdr.Gate.Proof.Machine.PeerPagesResume
    ProvableZdr.Gate.Proof.Fields.PeerPages.Retry.traced) held transfer.gate found trace).1
  have tail := Transfers.run_get_bind tail
  split at tail
  · obtain ⟨_, next, sweep, fin⟩ := run_bind_ok tail
    cases fin
    change Kvm.releaseUnheld _ mid = .ok (_, _) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ state.2.2.1.allKvmReferenced] at sweep
    cases sweep
    exact frame
  · cases tail
    exact frame

/-- The resume of a blocked transfer (stack growths, then one attempt) keeps `IoRetryFrame`. -/
theorem resume_frame (bodies : BodyFrames) (growth : RetryGrowthOwn) {tid : Tid} {c last : Context} {v}
    {task entry wait} (held : Carried c.kernel) (found : c.kernel.task? tid = some task)
    (blocked : task.phase = .blocked entry wait) (transfer : TransferWait wait)
    (solo : ∀ id t, c.kernel.task? id = some t → t.process = task.process → id = tid)
    (childPipe : tid ≠ pid1 → (∃ f b n, wait = .pipeRead f b n) ∨ (∃ f bs n, wait = .pipeReadv f bs n) ∨
      (∃ f b n d, wait = .pipeWrite f b n d) ∨ (∃ f bs n d, wait = .pipeWritev f bs n d))
    (retained : ∀ f ∈ wait.references, Retains c.kernel f)
    (ran : (Syscalls.resume tid).run c = .ok (v, last)) :
    IoRetryFrame c.kernel last.kernel tid task entry := by
  have taskOf {g : KernelData} (grown : Grown task.space c.kernel g) (id : Tid) :
      g.task? id = c.kernel.task? id := by
    simp only [KernelData.task?, grown.tasks]
  unfold Syscalls.resume at ran
  refine KernelFrame.stack_retries_with (S := fun g => Grown task.space c.kernel g ∧ Carried g)
    (Q := fun _ k => IoRetryFrame c.kernel k tid task entry)
    ⟨Grown.refl _ _, held⟩ ?_ ?_ ran
  · intro c' id start count rem stack ⟨grown, now⟩ failed lookup
    obtain rfl : id = task.space.val :=
      growth ((taskOf grown tid).trans found) blocked transfer now.2.1 now.2.2.2 failed
    refine ⟨grown.trans (Grown.grow _ _ _ _ _ _),
      peerPages_step now.1 (PageStep.retryGrowth lookup), ?_⟩
    unfold StackGrowth.grow
    split <;>
      exact ⟨⟨now.2.1.root, now.2.1.init, now.2.1.actions⟩, ⟨now.2.2.1.files, now.2.2.1.vms⟩, now.2.2.2⟩
  · intro c' u value ⟨grown, now⟩ done
    refine IoRetryFrame.under grown (attempt bodies now ((taskOf grown tid).trans found) blocked transfer
      (fun id t got same => solo id t ((taskOf grown id).symm.trans got) same) childPipe
      (fun f mem => (retained f mem).of_tables grown.fileTables) done)

/-- Every task leads its own group, so a task is the only one of its process. -/
theorem solo_of_leaders {k : KernelData} {tid : Tid} {task : Task} (leaders : Procs.TaskLeaders k)
    (found : k.task? tid = some task) : ∀ id t, k.task? id = some t → t.process = task.process → id = tid := by
  intro id t got same
  rw [leaders _ _ got, leaders _ _ found] at same
  have hv : id.val = tid.val := congrArg ProcessId.val same
  cases id; cases tid
  exact congrArg Tid.mk hv

end ProvableZdr.Gate.Proof.Sub.IoRetry
