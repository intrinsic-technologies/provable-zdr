import ProvableZdr.Gate.Proof.Machine.ChildTransfers
import ProvableZdr.Gate.Proof.Machine.ChildWalk
import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Proof.Files.Reply
import ProvableZdr.Gate.Contracts.Cleanup.ReturnValue
import ProvableZdr.Gate.Contracts.Cleanup.OpenEvents
import ProvableZdr.Gate.Proof.Machine.Extra.ReleaseResources
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.AliveCleanup
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkCarry
import ProvableZdr.Gate.TraceProofs.ChildWalk

/-! # PID 1's close beside the engine: the kernel frame

PID 1 closes slot 2, 5 or 7 while the engine has a task (`SinkCloses.liveCloseFd`). None of these
slots names a socket (`Pid1FdsSlots`), so the close returns with no event (`closeReplyFrame`, the
`close_reply_frame` of `Sub.HandlerWalks` for any non-socket description). Its kernel (`CloseKept`) keeps
every table but PID 1's descriptor table and the open descriptions and pipes; a description still
held once PID 1's descriptor is erased keeps its row, and a pipe such a description names keeps its
row (`closeOutcomeKept`).

The current record's sink stays read by PID 1's slot 4 (`sinkReaderAt`), and a parked engine's mode
survives a kernel that keeps its tables, its pipes and the open descriptions (`parkedFrame`). -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.EngineProjection

private theorem returningBody {k nr args answers cpu r body}
    (route : catalog.lookup nr = some (Handler.returning body))
    (raw : Syscalls.execute k nr args answers cpu = .ok r) :
    ∃ value last, (body args).run ⟨k, answers, [], none, cpu⟩ = .ok (value,last) ∧
      r.outcome = .returns value ∧ r.events = last.events ∧ (VM.NoKvm last.kernel → r.kernel = last.kernel) := by
  obtain ⟨last, ran, events, _, same⟩ := Cleanup.OpenEvents.dispatch_outcome_release route raw
  unfold Handler.returning at ran
  rw [StateT.run_map] at ran
  cases h : (body args).run ⟨k,answers,[],none,cpu⟩ with
  | error err => rw [h] at ran; contradiction
  | ok choice =>
    obtain ⟨v,ctx⟩ := choice
    rw [h] at ran
    obtain ⟨out, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
    exact ⟨v, _, rfl, out.symm, events, same⟩

/-- A checked close of a description that is not a socket and reaches no release gap is quiet. -/
private theorem quietReady {k : KernelData} {id f}
    (atFile : k.openFiles.openFiles.get? id = some f) (notSocket : ∀ sid, f.target ≠ .socket sid)
    (gap : k.watchedReleaseGap? id = none) : VM.QuietCloseFile k id := by
  refine ⟨?_, ?_⟩
  · intro opened found pipe target path
    cases Option.some.inj (atFile.symm.trans found)
    have held : k.openFileHeld id = k.openFileHeldByDescriptorOrWait id := by
      simp only [Std.TreeMap.get?_eq_getElem?] at atFile
      simp [KernelData.openFileHeld, KernelData.openFileHeldByDriver, KernelData.openFileHeldByKvm,
        KernelData.openFileHeldByVcpuMapping, KernelData.openFileHeldByKvmRun, atFile, target,
        OpenTarget.testKvmObject]
    cases holding : k.openFileHeld id with
    | true => exact Or.inl (held.symm.trans holding)
    | false =>
      right
      cases watched : k.openFileWatchedByScanningEpoll id with
      | false => rfl
      | true =>
        rw [Std.TreeMap.get?_eq_getElem?] at atFile
        simp [KernelData.watchedReleaseGap?, KernelData.pipeReleaseGap?, OpenTarget.testPipe, holding, atFile, path, watched, target] at gap
  · intro opened found sid socket
    cases Option.some.inj (atFile.symm.trans found)
    exact (notSocket sid socket).elim

/-- `Sub.HandlerWalks.close_dispatch` for a descriptor naming no socket: an accepted close returns with
no event, removing the descriptor or returning EBADF. -/
theorem closeDispatch {k : KernelData} {args answers cpu r} {task : Task}
    (cur : k.currentTask? = some task) (safe : VM.NoKvm k)
    (notSocket : ∀ table entry f, k.currentFileTable? = some table →
      table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry →
      k.openFiles.openFiles.get? entry.openFileId = some f → ∀ sid, f.target ≠ .socket sid)
    (raw : Syscalls.execute k 3 args answers cpu = .ok r) :
    ∃ v, r.outcome = .returns v ∧ r.events = [] ∧ VM.CloseOutcome k args v r.kernel := by
  have route : catalog.lookup 3 = some (Handler.returning fun raw => Close.execute (.decode raw)) := rfl
  obtain ⟨v,last,ran,out,events,done_⟩ := returningBody route raw
  let ctx : Context := ⟨k,answers,[],none,cpu⟩
  let fd := (args.arg1.setWidth 32).toNat
  change (Close.execute (Close.Arguments.decode args)).run ctx = .ok (v,last) at ran
  rw [Close.execute_eq] at ran
  unfold Close.executeE Close.Arguments.decode at ran
  have one := Transfers.run_get_bind ran
  obtain ⟨table, c1, getTable, cont⟩ := run_bind_ok one
  obtain ⟨rfl, files⟩ := Transfers.run_getFileTable getTable
  obtain ⟨d, c2, desc, tail⟩ := run_bind_ok cont
  have missing (lookup : (descriptorContext? k table fd).run ctx = pure (none,ctx))
      (absent : ∀ entry, table.descriptors.get? fd = some entry → k.openFiles.openFiles.get? entry.openFileId = none) :
      ∃ n, r.outcome = .returns n ∧ r.events = [] ∧ VM.CloseOutcome k args n r.kernel := by
    change (descriptorContext? k table fd).run ctx = .ok (d,c2) at desc
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (lookup.symm.trans desc))
    have eq : (Errno.EBADF.result,ctx) = (v,last) := Except.ok.inj tail
    obtain ⟨val, state⟩ := Prod.mk.inj eq
    have same : r.kernel = k := (done_ (state ▸ safe)).trans (congrArg Context.kernel state.symm)
    exact ⟨_, out.trans (congrArg Syscalls.Outcome.returns val.symm), events.trans (congrArg Context.events state.symm),
      same.symm ▸ VM.CloseOutcome.badf files absent⟩
  cases descriptor : table.descriptors.get? fd with
  | none =>
    exact missing (VM.descriptorContext_run_none k table fd ctx descriptor)
      (fun _ slot => by rw [descriptor] at slot; cases slot)
  | some entry =>
    cases opened : k.openFiles.openFiles.get? entry.openFileId with
    | none =>
      exact missing (VM.descriptorContext_run_dangling k table fd entry ctx descriptor opened)
        (fun _ slot => Option.some.inj (descriptor.symm.trans slot) ▸ opened)
    | some file =>
      have plain := notSocket table entry file files descriptor opened
      have lookup := VM.descriptorContext_run k table fd entry file ctx descriptor opened
      change (descriptorContext? k table fd).run ctx = .ok (d,c2) at desc
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (lookup.symm.trans desc))
      obtain ⟨caller,c3,callerRun,body⟩ := run_bind_ok tail
      obtain ⟨rfl,which⟩ := run_getCurrentTask callerRun
      cases Option.some.inj (cur.symm.trans which)
      dsimp only at body
      split at body
      · obtain ⟨_, _, bad, _⟩ := run_bind_ok body
        cases bad
      · rename_i gap
        let closed := k.modifyFileTable task.fileTable (·.erase fd)
        have noGap : closed.watchedReleaseGap? entry.openFileId = none := by
          cases g : closed.watchedReleaseGap? entry.openFileId with
          | none => rfl
          | some reason => exact (gap reason g).elim
        have q : VM.QuietCloseFile closed entry.openFileId := quietReady (k := closed) opened plain noGap
        have ready : VM.CloseReady k args := ⟨⟨task, table, cur, files, fun row slot => by
          cases Option.some.inj (descriptor.symm.trans slot)
          exact ⟨by rw [opened]; rfl, q⟩⟩, safe⟩
        rcases VM.close_every_of_ready (cpu := cpu) k args answers ready with ⟨err, stop⟩ | ⟨value,k',how,run⟩
        · change Syscalls.execute k 3 args answers cpu = _ at stop
          rw [raw] at stop
          contradiction
        · cases Except.ok.inj (raw.symm.trans run)
          exact ⟨value, rfl, rfl, how⟩

/-- `Sub.HandlerWalks.close_reply_frame` for a PID-1 descriptor naming no socket: the reply emits
nothing, and the kernel after it is the close's kernel with PID 1 back in user mode. -/
theorem closeReplyFrame {h s w u es c answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 3)
    (notSocket : ∀ f, descriptorFile? s pid1 (c.args.arg1.setWidth 32).toNat = some f →
      ∀ sid, f.target ≠ .socket sid) :
    ∃ (p : KernelData.PendingSyscall s.external pid1) (v : BitVec 64) (k : KernelData),
      s.external.pendingSyscall? pid1 = some p ∧ VM.CloseOutcome s.external c.args v k ∧
      es = [] ∧ Control.selected u ∧
      u.external = k.setTask pid1 {p.task with phase := .user} ∧
      ∀ template, HostControls template u s := by
  obtain ⟨ref, pending, number, args, _⟩ := Contracts.Attempt.call_reply rfl seen
  revert ref pending number args
  rw [who]
  intro p pending number args
  have present : s.external.task? pid1 = some p.task := (Contracts.Attempt.ref_task p).1
  have selected : s.external.current = some pid1 := p.selected
  have current : s.external.currentTask? = some p.task := by simp [KernelData.currentTask?, selected, present]
  obtain ⟨r, ran, done_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen who
  rw [nr] at ran
  obtain ⟨v, out, events, how⟩ := closeDispatch current inv.endpoint.noKvm (args := c.args)
    (by
      intro table entry f tbl slot opened
      apply notSocket f
      have row : s.external.fileTable? p.task.fileTable = some table := by
        simpa [KernelData.currentFileTable?, current] using tbl
      simp only [descriptorFile?, Option.bind_eq_bind, present, row, slot, opened, Option.bind_some]) ran
  have tasks := (how.kept inv.endpoint.noKvm).2.1
  have same : r.kernel.task? pid1 = s.external.task? pid1 := by simp only [KernelData.task?, tasks]
  have quiet (t) (row : r.kernel.task? pid1 = some t) : t.signalPending = false ∧ t.rseqNotify = false :=
    ⟨inv.endpoint.pid1Quiet.not_pending (same ▸ row), (mi.pid1.settled t (same ▸ row)).notify⟩
  obtain ⟨_,afterEvents,_⟩ := (Cleanup.completed_reply_value out (fun t row => (quiet t row).1) done_).2
  obtain ⟨caller, rfl⟩ := Contracts.Attempt.complete_returns out quiet done_
  obtain ⟨_,callerAt,_⟩ := pendingSyscall_lookup caller
  have sameTask : caller.task = p.task := Option.some.inj ((same ▸ callerAt).symm.trans present)
  have post : (Engine.resumeSyscall {s with external := r.kernel} caller
      (Engine.returnFromSyscall caller.entry v)).external = r.kernel.setTask pid1 {p.task with phase := .user} := by
    rw [← sameTask]; rfl
  refine ⟨p,v,r.kernel,pending,how,afterEvents.trans events,?_,post,fun _ => rfl⟩
  exact ⟨by rw [post]; exact caller.selected, by simp [post,task?_setTask,Task.Phase.isUser]⟩

/-- The final release of a description, with no KVM object, edits only the open descriptions and
drops the pipes no description names. -/
theorem releasedShape {k : KernelData} (clean : VM.NoKvm k) (id : OpenFileId) :
    ∃ raw : KernelData, VM.releasedFileResources k id = raw.dropUnopenedPipes ∧ raw.pipes = k.pipes ∧
      raw.fileTables = k.fileTables ∧ raw.fsContexts = k.fsContexts := by
  simp only [VM.releasedFileResources, VM.releaseDriver_noKvm clean id]
  repeat' split
  all_goals exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- Dropping the unopened pipes keeps a pipe some description names. -/
theorem dropKeeps (k : KernelData) {id : OpenFileId} {f : OpenFile} {p : PipeId}
    (found : k.openFiles.openFiles.get? id = some f) (target : f.target = .pipe p) :
    k.dropUnopenedPipes.pipe? p = k.pipe? p := by
  have existsEnd : k.openFiles.openFiles.toList.any
      (fun (_, opened) => match opened.target.testPipe with
        | .is id => id == p | .isNot | .unknown => false) = true :=
    List.any_eq_true.mpr ⟨(id, f), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found,
      by simp [target, OpenTarget.testPipe]⟩
  simp only [KernelData.pipe?, KernelData.dropUnopenedPipes, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_filter']
  cases k.pipes[p]? with
  | none => rfl
  | some q =>
    apply Option.filter_some_pos
    -- lean-x86: a pipe with an outside reader also stays.
    simp only [Bool.or_eq_true]
    exact .inr existsEnd

/-- What a close by the owner of table `owner` of its descriptor `n` keeps of kernel data `k`. -/
structure CloseKept (k r : KernelData) (owner : FileTableId) (n : Nat) : Prop where
  tasks : r.tasks = k.tasks
  processes : r.processes = k.processes
  spaces : r.spaces = k.spaces
  backing : r.backing = k.backing
  current : r.current = k.current
  fsContexts : r.fsContexts = k.fsContexts
  fileSystem : r.fileSystem = k.fileSystem
  hostFacts : r.hostFacts = k.hostFacts
  tables : ∀ id, owner ≠ id → r.fileTable? id = k.fileTable? id
  held : ∀ id, (k.modifyFileTable owner (·.erase n)).openFileHeld id = true →
    r.openFiles.openFiles.get? id = k.openFiles.openFiles.get? id
  pipes : ∀ id f p, (k.modifyFileTable owner (·.erase n)).openFileHeld id = true →
    k.openFiles.openFiles.get? id = some f → f.target = .pipe p → r.pipe? p = k.pipe? p

theorem CloseKept.refl (k : KernelData) (owner : FileTableId) (n : Nat) : CloseKept k k owner n :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩

/-- The kernel of an accepted close by the current task keeps its frame. -/
theorem closeOutcomeKept {k k' : KernelData} {args v} {owner : Task} (ready : KernelStop.ReleaseTables k)
    (cur : k.currentTask? = some owner) (how : VM.CloseOutcome k args v k') :
    CloseKept k k' owner.fileTable (args.arg1.setWidth 32).toNat := by
  cases how with
  | badf => exact .refl _ _ _
  | @closed task table entry htask htable hentry presentFile hgap =>
    cases Option.some.inj (htask.symm.trans cur)
    let closed := k.modifyFileTable owner.fileTable (·.erase (args.arg1.setWidth 32).toNat)
    have ready' : KernelStop.ReleaseTables closed := ready.frame rfl rfl rfl rfl
    obtain ⟨u,events,actual,_,kept,_,host,retain⟩ := KernelStop.release_open_frame ready' entry.openFileId
    -- lean-x86: the frame lemma reads the release with its outputs.
    obtain ⟨eqU,-⟩ := Prod.mk.inj (Except.ok.inj
      (actual.symm.trans (KernelData.releaseOpenFileCheckedE_of_ok (VM.quietClose_release hgap))))
    rw [← eqU]
    have shape : u = closed ∨ ∃ raw : KernelData, u = raw.dropUnopenedPipes ∧ raw.pipes = k.pipes ∧
        raw.fileTables = closed.fileTables ∧ raw.fsContexts = k.fsContexts := by
      rw [eqU]
      unfold VM.closeKernel
      dsimp only
      split
      · exact .inl rfl
      · obtain ⟨raw,eq,p,t,f⟩ := releasedShape ready'.noKvm entry.openFileId
        exact .inr ⟨raw,eq,p,t,f⟩
    have tabs : u.fileTables = closed.fileTables ∧ u.fsContexts = k.fsContexts := by
      rcases shape with same | ⟨raw,eq,_,t,f⟩
      · rw [same]; exact ⟨rfl,rfl⟩
      · rw [eq]; exact ⟨t,f⟩
    refine ⟨kept.tasks,kept.processes,kept.spaces,kept.backing,kept.current,tabs.2,kept.fileSystem,host,?_,
      fun id held => retain id held,?_⟩
    · intro id ne
      have tab : u.fileTable? id = closed.fileTable? id := by simp only [KernelData.fileTable?,tabs.1]
      exact tab.trans (TwoProcessFrame.erase_other_table _ _ _ _ ne)
    · intro id f p held found target
      rcases shape with same | ⟨raw,eq,pipes,_,_⟩
      · rw [same]; rfl
      · have now : raw.openFiles.openFiles.get? id = some f := by
          have kept := retain id held
          rw [eq] at kept
          exact kept.trans found
        rw [eq,dropKeeps raw now target]
        simp only [KernelData.pipe?,pipes]

/-- Slots 2, 5 and 7 of PID 1 name no socket. -/
theorem slotNotSocket {s : KernelState} {n : Nat} {f : OpenFile} («slots» : Pid1FdsSlots s)
    (mem : n ∈ [2,5,7]) (slot : descriptorFile? s pid1 n = some f) (sid : SocketId) :
    f.target ≠ .socket sid := by
  obtain ⟨_,_,two,_,_,five,_,seven,_⟩ := «slots»
  intro socket
  have opt {kind : OpenTarget → Prop} (o : Pid1OptionalDescriptor s n kind) : kind f.target := by
    rcases o with none_ | ⟨g,at_,k⟩
    · rw [slot] at none_; cases none_
    · cases Option.some.inj (slot.symm.trans at_); exact k
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · rcases opt two with file | ⟨p,pipe⟩
    · rw [socket] at file; cases file
    · rw [socket] at pipe; cases pipe
  · obtain ⟨p,pipe⟩ := opt five
    rw [socket] at pipe; cases pipe
  · obtain ⟨p,pipe⟩ := opt seven
    rw [socket] at pipe; cases pipe

/-- A descriptor of a task whose table is not `owner`'s names a description still held once
`owner`'s descriptor `n` is erased. -/
theorem otherHeldAfterClose {s : KernelState} {owner : FileTableId} {n : Nat} {tid : Tid} {t : Task}
    {fd : DescriptorNumber} {f : OpenFile}
    (found : s.external.task? tid = some t) (distinct : owner ≠ t.fileTable)
    (slot : descriptorFile? s tid fd = some f) :
    ∃ id, s.external.openFiles.openFiles.get? id = some f ∧
      (s.external.modifyFileTable owner (·.erase n)).openFileHeld id = true := by
  simp only [descriptorFile?,found,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at slot
  obtain ⟨tab,tabAt,e,eAt,fileAt⟩ := slot
  exact ⟨e.openFileId,fileAt,TwoProcessFrame.held_of_descriptor _
    ((TwoProcessFrame.erase_other_table _ _ _ _ distinct).trans tabAt) eAt⟩

/-- A descriptor `m` of PID 1 other than the erased `n` names a description still held. -/
theorem pid1HeldAfterClose {s : KernelState} {owner : Task} {n m : Nat} {f : OpenFile}
    (present : s.external.task? pid1 = some owner) (ne : n ≠ m)
    (slot : descriptorFile? s pid1 m = some f) :
    ∃ id, s.external.openFiles.openFiles.get? id = some f ∧
      (s.external.modifyFileTable owner.fileTable (·.erase n)).openFileHeld id = true := by
  simp only [descriptorFile?,present,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at slot
  obtain ⟨tab,tabAt,e,eAt,fileAt⟩ := slot
  have erased : (s.external.modifyFileTable owner.fileTable (·.erase n)).fileTable? owner.fileTable =
      some (tab.erase n) := by
    rw [fileTable?_modifyFileTable,tabAt]; simp
  have kept : (tab.erase n).descriptors.get? m = some e := by
    simp only [FileTable.erase,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase,
      Std.compare_eq_iff_eq,ne,ite_false]
    simpa only [Std.TreeMap.get?_eq_getElem?] using eAt
  exact ⟨e.openFileId,fileAt,TwoProcessFrame.held_of_descriptor _ erased kept⟩

/-- A readable description of a pipe makes it have a reader. -/
theorem hasReader {k : KernelData} {id : OpenFileId} {f : OpenFile} {p : PipeId}
    (row : k.openFiles.openFiles.get? id = some f) (target : f.target = .pipe p) (readable : f.Readable) :
    k.pipeHasReader p = true := by
  -- lean-x86: `pipeHasReader` also counts outside readers; a modeled one suffices.
  simp only [KernelData.pipeHasReader,Bool.or_eq_true]
  exact .inl (List.any_eq_true.mpr ⟨(id,f),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row,
    by simp [target,OpenTarget.testPipe,readable]⟩)

/-- While the current record's engine has a task, PID 1's slot 4 reads its sink. -/
theorem sinkReaderAt {h s w i q tid sink} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : (monAt installed h).active = some i) (record : (monAt installed h).attempts[i]? = some q)
    (outstanding : outstandingChild h = some tid) (alive : ∃ t, s.external.task? tid = some t)
    (pipe : q.pipes[1]? = some sink) :
    ∃ file, descriptorFile? s pid1 4 = some file ∧ file.target = .pipe sink ∧ file.status = 0 := by
  have inv' : Invariant installed (h ++ []) s w := by simpa only [List.append_nil] using inv
  obtain ⟨k,f,_,⟨p,birth,output⟩,first,_,_,_,_,_,_,window⟩ :=
    Sub.ChildAssembly.aliveWindowPrefixWithBirth (suffix := []) (by simp) src inv' active record outstanding alive
  simp only [List.append_nil] at birth first window
  have sources {n : Nat} {e : Edge} (at_ : h[n]? = some e) : SourceFacts (h.take n) e.before := by
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp at_
    have split := (List.take_append_drop n h).symm
    rw [List.drop_eq_getElem_cons lt,eq] at split
    exact Sub.Pid1FdSources.src_at src split
  obtain ⟨r,slot,kind,status⟩ := SinkCarry.readerAtEnd inv sources first birth
    (fun lo at_ => ⟨(window lo at_).1,(window lo at_).2.1⟩)
  obtain ⟨file,found,st,kept⟩ := (Sub.Pid1Table.ledgerAgrees_of_history inv src.prefixMachine).held 4 r slot
  cases Option.some.inj (pipe.symm.trans output)
  exact ⟨file,found,(kept.eq ⟨by rw [kind]; nofun,by rw [kind]; nofun,by rw [kind]; nofun⟩).trans kind,
    st.trans status⟩

/-- A parked engine's mode survives a kernel that keeps every row it reads: the other tasks, the
groups, the spaces and backing store, the open descriptions, its descriptor table, both pipes and
the host controls. -/
theorem parkedFrame {A B : KernelState} {run : ChildRun} {solo : KernelState}
    (tasks : ∀ tid, tid ≠ pid1 → B.external.task? tid = A.external.task? tid)
    (processes : B.external.processes = A.external.processes)
    (spaces : B.external.spaces = A.external.spaces)
    (backing : B.external.backing = A.external.backing)
    (fsContexts : B.external.fsContexts = A.external.fsContexts)
    (fileSystem : B.external.fileSystem = A.external.fileSystem)
    (files : B.external.openFiles = A.external.openFiles)
    (tables : ∀ t, A.external.task? run.tid = some t →
      B.external.fileTable? t.fileTable = A.external.fileTable? t.fileTable)
    (source : B.external.pipe? run.source = A.external.pipe? run.source)
    (sink : B.external.pipe? run.sink = A.external.pipe? run.sink)
    (controls : ∀ template, HostControls template B A)
    (hostFacts : B.external.hostFacts = A.external.hostFacts)
    (other : run.tid ≠ pid1) (off : A.external.current ≠ some run.tid)
    (old : runSem run (engineSocketView A) solo) : runSem run (engineSocketView B) solo := by
  cases old with
  | user entry _ => exact (off entry.ext.jointSelected).elim
  | syscall _ _ _ rel _ => exact (off rel.ext.jointSelected).elim
  | exited dying => exact .exited fun t row => dying t ((tasks _ other).symm.trans row)
  | @parked before parked gate c parent ctx template log f child different owned user away view kept frame'
      boot ring valid entry files' hostFacts' cursor' =>
    have task : A.external.task? run.tid =
        some {c.task with phase := .parked (Machine.ThreadContext.capture before)} := by
      have same : A.external.task? c.tid = parked.external.task? c.tid := congrArg (fun v => v.1.1) view
      rw [child] at same
      rw [same,away.parked]
    have now : parkedView (engineSocketView B) c run.source run.sink f =
        parkedView (engineSocketView A) c run.source run.sink f := by
      simp only [parkedView,parkedTables,Prod.mk.injEq]
      refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
      · exact child ▸ tasks _ other
      · simp only [EngineProjection.engineSocketView,EngineProjection.withoutNetworkObjects,KernelData.process?,
          processes]
      · simp only [EngineProjection.engineSocketView,EngineProjection.withoutNetworkObjects,KernelData.space?,
          spaces]
      · exact tables {c.task with phase := .parked (Machine.ThreadContext.capture before)} task
      · simp only [EngineProjection.engineSocketView,EngineProjection.withoutNetworkObjects,KernelData.fsContext?,
          fsContexts]
      · simp only [EngineProjection.engineSocketView,EngineProjection.withoutNetworkObjects,fileSystem]
      · simp only [EngineProjection.engineSocketView,files]
      · exact source
      · exact sink
      · simp only [EngineProjection.engineSocketView,KernelData.pipeHasWriter,files]
      · simp only [EngineProjection.engineSocketView,KernelData.pipeHasReader,files,sink]
      · simp only [EngineProjection.engineSocketView,EngineProjection.withoutNetworkObjects,backing]
      · simp only [EngineProjection.engineSocketView,EngineProjection.withoutNetworkObjects,backing]
    exact .parked child different owned user away (now.trans view) (Eq.trans (controls template) kept) frame'
      boot ring valid entry files' (hostFacts.trans hostFacts') (backing ▸ cursor')

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
