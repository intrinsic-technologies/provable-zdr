import ProvableZdr.Gate.TraceProofs.ParentClose
import ProvableZdr.Gate.TraceProofs.CleanupReplay
import LinuxUserProofs.VM.ExitGroup
import ProvableZdr.Gate.LinuxLemmas.Close

/-! A separate open description and its sink pipe lookup during child descriptor release. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM

private def lookupSocket (table : OpenFileTable) (id : OpenFileId) : Option SocketId := do
  let f ← table.openFiles.get? id
  let .socket sid := f.target | none
  return sid

private theorem socket_map (table : OpenFileTable) (wake : Epoll.State → Epoll.State) (id : OpenFileId) :
    lookupSocket (table.mapEpolls wake) id = lookupSocket table id := by
  unfold lookupSocket
  simp only [OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
  cases table.openFiles[id]? with
  | none => rfl
  | some f => cases target : f.target <;> simp [target,OpenTarget.testEpoll]

/-- Releasing one description keeps every nonsocket lookup a nonsocket. -/
private theorem released_nonsocket {k : KernelData} (h : NoKvm k) (id closing : OpenFileId)
    (old : lookupSocket k.openFiles id = none) :
    lookupSocket (releasedFileResources k closing).openFiles id = none := by
  let erased := {k with openFiles := k.openFiles.erase closing}
  have kept : lookupSocket erased.openFiles id = none := by
    unfold erased OpenFileTable.erase
    rw [socket_map]
    by_cases same : closing = id
    · subst closing
      simp [lookupSocket]
    · simpa [lookupSocket,Std.TreeMap.getElem?_erase,same,Ne.symm same] using old
  have endState (state : KernelData) (clear : lookupSocket state.openFiles id = none) :
      lookupSocket state.dropUnopenedPipes.openFiles id = none := clear
  simp only [releasedFileResources, releaseDriver_noKvm h closing]
  apply endState
  repeat' split
  all_goals first | exact kept | exact (socket_map _ _ _).trans ((socket_map _ _ _).trans kept)

private theorem epoll_keeps (table : OpenFileTable) (wake : Epoll.State → Epoll.State)
    {id : OpenFileId} {f : OpenFile} (found : table.openFiles.get? id = some f)
    (ordinary : ∀ ep, f.target.testEpoll ≠ .is ep) :
    (table.mapEpolls wake).openFiles.get? id = some f := by
  simp only [OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
  change Option.map _ (table.openFiles.get? id) = _
  rw [found, Option.map_some]
  cases check : f.target.testEpoll with
  | is ep => exact False.elim (ordinary ep check)
  | isNot | unknown => rfl

private theorem pipe_retained (k : KernelData) {id : OpenFileId} {f : OpenFile} {pipe : PipeId}
    (found : k.openFiles.openFiles.get? id = some f) (target : f.target = .pipe pipe) :
    k.dropUnopenedPipes.pipe? pipe = k.pipe? pipe := by
  have used : k.openFiles.openFiles.toList.any (fun (_, file) => match file.target.testPipe with
      | .is p => p == pipe | .isNot | .unknown => false) = true :=
    List.any_eq_true.mpr ⟨(id, f), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, by simp [target, OpenTarget.testPipe]⟩
  simp only [KernelData.pipe?, KernelData.dropUnopenedPipes, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_filter']
  cases k.pipes[pipe]? with
  | none => rfl
  | some p => exact Option.filter_some_pos (Bool.or_eq_true_iff.mpr (.inr used))

/-- Releasing one description keeps another pipe description and its whole pipe. -/
private theorem released_keeps_open {k : KernelData} (noKvm : NoKvm k) {closing keep : OpenFileId}
    (different : closing ≠ keep) {file : OpenFile} (found : k.openFiles.openFiles.get? keep = some file)
    {pipe : PipeId} (target : file.target = .pipe pipe) :
    (releasedFileResources k closing).openFiles.openFiles.get? keep = some file ∧
      (releasedFileResources k closing).pipe? pipe = k.pipe? pipe := by
  have ordinary : ∀ ep, file.target.testEpoll ≠ .is ep := by simp [target, OpenTarget.testEpoll]
  let erased := {k with openFiles := k.openFiles.erase closing}
  have kept : erased.openFiles.openFiles.get? keep = some file := by
    unfold erased OpenFileTable.erase
    apply epoll_keeps _ _ _ ordinary
    simpa [Std.TreeMap.getElem?_erase, different, Ne.symm different] using found
  have raw : ∀ (state : KernelData), state.openFiles.openFiles.get? keep = some file → state.pipes = k.pipes →
      state.dropUnopenedPipes.openFiles.openFiles.get? keep = some file ∧
        state.dropUnopenedPipes.pipe? pipe = k.pipe? pipe := by
    intro state kept pipes
    exact ⟨kept, (pipe_retained state kept target).trans (congrArg (·.get? pipe) pipes)⟩
  simp only [releasedFileResources, releaseDriver_noKvm noKvm closing]
  apply raw
  · repeat' split
    all_goals first | exact kept | exact epoll_keeps _ _ (epoll_keeps _ _ kept ordinary) ordinary
  · repeat' split
    all_goals rfl

/-- On a nonsocket description the new pin's release is the ordinary resource release. -/
private theorem release_nonsocket_eq {k : KernelData} {closing : OpenFileId}
    (plain : lookupSocket k.openFiles closing = none) :
    k.releaseOpenFile closing = if k.openFileHeld closing then k else releasedFileResources k closing := by
  rw [KernelData.releaseOpenFile_eq]
  congr 1
  unfold lookupSocket at plain
  cases found : k.openFiles.openFiles.get? closing with
  | none => rfl
  | some opened =>
    rw [found] at plain
    cases target : opened.target <;> simp [target] at plain <;> simp [target, OpenTarget.testSocket]

/-- One release of a separate nonsocket description keeps the sink, its reader and every other
nonsocket lookup. -/
private theorem release_step {k : KernelData} (noKvm : NoKvm k) {closing reader : OpenFileId}
    {f : OpenFile} {sink : PipeId} (plain : lookupSocket k.openFiles closing = none)
    (different : closing ≠ reader) (found : k.openFiles.openFiles.get? reader = some f)
    (endPoint : f.target = .pipe sink) :
    ReleaseKept k (k.releaseOpenFile closing) ∧
      (k.releaseOpenFile closing).openFiles.openFiles.get? reader = some f ∧
      (k.releaseOpenFile closing).pipe? sink = k.pipe? sink ∧
      ∀ id, lookupSocket k.openFiles id = none → lookupSocket (k.releaseOpenFile closing).openFiles id = none := by
  rw [release_nonsocket_eq plain]
  split
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, noKvm, rfl⟩, found, rfl, fun _ h => h⟩
  · have opened := released_keeps_open noKvm different found endPoint
    exact ⟨releasedFileResources_kept noKvm closing, opened.1, opened.2,
      fun id h => released_nonsocket noKvm id closing h⟩

private theorem mem_table_files {table : FileTable} {x : OpenFileId}
    (mem : x ∈ table.descriptors.foldl (fun refs _ fd => fd.openFileId :: refs) []) :
    ∃ p ∈ table.descriptors.toList, p.2.openFileId = x := by
  rw [Std.TreeMap.foldl_eq_foldl_toList] at mem
  have general : ∀ (l : List (DescriptorNumber × DescriptorEntry)) (acc : List OpenFileId),
      x ∈ l.foldl (fun refs p => p.2.openFileId :: refs) acc → x ∈ acc ∨ ∃ p ∈ l, p.2.openFileId = x := by
    intro l
    induction l with
    | nil => intro acc h; exact .inl h
    | cons q l ih =>
      intro acc h
      rcases ih _ h with h | ⟨p, m, e⟩
      · rcases List.mem_cons.mp h with e | h
        · exact .inr ⟨q, List.mem_cons_self, e.symm⟩
        · exact .inl h
      · exact .inr ⟨p, List.mem_cons_of_mem _ m, e⟩
  rcases general _ [] mem with h | h
  · cases h
  · exact h

private theorem except_bind_ok {α β ε : Type} {a : Except ε α} {f : α → Except ε β} {u : β}
    (ran : a >>= f = .ok u) : ∃ m, a = .ok m ∧ f m = .ok u := by
  cases a with
  | error e => cases ran
  | ok m => exact ⟨m, rfl, ran⟩

private theorem forIn_keeps {α β ε : Type} (xs : List α) (P : β → Prop)
    (f : α → β → Except ε (ForInStep β))
    (step : ∀ x ∈ xs, ∀ st, P st → ∀ out, f x st = .ok out →
      P (match out with | .yield u | .done u => u))
    {initial final : β} (initially : P initial) (ran : forIn xs initial f = .ok final) :
    P final := by
  induction xs generalizing initial with
  | nil =>
    cases ran
    exact initially
  | cons x xs ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨out, ran, rest⟩ := except_bind_ok ran
    have kept := step x List.mem_cons_self initial initially out ran
    cases out with
    | done u =>
      cases rest
      exact kept
    | yield u =>
      exact ih (fun x mem => step x (List.mem_cons_of_mem _ mem)) kept rest

/-- What a child's release keeps of the kernel it starts from: the selection, the tasks, the
sockets, the absence of KVM objects, the sink's reader and pipe, and the nonsocket table entries. -/
private structure SinkKept (k g : KernelData) (table : FileTable) (reader : OpenFileId) (f : OpenFile)
    (sink : PipeId) : Prop where
  current : g.current = k.current
  tasks : g.tasks = k.tasks
  sockets : g.sockets = k.sockets
  noKvm : NoKvm g
  reader : g.openFiles.openFiles.get? reader = some f
  pipe : g.pipe? sink = k.pipe? sink
  plain : ∀ p ∈ table.descriptors.toList, lookupSocket g.openFiles p.2.openFileId = none

private theorem SinkKept.transfer {k g g' : KernelData} {table reader f sink}
    (h : SinkKept k g table reader f sink) (current : g'.current = g.current) (tasks : g'.tasks = g.tasks)
    (sockets : g'.sockets = g.sockets) (openFiles : g'.openFiles = g.openFiles)
    (pipes : g'.pipes = g.pipes) (drivers : g'.drivers = g.drivers) :
    SinkKept k g' table reader f sink where
  current := current.trans h.current
  tasks := tasks.trans h.tasks
  sockets := sockets.trans h.sockets
  noKvm := ⟨fun id file found o => h.noKvm.files id file (by rw [← openFiles]; exact found) o,
    by rw [drivers]; exact h.noKvm.vms⟩
  reader := by rw [openFiles]; exact h.reader
  pipe := by
    have same : g'.pipe? sink = g.pipe? sink := by unfold KernelData.pipe?; rw [pipes]
    rw [same]; exact h.pipe
  plain := by rw [openFiles]; exact h.plain

/-- Inputs to releasing a private child table. A separately numbered open
description names the sink. The gate may own sockets and the child may own
duplicate descriptors. Evaluate `peer` after marking the child for retirement. -/
structure ChildReleaseFiles (k : KernelData) (task : Task) (table : FileTable)
    (reader : OpenFileId) (f : OpenFile) (sink : PipeId) : Prop where
  noKvm : NoKvm k
  found : k.openFiles.openFiles.get? reader = some f
  endPoint : f.target = .pipe sink
  peer : (k.tasks.toList.filter (·.2.holdsResources)).isEmpty = false
  privateTable : (k.tasks.toList.filter (·.2.holdsResources)).any (fun p => p.2.fileTable == task.fileTable) = false
  wait : task.heldWait = none
  tableFound : k.fileTable? task.fileTable = some table
  separate : ∀ p ∈ table.descriptors.toList, p.2.openFileId ≠ reader
  plain : ∀ p ∈ table.descriptors.toList, ∀ opened, k.openFiles.openFiles.get? p.2.openFileId = some opened →
    ∀ sid, opened.target ≠ .socket sid

set_option maxHeartbeats 1600000 in
/-- The new pin's release of an ordinary child while another task holds resources keeps the
sockets, the sink lookup and its description, the selection and the tasks. -/
private theorem child_release_kernel {k next : KernelData} {task table reader f sink}
    (files : ChildReleaseFiles k task table reader f sink)
    (released : k.releaseDeparted [task] = .ok next) :
    next.sockets = k.sockets ∧ next.pipe? sink = k.pipe? sink ∧
      next.openFiles.openFiles.get? reader = some f ∧ next.current = k.current ∧ next.tasks = k.tasks := by
  obtain ⟨noKvm,found,endPoint,peer,_,wait,tableFound,separate,plain⟩ := files
  have nonsocket (p) (mem : p ∈ table.descriptors.toList) : lookupSocket k.openFiles p.2.openFileId = none := by
    unfold lookupSocket
    cases h : k.openFiles.openFiles.get? p.2.openFileId with
    | none => rfl
    | some opened =>
      change (match opened.target with | .socket sid => some sid | _ => none) = none
      cases target : opened.target <;> try rfl
      exact False.elim (plain p mem opened h _ target)
  have mapping (id : OpenFileId) : k.openFileHeldByDriverMapping id = false := by
    unfold KernelData.openFileHeldByDriverMapping KernelData.openFileHeldByVcpuMapping
    cases opened : k.openFiles.openFiles.get? id with
    | none => rfl
    | some file =>
      simp only [Option.any_some]
      cases t : file.target <;> try rfl
      rename_i d
      cases d <;> try rfl
      rename_i object
      exact False.elim (noKvm.files _ _ opened object t)
  have start : SinkKept k k table reader f sink := ⟨rfl, rfl, rfl, noKvm, found, rfl, nonsocket⟩
  have releaseKeep (g : KernelData) (x : OpenFileId)
      (mem : ∃ p ∈ table.descriptors.toList, p.2.openFileId = x)
      (h : SinkKept k g table reader f sink) : SinkKept k (g.releaseOpenFile x) table reader f sink := by
    obtain ⟨p, inTable, rfl⟩ := mem
    obtain ⟨kept, opened, pipe, others⟩ :=
      release_step h.noKvm (h.plain p inTable) (separate p inTable) h.reader endPoint
    exact ⟨kept.current.trans h.current, kept.tasks.trans h.tasks, kept.sockets.trans h.sockets,
      kept.noKvm, opened, pipe.trans h.pipe, fun q m => others _ (h.plain q m)⟩
  have preserve {files : List OpenFileId} {st : KernelData} {out : ForInStep KernelData}
      (ran : (do
        let next ← forIn files st (fun file state => do
          let after ← state.releaseOpenFileChecked file
          pure (.yield after))
        pure (ForInStep.yield next)) = .ok out)
      (mem : ∀ x ∈ files, ∃ p ∈ table.descriptors.toList, p.2.openFileId = x)
      (keepInitial : SinkKept k st table reader f sink) :
      SinkKept k (match (generalizing := false) out with | .yield u | .done u => u) table reader f sink := by
    let body (file : OpenFileId) (state : KernelData) : Except String (ForInStep KernelData) := do
      let after ← state.releaseOpenFileChecked file
      pure (.yield after)
    obtain ⟨final, walkedFiles, done⟩ :=
      except_bind_ok (a := forIn files st body)
        (f := fun u : KernelData => (pure (ForInStep.yield u) : Except String (ForInStep KernelData))) ran
    cases done
    apply forIn_keeps files (fun g => SinkKept k g table reader f sink) body _ keepInitial walkedFiles
    intro file fileMem before oldKeep result step
    obtain ⟨after, release, done⟩ :=
      except_bind_ok (a := before.releaseOpenFileChecked file)
        (f := fun u : KernelData => (pure (ForInStep.yield u) : Except String (ForInStep KernelData))) step
    cases done
    obtain ⟨-, rfl⟩ := KernelData.releaseOpenFileChecked_ok release
    exact releaseKeep before file (mem file fileMem) oldKeep
  let liveTasks := k.tasks.toList.filter (·.2.holdsResources)
  unfold KernelData.releaseDeparted at released
  change (if liveTasks.isEmpty then _ else _) = _ at released
  split at released
  · rename_i empty
    cases empty.symm.trans peer
  dsimp only at released
  obtain ⟨m, walked, finished⟩ := except_bind_ok released
  rw [List.forIn_cons] at walked
  obtain ⟨out, body, rest⟩ := except_bind_ok walked
  have atWalk : SinkKept k (match (generalizing := false) out with | .yield u | .done u => u) table reader f sink := by
    simp only [tableFound, wait, List.append_nil] at body
    repeat' first
      | exact preserve body (fun _ mem => mem_table_files mem) (start.transfer rfl rfl rfl rfl rfl rfl)
      | exact preserve body (fun _ mem => nomatch mem) (start.transfer rfl rfl rfl rfl rfl rfl)
      | split at body
  have atM : SinkKept k m table reader f sink := by
    cases out with
    | done u => cases rest; exact atWalk
    | yield u =>
      simp only [List.forIn_nil] at rest
      cases rest
      exact atWalk
  have finish (g : KernelData) (h : SinkKept k g table reader f sink) :
      g.sockets = k.sockets ∧ g.pipe? sink = k.pipe? sink ∧
        g.openFiles.openFiles.get? reader = some f ∧ g.current = k.current ∧ g.tasks = k.tasks :=
    ⟨h.sockets, h.pipe, h.reader, h.current, h.tasks⟩
  by_cases spaces : (m.spaces.size != k.spaces.size) = true
  · simp only [spaces, ite_true] at finished
    obtain ⟨final, scanned, done⟩ := except_bind_ok finished
    have atFinal : SinkKept k final table reader f sink := by
      apply forIn_keeps k.openFiles.openFiles.toList (fun g => SinkKept k g table reader f sink) _ _ atM scanned
      intro ⟨file, _⟩ _ before oldKeep out step
      simp only [mapping, Bool.false_eq_true, ↓reduceIte] at step
      cases step
      exact oldKeep
    split at done <;> try contradiction
    cases done
    exact finish _ (atFinal.transfer rfl rfl rfl rfl rfl rfl)
  · by_cases unspecified : k.driverLeavesUnspecified (.exit m) = true
    · simp only [spaces, unspecified, ite_true] at finished
      change Except.error _ = .ok next at finished
      contradiction
    · simp [spaces, unspecified] at finished
      cases finished
      exact finish _ (atM.transfer rfl rfl rfl rfl rfl rfl)

/-- While another task holds resources, an ordinary child's release either stops
at a model gap or completes silently, preserving the sink lookup and its description.
Address-space collection and the final backing filter preserve both observations.
The release is the old shape `releaseDepartedE` (`LinuxLemmas.Close`): its events are the outputs
`setReleased` emits, none here since no socket goes. -/
theorem child_release_sink {k task table reader f sink}
    (files : ChildReleaseFiles k task table reader f sink) :
    match k.releaseDepartedE [task] with
    | .error stop => ∃ why, stop = .gap why
    | .ok (next,log) => log = [] ∧ next.pipe? sink = k.pipe? sink ∧ next.openFiles.openFiles.get? reader = some f ∧
        next.current = k.current ∧ next.tasks = k.tasks := by
  cases released : k.releaseDeparted [task] with
  | error reason =>
    have failed : k.releaseDepartedE [task] = .error (.gap reason) := by
      unfold KernelData.releaseDepartedE; rw [released]
    rw [failed]
    exact ⟨reason, rfl⟩
  | ok next =>
    rw [KernelData.releaseDepartedE_of_ok released]
    obtain ⟨sockets, pipe, opened, current, tasks⟩ := child_release_kernel files released
    exact ⟨KernelData.releaseOutputs_of_sockets sockets, pipe, opened, current, tasks⟩

/-- Invert the actual child release decision, including all answer packets, stack
growth handling and the rseq transition guard. The next child stage is notification. -/
theorem release_reply_frame {p : Machine.Platform} {j u : KernelState} {tid : Tid} {t w}
    {table reader f sink answers log}
    (current : j.external.current = some tid) (found : j.external.task? tid = some t) (phase : t.phase = .exiting w)
    (stage : w.stage = .release)
    (files : ChildReleaseFiles (finishExitStage j.external tid w .notify) t table reader f sink)
    (actual : Engine.step p j (.reply answers) = .next u log) :
    answers = [] ∧ log = [] ∧ u.external.pipe? sink = j.external.pipe? sink ∧
      u.external.openFiles.openFiles.get? reader = some f ∧ u.external.current = none ∧
      (u.external.task? tid).bind Task.exitWork = some {w with stage := .notify} := by
  let marked := finishExitStage j.external tid w .notify
  obtain ⟨ref, atTask, same⟩ := taskAt?_of_task? found
  have noPending : j.external.pendingSyscall? tid = none := by
    simp [KernelData.pendingSyscall?,atTask,same,phase,Task.Phase.syscallEntry?]
  have raw := exit_release_run j.external tid t w none answers [] (some []) (Engine.cpuInfo p) current found stage
  have frame := child_release_sink files
  cases released : marked.releaseDeparted [t] with
  | error why =>
    change (finishExitStage j.external tid w .notify).releaseDeparted [t] = _ at released
    rw [released] at raw
    have wrapped := growingStacks_run_error _ ⟨j.external,answers,[],none,Engine.cpuInfo p⟩ _ raw
      (fun _ _ _ _ => nofun)
    have stopped : runOutcome j.external answers (advanceExit w) (Engine.cpuInfo p) = .error (.gap why) := by
      simp only [runOutcome,advanceExit,wrapped,bind,Except.bind]
    simp [Engine.step,current,noPending,found,phase,stopped,Step.Result.ofStop] at actual
  | ok next =>
    change (finishExitStage j.external tid w .notify).releaseDeparted [t] = _ at released
    rw [KernelData.releaseDepartedE_of_ok released] at frame
    obtain ⟨quiet,pipeEq,openEq,idle,tasks⟩ := frame
    have silent : KernelData.releaseOutputs j.external next = [] :=
      (KernelData.releaseOutputs_congr (after := next)
        (show j.external.sockets = (finishExitStage j.external tid w .notify).sockets from rfl)).trans quiet
    simp only [released, setReleased_run, silent, List.append_nil, Except.map] at raw
    have outputs : (setReleased next).run ⟨j.external, [], [], some [], Engine.cpuInfo p⟩ =
        .ok ((), ⟨next, [], [], some [], Engine.cpuInfo p⟩) := by
      first
        | (simp only [setReleased_run, silent, List.append_nil]; done)
        | (rw [setReleased_run, silent]; rfl)
    have wrapped := growingStacks_run_ok _ ⟨j.external,answers,[],none,Engine.cpuInfo p⟩ _ _ raw
    have nextTask : next.task? tid = some {t with phase := .exiting {w with stage := .notify}} := by
      change next.tasks.get? tid = _
      rw [tasks]
      change (finishExitStage j.external tid w .notify).task? tid = _
      simp [finishExitStage_task,found]
    change next.current = none at idle
    cases answers with
    | cons a rest =>
      have stopped : runOutcome j.external (a :: rest) (advanceExit w) (Engine.cpuInfo p) = .error (.input .extra) := by
        simp only [runOutcome,advanceExit,wrapped,bind,Except.bind]
        rfl
      simp [Engine.step,current,noPending,found,phase,stopped,Step.Result.ofStop] at actual
    | nil =>
      have result := exit_release_result j.external tid t w (Engine.cpuInfo p) current found phase stage released outputs
      cases guard : Rseq.areasKept j.external next <;>
        simp [Engine.step,current,noPending,found,phase,result,Engine.completeSyscall,
          Rseq.guardTransition,guard,idle,nextTask,Task.exitWork] at actual
      obtain ⟨rfl,rfl⟩ := actual
      exact ⟨rfl,rfl,pipeEq,openEq,idle,by simp [nextTask,Task.exitWork]⟩

/-- After an inline solo exit, an admitted joint resource release stutters while
the child's own committed status and the last observed sink are carried forward. -/
theorem align_resource_release {j u : KernelState} {tid : Tid} {t w left right}
    {table reader f answers log prior soloEvents jointTail soloTail}
    (current : j.external.current = some tid) (found : j.external.task? tid = some t) (phase : t.phase = .exiting w)
    (stage : w.stage = .release) (files : ChildReleaseFiles (finishExitStage j.external tid w .notify) t table reader f left)
    (actual : Engine.step P j (.reply answers) = .next u log)
    (already : Event.exit tid.toProcessId w.status ∈ soloEvents)
    (rest : ReplayAlignment tid left right prior soloEvents jointTail soloTail) :
    ReplayAlignment tid left right prior soloEvents (⟨j,.reply answers,u,log⟩ :: jointTail) soloTail := by
  obtain ⟨rfl,rfl,kept,_,_,_⟩ := release_reply_frame current found phase stage files actual
  apply ReplayAlignment.jointExit _ (by simpa using rest)
  refine ⟨w.status,?_,already,by simp,by simp [Llama2c.pipeBytes,kept]⟩
  change (do
    if j.external.current == some tid then return (← (← j.external.task? tid).exitWork).status
    guard (j.external.current.isNone && j.external.notifyingChild == some tid.toProcessId)
    let p ← j.external.process? tid.toProcessId
    p.exitStatus <|> p.groupExit <|> p.leaderExitStatus) = some w.status
  simp [current, found, Task.exitWork, phase]

end ProvableZdr.Gate.FrameProofs
