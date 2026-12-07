import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointWalkStep
import ProvableZdr.Llama2c.Musl.Stdio.SeekKernel

/-! # Kernel facts across a returning reply and across an offset update

* `replyState`: an accepted reply whose syscall returns, keeping the task table,
  leaves the syscall's result kernel with the caller back in user mode.
* `factsAfterReturn`: that final phase change keeps the reader's facts.
* `factsSetOffset`: moving the offset of a regular-file description keeps them.

These are the kernel steps of the reader's `lseek` replies (`fseek`, `ftell`),
and part of its regular-file `readv` replies.
-/

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointOffsetFacts

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img
open ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointWalkStep (Facts)

/-! ## 1. The returning reply -/

/-- The successor of an accepted, returning reply whose syscall keeps the
    current task and the task table. -/
theorem replyState {x z : State image} {tid : Tid} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs : Values Value Reg.count}
    {answers : List Syscalls.Answer} {task : Task} {e : SyscallEntry}
    {val : BitVec 64} {dest : KernelData}
    (pend : PendingCall x tid f site cont stack regs)
    (quiet : CurrentQuiet x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (found : x.machine.external.task? tid = some task) (phase : task.phase = .syscall e)
    (exec : Syscalls.execute x.machine.external (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns val, dest, []⟩)
    (hcur : dest.current = x.machine.external.current)
    (htasks : dest.tasks = x.machine.external.tasks) :
    z.machine.external = dest.setTask tid { task with phase := .user } ∧
      PhaseChanged dest z.machine.external tid ∧ dest.task? tid = some task := by
  have q := quiet.task pend.current found
  have rawFound : dest.task? tid = some task := by
    simpa only [KernelData.task?, htasks] using found
  have physical := (step_next go).1
  have noRestart := engine_reply_restart pend.current found phase q.filters exec rfl physical
  have actual := engine_reply_returns x.machine tid task task e e answers _ val
    pend.current found phase q.filters exec rfl noRestart (hcur.trans pend.current) rawFound phase
    q.signals q.notify (q.noRseq.of_tasks htasks).areasKept
  rw [physical] at actual
  have machine := (Step.Result.next.inj actual).1
  have ext : z.machine.external = dest.setTask tid { task with phase := .user } := by
    rw [machine]; rfl
  refine ⟨ext, ?_, rawFound⟩
  rw [ext]
  exact ⟨task, .user, rawFound, by simp [Task.heldWait, phase], rfl, rfl⟩

/-- The final phase change of a returning reply keeps the facts. -/
theorem factsAfterReturn {l : Launch} {s z : KernelState}
    (facts : Facts l s) (cur : s.external.current = some l.tid)
    (change : PhaseChanged s.external z.external l.tid)
    (user : ∃ task, z.external.task? l.tid = some task ∧ task.phase = .user) :
    Facts l z := by
  obtain ⟨safe, pipe, kf⟩ := facts
  have src := Calls.AllocatorReplies.PhysicalFacts.entry safe pipe kf.toKernelStore cur
  obtain ⟨task, found, ph⟩ := user
  have after_ := src.phase cur change ⟨task, found, .inl ph⟩
  exact ⟨after_.safe, after_.pipe, KernelFacts.phase kf cur change⟩

/-! ## 2. Moving the offset of a regular-file description -/

theorem get?_setOffset (k : KernelData) (id : OpenFileId) (f : OpenFile) (n : Nat) (q : OpenFileId) :
    (k.setOpenFileOffset id f n).openFiles.openFiles.get? q =
      if compare id q = .eq then some { f with offset := n } else k.openFiles.openFiles.get? q := by
  simp only [KernelData.setOpenFileOffset, OpenFileTable.insert, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_insert]

/-- Every description after the update has a description before it with the
    same target and status. -/
theorem setOffset_back {k : KernelData} {id : OpenFileId} {f : OpenFile} {n : Nat} {q : OpenFileId}
    {o : OpenFile} (found : k.openFiles.openFiles.get? id = some f)
    (h : (k.setOpenFileOffset id f n).openFiles.openFiles.get? q = some o) :
    ∃ o₀, k.openFiles.openFiles.get? q = some o₀ ∧ o.target = o₀.target ∧ o.status = o₀.status := by
  rw [get?_setOffset] at h
  split at h
  · rename_i eq
    cases h
    obtain rfl := Std.compare_eq_iff_eq.mp eq
    exact ⟨f, found, rfl, rfl⟩
  · exact ⟨o, h, rfl, rfl⟩

/-- A description before the update whose target differs from `f`'s is kept. -/
theorem setOffset_keep {k : KernelData} {id : OpenFileId} {f : OpenFile} {n : Nat} {q : OpenFileId}
    {o : OpenFile} (found : k.openFiles.openFiles.get? id = some f)
    (h : k.openFiles.openFiles.get? q = some o) (other : o.target ≠ f.target) :
    (k.setOpenFileOffset id f n).openFiles.openFiles.get? q = some o := by
  rw [get?_setOffset]
  split
  · rename_i eq
    obtain rfl := Std.compare_eq_iff_eq.mp eq
    rw [found] at h
    cases h
    exact (other rfl).elim
  · exact h

/-- Every description before the update has one after it with the same
    target and status. -/
theorem setOffset_fwd {k : KernelData} {id : OpenFileId} {f : OpenFile} {n : Nat} {q : OpenFileId}
    {o : OpenFile} (found : k.openFiles.openFiles.get? id = some f)
    (h : k.openFiles.openFiles.get? q = some o) :
    ∃ o', (k.setOpenFileOffset id f n).openFiles.openFiles.get? q = some o' ∧
      o'.target = o.target ∧ o'.status = o.status := by
  rw [get?_setOffset]
  split
  · rename_i eq
    obtain rfl := Std.compare_eq_iff_eq.mp eq
    rw [found] at h
    cases h
    exact ⟨_, rfl, rfl, rfl⟩
  · exact ⟨o, h, rfl, rfl⟩

private abbrev offsetState (s : KernelState) (id : OpenFileId) (f : OpenFile) (n : Nat) : KernelState :=
  { s with external := s.external.setOpenFileOffset id f n }

private theorem lookup (x : KernelState) (tid : Tid) (fd : DescriptorNumber) :
    descriptorFile? x tid fd = (descriptionId? x tid fd).bind x.external.openFiles.openFiles.get? := by
  cases task : x.external.task? tid with
  | none => simp [descriptorFile?, descriptionId?, task]
  | some t =>
    cases table : x.external.fileTable? t.fileTable with
    | none => simp [descriptorFile?, descriptionId?, task, table]
    | some tbl =>
      cases entry : tbl.descriptors[fd]? <;> simp [descriptorFile?, descriptionId?, task, table, entry]

theorem descriptorFile_back {s : KernelState} {id : OpenFileId} {f : OpenFile} {n : Nat}
    {tid : Tid} {fd : DescriptorNumber} {o : OpenFile}
    (found : s.external.openFiles.openFiles.get? id = some f)
    (h : descriptorFile? (offsetState s id f n) tid fd = some o) :
    ∃ o₀, descriptorFile? s tid fd = some o₀ ∧ o.target = o₀.target ∧ o.status = o₀.status := by
  rw [lookup] at h ⊢
  change (descriptionId? s tid fd).bind
    (s.external.setOpenFileOffset id f n).openFiles.openFiles.get? = some o at h
  cases hid : descriptionId? s tid fd with
  | none => rw [hid] at h; cases h
  | some q =>
    rw [hid] at h
    simp only [Option.bind_some] at h ⊢
    exact setOffset_back found h

theorem descriptorFile_keep {s : KernelState} {id : OpenFileId} {f : OpenFile} {n : Nat}
    {tid : Tid} {fd : DescriptorNumber} {o : OpenFile}
    (found : s.external.openFiles.openFiles.get? id = some f)
    (h : descriptorFile? s tid fd = some o) (other : o.target ≠ f.target) :
    descriptorFile? (offsetState s id f n) tid fd = some o := by
  rw [lookup] at h ⊢
  change (descriptionId? s tid fd).bind
    (s.external.setOpenFileOffset id f n).openFiles.openFiles.get? = some o
  cases hid : descriptionId? s tid fd with
  | none => rw [hid] at h; cases h
  | some q =>
    rw [hid] at h
    simp only [Option.bind_some] at h ⊢
    exact setOffset_keep found h other

/-- A predicate of a description's target and status holds of some entry
    after the update iff of some entry before it. -/
theorem any_setOffset {k : KernelData} {id : OpenFileId} {f : OpenFile} {n : Nat}
    (found : k.openFiles.openFiles.get? id = some f)
    (P : OpenFileId × OpenFile → Bool)
    (shape : ∀ q (o o' : OpenFile), o.target = o'.target → o.status = o'.status → P (q, o) = P (q, o')) :
    (k.setOpenFileOffset id f n).openFiles.openFiles.toList.any P =
      k.openFiles.openFiles.toList.any P := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨⟨q, o⟩, mem, hp⟩
    have got := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    rw [← Std.TreeMap.get?_eq_getElem?] at got
    obtain ⟨o₀, h0, ht, hs⟩ := setOffset_back found got
    refine ⟨⟨q, o₀⟩, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr ?_, ?_⟩
    · rw [← Std.TreeMap.get?_eq_getElem?]; exact h0
    · rw [← shape q o o₀ ht hs]; exact hp
  · rintro ⟨⟨q, o⟩, mem, hp⟩
    have got := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    rw [← Std.TreeMap.get?_eq_getElem?] at got
    obtain ⟨o', h', ht, hs⟩ := setOffset_fwd (n := n) found got
    refine ⟨⟨q, o'⟩, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr ?_, ?_⟩
    · rw [← Std.TreeMap.get?_eq_getElem?]; exact h'
    · rw [shape q o' o ht hs]; exact hp

private theorem sameShape {o o' : OpenFile} (ht : o.target = o'.target) (hs : o.status = o'.status)
    (P : OpenFile → Bool) (indep : ∀ t a b st, P ⟨t, a, st⟩ = P ⟨t, b, st⟩) : P o = P o' := by
  cases o; cases o'
  simp only at ht hs
  subst ht; subst hs
  exact indep _ _ _ _

/-- Moving the offset of a regular-file description keeps the facts. -/
theorem factsSetOffset {l : Launch} {s : KernelState} {id : OpenFileId} {f : OpenFile} {n : Nat}
    {file : FileId}
    (found : s.external.openFiles.openFiles.get? id = some f) (regular : f.target = .file file)
    (facts : Facts l s) :
    Facts l (offsetState s id f n) := by
  obtain ⟨safe, pipe, kf⟩ := facts
  have notPipe : ∀ p st, (ProvableZdr.Spec.Llama2c.pipeFile p st).target ≠ f.target := by
    intro p st h; rw [regular] at h; cases h
  have safe' : Spec.Llama2c.Safe l.initial (offsetState s id f n) l.tid l.ports := by
    refine ⟨safe.completions, safe.files, ?_, safe.mapped, safe.ttys, safe.bounded⟩
    intro fd o h
    obtain ⟨o₀, h0, ht, hs⟩ := descriptorFile_back found h
    rw [ht, hs]
    exact safe.opened fd o₀ h0
  have pipe' : PipeFrame l (offsetState s id f n) := by
    have writer := any_setOffset (n := n) found
      (fun (_, openFile) => match openFile.target.testPipe with
        | .is pipe => pipe == l.ports.source && decide openFile.Writable
        | .isNot | .unknown => false)
      (fun _ o o' ht hs => sameShape ht hs
        (fun openFile => match openFile.target.testPipe with
          | .is pipe => pipe == l.ports.source && decide openFile.Writable
          | .isNot | .unknown => false) (fun _ _ _ _ => rfl))
    have reader := any_setOffset (n := n) found
      (fun (_, openFile) => match openFile.target.testPipe with
        | .is pipe => pipe == l.ports.sink && decide openFile.Readable
        | .isNot | .unknown => false)
      (fun _ o o' ht hs => sameShape ht hs
        (fun openFile => match openFile.target.testPipe with
          | .is pipe => pipe == l.ports.sink && decide openFile.Readable
          | .isNot | .unknown => false) (fun _ _ _ _ => rfl))
    refine ⟨descriptorFile_keep found pipe.stdin (notPipe _ _),
      descriptorFile_keep found pipe.stdout (notPipe _ _),
      descriptorFile_keep found pipe.stderr (notPipe _ _),
      pipe.identities, pipe.source, ?_, pipe.sink, ?_⟩
    · have := pipe.closed
      unfold KernelData.pipeHasWriter at this ⊢
      exact writer.trans this
    · have := pipe.reader
      unfold KernelData.pipeHasReader at this ⊢
      exact (congrArg (· || _) reader).trans this
  have armed : armedCount (s.external.setOpenFileOffset id f n) = armedCount s.external :=
    armedCount_setOpenFileOffset s.external id f n found (by simp [isArmed, regular])
  have kf' : KernelFacts l (offsetState s id f n) := by
    obtain ⟨t, p, hs, hge, hsig⟩ := kf.staged
    refine ⟨⟨noKvm_setOpenFileOffset kf.noKvm id f n (by intro o h; rw [regular] at h; cases h),
        kf.noHandler, kf.space, kf.process, kf.allocatedFiles, kf.allocatedMappings, kf.filesApart⟩,
      ?_, ?_, kf.taskProcess, kf.dataLimit, kf.nofileLimit, kf.fsContext, kf.fileSystem,
      kf.idsMapped, kf.socketAbsent,
      ⟨t, p, ⟨hs.found, hs.group, hs.alone, hs.robust, hs.outsideInit, hs.children,
        hs.modeled, hs.external, hs.notifying, hs.zombies⟩, hge, hsig⟩, kf.low, kf.quiet⟩
    · change armedCount (s.external.setOpenFileOffset id f n) ≤ _
      rw [armed]; exact kf.armedBound
    · intro fd o st dl h ht
      obtain ⟨o₀, h0, hte, _⟩ := descriptorFile_back found h
      exact kf.timers fd o₀ st dl h0 (hte.symm.trans ht)
  exact ⟨safe', pipe', kf'⟩

/-- The result kernel of the reader's `lseek` (SEEK_CUR or SEEK_END on fd 3)
    keeps the facts. -/
theorem factsSeekResulting {l : Launch} {s : KernelState} (d : Musl.Stdio.Seek.Description s.external)
    (whence : BitVec 64) (facts : Facts l s) :
    Facts l { s with external := Musl.Stdio.Seek.resulting d whence } := by
  unfold Musl.Stdio.Seek.resulting
  split
  · exact facts
  · exact factsSetOffset d.file.openFilePresent d.file.targetIsFile facts

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointOffsetFacts
