import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloFrames
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloGroupIO
import ProvableZdr.Gate.Proof.Machine.ProcessRegularRead
import ProvableZdr.Gate.Proof.Machine.Quiet.ExitEffects
import ProvableZdr.Gate.Proof.Machine.Quiet.ExitNotifyFrame
import ProvableZdr.Gate.LinuxLemmas.Close

/-! The descriptor half of `SoloSite` (`SoloSiteFiles`) through the engine's transfers: read (0),
write (1), readv (19) and writev (20). A transfer moves offsets, pipe buffers and memory, and
edits the caller's row (it may park on a pipe, or a write to a reader-less pipe sends
`SIGPIPE`). The open descriptions keep their targets and status, so descriptors 0 to 2 stay
pipes. The walk follows `SoloGroupIO`. `SoloSiteFiles` is not closed under `Quiet` (which lets
descriptions go), so each kernel edit is met by its own frame: memory, an offset, a pipe buffer,
a wake-up (no epoll description, so the tables stay), a parked or signalled caller row. The
synchronous `SIGPIPE` group exit commits the group, which leaves the caller exiting, and runs the
inline stages: cleanup and release keep the descriptions, and notification retires the last
task. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SoloFilesIO
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files Walk

variable {tid : Tid} {source : PipeId}

/-! ## Frames of `SoloSiteFiles` -/

theorem lookups {k u : KernelData} (old : SoloSiteFiles tid source k)
    (tasks : u.tasks = k.tasks) (tables : u.fileTables = k.fileTables) (kvm : u.drivers.kvm = k.drivers.kvm)
    (lookup : ∀ id, u.openFiles.openFiles.get? id = k.openFiles.openFiles.get? id)
    (host : u.hostFacts = k.hostFacts := by rfl) :
    SoloSiteFiles tid source u := by
  refine ⟨fun id f hit => old.files id f (by rw [← lookup]; exact hit),by rw [kvm]; exact old.vms,?_,
    fun t row live => by rw [host]; exact old.host t (by simpa only [KernelData.task?,tasks] using row) live⟩
  intro t row live fd small
  obtain ⟨tab,e,f,p,table,slot,got,target⟩ :=
    old.stdio t (by simpa only [KernelData.task?,tasks] using row) live fd small
  exact ⟨tab,e,f,p,by simpa only [KernelData.fileTable?,tables] using table,slot,by rw [lookup]; exact got,target⟩

/-- No description is an epoll instance, so a wake-up keeps the table. -/
theorem epollsFixed {k : KernelData} (old : SoloSiteFiles tid source k) (g : Epoll.State → Epoll.State)
    (id : OpenFileId) : (k.openFiles.mapEpolls g).openFiles.get? id = k.openFiles.openFiles.get? id := by
  simp only [OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
  cases hf : k.openFiles.openFiles[id]? with
  | none => rfl
  | some f =>
    have row := old.files id f (by rw [Std.TreeMap.get?_eq_getElem?]; exact hf)
    rcases row with ⟨p,target,_⟩ | ⟨⟨i,target⟩,_⟩ <;> simp [target,OpenTarget.testEpoll]

theorem readers {k : KernelData} (old : SoloSiteFiles tid source k) (id : PipeId) (ev : BitVec 32) :
    SoloSiteFiles tid source (k.notifyPipeReaders id ev) :=
  lookups old rfl rfl rfl (fun j => by unfold KernelData.notifyPipeReaders; exact epollsFixed old _ j)

theorem writers {k : KernelData} (old : SoloSiteFiles tid source k) (id : PipeId) (ev : BitVec 32) :
    SoloSiteFiles tid source (k.notifyPipeWriters id ev) :=
  lookups old rfl rfl rfl (fun j => by unfold KernelData.notifyPipeWriters; exact epollsFixed old _ j)

/-- A row edit that keeps the descriptor table and does not revive an exiting task. -/
theorem modifyTask {k : KernelData} (old : SoloSiteFiles tid source k) (i : Tid) (f : Task → Task)
    (table : ∀ t, (f t).fileTable = t.fileTable) (live : ∀ t, (f t).exitWork = none → t.exitWork = none) :
    SoloSiteFiles tid source (k.modifyTask i f) := by
  refine ⟨old.files,old.vms,?_,?_⟩
  · intro b hit alive fd small
    rw [task?_modifyTask] at hit
    split at hit
    · rename_i same
      subst same
      obtain ⟨t,found,rfl⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨tb,e,g,p,at_,slot,got,tg⟩ := old.stdio t found (live t alive) fd small
      exact ⟨tb,e,g,p,by rw [table]; exact at_,slot,got,tg⟩
    · exact old.stdio b hit alive fd small
  · intro b hit alive
    rw [task?_modifyTask] at hit
    split at hit
    · rename_i same
      subst same
      obtain ⟨t,found,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact old.host t found (live t alive)
    · exact old.host b hit alive

/-- The task becomes exiting and the descriptions and VMs stay. -/
theorem exiting {k v : KernelData} (old : SoloSiteFiles tid source k) (w : Task.ExitWork)
    (files : v.openFiles = k.openFiles) (kvm : v.drivers.kvm = k.drivers.kvm) :
    SoloSiteFiles tid source {v.modifyTask tid (fun t => {t with phase := .exiting w}) with current := none} := by
  refine ⟨fun id f got => old.files id f (by rw [← files]; exact got),
    by change v.drivers.kvm.vms.toList = []; rw [kvm]; exact old.vms,?_,?_⟩
  all_goals
    intro t row live
    change (v.modifyTask tid _).task? tid = some t at row
    rw [task?_modifyTask] at row
    simp only [ite_true,Option.map_eq_some_iff] at row
    obtain ⟨_,_,rfl⟩ := row
    simp [Task.exitWork] at live

/-- No task is left, and the descriptions and VMs stay. -/
theorem vacant {k u : KernelData} (old : SoloSiteFiles tid source k) (gone : u.tasks.isEmpty = true)
    (files : u.openFiles = k.openFiles) (kvm : u.drivers.kvm = k.drivers.kvm) : SoloSiteFiles tid source u := by
  refine ⟨fun id f got => old.files id f (by rw [← files]; exact got),by rw [kvm]; exact old.vms,?_,?_⟩
  all_goals
    intro t row
    have absent : u.task? tid = none := Std.TreeMap.getElem?_of_isEmpty gone
    simp [absent] at row

/-- The exit code's resources (descriptions and VMs among them) stay, and the caller has no live
row. -/
theorem ofResources {k u : KernelData} (old : SoloSiteFiles tid source k)
    (res : Quiet.ExitNotify.resources u = Quiet.ExitNotify.resources k)
    (gone : ∀ t, u.task? tid = some t → t.exitWork = none → False) :
    SoloSiteFiles tid source u := by
  simp only [Quiet.ExitNotify.resources, Prod.mk.injEq] at res
  obtain ⟨_,_,_,_,_,opened,kvm⟩ := res
  exact old.dead opened kvm gone

theorem growsF {k u : KernelData} (old : SoloSiteFiles tid source k) (g : KernelFrame.Grows k u) :
    SoloSiteFiles tid source u := by
  induction g with
  | refl => exact old
  | grow _ _ _ _ _ _ ih =>
    unfold StackGrowth.grow
    split <;> exact ih.same

theorem offsetAfter {k u : KernelData} {id file} (h : SoloSiteFiles tid source k)
    (lookup : k.openFiles.openFiles.get? id = some file) (frame : Procs.MemoryFrame k u) (n : Nat) :
    SoloSiteFiles tid source (u.setOpenFileOffset id file n) := by
  apply (h.memory frame).offset _ n
  cases frame; exact lookup

/-! ## The read walk -/

abbrev Keeps (tid : Tid) (source : PipeId) {α : Type} (op : SysM α) :=
  Files.WriteActions.KernelKeeps (SoloSiteFiles tid source) op

theorem block (w : Wait) : Keeps tid source (Syscalls.block w) := by
  intro c last out held ran
  obtain ⟨_,id,t,e,_,row,phase,eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  exact held.set row _ rfl (fun _ => by simp [Task.exitWork,phase])

theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, Keeps tid source (f x a)) : Keeps tid source (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _

theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, Keeps tid source (f i a)) : Keeps tid source (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop _ z f each

macro "files_io_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Procs.action_read Walk.Reads.getState
  | with_reducible exact Procs.action_read Walk.Reads.task
  | with_reducible exact Procs.action_read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine range _ _ _ (fun _ _ => ?_)
  | split)

theorem map {α β} (f : α → β) {a : SysM α} (kept : Keeps tid source a) :
    Keeps tid source (f <$> a) := by
  intro ctx last out h ran
  rw [StateT.run_map] at ran
  cases one : a.run ctx with
  | error => rw [one] at ran; cases ran
  | ok pair =>
    obtain ⟨v, mid⟩ := pair
    rw [one] at ran
    cases ran
    exact kept h one

private theorem deviceGap (call : String) (metadata : FileMetadata) :
    Keeps tid source (gapOnDeviceNodeOrDevtmpfsFile call metadata) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
  repeat' files_io_step

/-- The `O_DIRECT` gap check (lean-x86) only reads the description. -/
private theorem directGap {kernel : KernelData} {table : FileTable} (call : String)
    (file : FileContext kernel table) : Keeps tid source (gapOnDirectTransfer call file) := by
  unfold gapOnDirectTransfer
  repeat' files_io_step

private theorem readChoice (call : String) (position : TransferPosition) (k : KernelData)
    (context : ReadTransferContext) (regular : Option (ReadRegularContext k context)) :
    Keeps tid source (readTransferChoice call position k context regular) := by
  unfold readTransferChoice
  repeat' files_io_step

private theorem readEffect {k : KernelData} {table : FileTable} (s : SoloSiteFiles tid source k)
    (context : Read.FileTarget.Context k table) (choice : Read.FileTarget.Choice k context) :
    Keeps tid source (Read.effect k (.file context) choice) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact offsetAfter s context.openFilePresent (Procs.MemoryFrame.copy (by assumption)) _)
    | (apply Files.WriteActions.KernelKeeps.effect; exact s.memory (Procs.MemoryFrame.copy (by assumption)))
    | files_io_step

theorem readFile {k : KernelData} {table : FileTable} (s : SoloSiteFiles tid source k)
    (d : DescriptorContext k table) (space : AddressSpace) (buffer count : BitVec 64) :
    Keeps tid source (Read.executeFile d space buffer count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible apply map
    | with_reducible apply readEffect s
    | with_reducible apply deviceGap
    | with_reducible apply directGap
    | with_reducible apply readChoice
    | with_reducible apply Procs.action_read (Reads.access ..)
    | files_io_step

theorem iovecsAccess (a : AddressSpace.Access) (buffers : List Iovec) (count : Nat) :
    Keeps tid source (checkIovecsAccess a buffers count) := by
  induction buffers generalizing count with
  | nil => exact Files.WriteActions.KernelKeeps.ret _
  | cons buffer rest ih =>
    cases count with
    | zero => exact Files.WriteActions.KernelKeeps.ret _
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply Procs.action_read (Reads.access ..) | with_reducible apply ih | files_io_step

private theorem readvChoice {k : KernelData} {table : FileTable} (context : Readv.Context k table)
    (regular : Option (ReadIovecRegularContext k context.toTransfer)) :
    Keeps tid source (Readv.Choice.read k context regular) := by
  unfold Readv.Choice.read
  repeat' files_io_step

private theorem readvEffect {k : KernelData} {table : FileTable} (s : SoloSiteFiles tid source k)
    (context : Readv.Context k table) (choice : Readv.Choice k context) :
    Keeps tid source (Readv.effect k context choice) := by
  unfold Readv.effect
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact offsetAfter s context.openFilePresent (Procs.MemoryFrame.iovecs (by assumption)) _)
    | (apply Files.WriteActions.KernelKeeps.effect; exact s.memory (Procs.MemoryFrame.iovecs (by assumption)))
    | files_io_step

theorem readvFile {k : KernelData} {table : FileTable} (s : SoloSiteFiles tid source k)
    (d : DescriptorContext k table) (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) :
    Keeps tid source (Readv.executeFile d space vector count) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first
    | with_reducible apply readvEffect s
    | with_reducible apply Procs.action_read (Reads.importIovecs ..)
    | with_reducible apply deviceGap
    | with_reducible apply directGap
    | with_reducible apply iovecsAccess
    | with_reducible apply readvChoice
    | files_io_step

/-- One copy-out (`writeUserBytesEnd`, lean-x86), complete or faulted part way. -/
private theorem ended (address : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    Keeps tid source (writeUserBytesEnd address bytes n full) := by
  intro c last ok h ran
  exact h.memory (Procs.MemoryFrame.writeEnd ran)

private theorem scatterCount (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Keeps tid source (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply ended | files_io_step

/-- The pipe read pass's reply count, its bound, and the discarded copy (lean-x86). -/
private theorem replyCount : Keeps tid source readCount := by
  unfold readCount
  repeat' files_io_step

private theorem drop {α : Type} {op : SysM α} (kept : Keeps tid source op) : Keeps tid source (discard op) := by
  show Keeps tid source (op >>= fun _ => pure PUnit.unit)
  repeat' first | exact kept | files_io_step

private theorem chosen (available count : Nat) : Keeps tid source (Pipe.ReadChoice.ofCount available count) := by
  unfold Pipe.ReadChoice.ofCount
  repeat' files_io_step

theorem pipeOf (id : PipeId) : Keeps tid source
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  apply Procs.action_read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) : Keeps tid source
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  rintro _ _ _ h ⟨⟩; exact h.same

theorem notifyReaders (id : PipeId) : Keeps tid source
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  rintro _ _ _ h ⟨⟩; exact readers h _ _

theorem notifyWriters (id : PipeId) : Keeps tid source
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  rintro _ _ _ h ⟨⟩; exact writers h _ _

private theorem readPass (f : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer) (n : Nat) (first : Bool) :
    Keeps tid source ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) f opened id bs n first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' first
    | with_reducible apply pipeOf
    | with_reducible exact replyCount
    | with_reducible apply drop
    | with_reducible apply chosen
    | with_reducible apply scatterCount
    | with_reducible apply setPipe
    | with_reducible apply notifyReaders
    | with_reducible apply notifyWriters
    | with_reducible apply block
    | files_io_step

private theorem readIterator (f : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer) (n : Nat) :
    Keeps tid source ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator) f opened id bs n) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first | with_reducible apply readPass | with_reducible apply pipeOf | files_io_step

theorem pipeScalar (f : OpenFileId) (opened : OpenFile) (id : PipeId) (buf n : BitVec 64) :
    Keeps tid source (Pipe.read f opened id buf n) := by
  unfold Pipe.read
  apply readIterator

theorem pipeVector (f : OpenFileId) (opened : OpenFile) (id : PipeId) (buf : BitVec 64) (n : BitVec 32) :
    Keeps tid source (Pipe.vector f opened id buf n false) := by
  unfold Pipe.vector
  simp only [Bool.false_eq_true, ite_false]
  repeat' first | with_reducible apply readIterator | with_reducible apply Procs.action_read (Reads.importIovecs ..) | files_io_step

/-- Every description is a pipe or a regular file. -/
private theorem transferRows {k : KernelData} {table : FileTable} (h : SoloSiteFiles tid source k)
    (d : DescriptorContext k table) : (∃ p, d.openFile.target = .pipe p) ∨ ∃ i, d.openFile.target = .file i := by
  rcases h.files _ _ d.openFilePresent with ⟨p,target,_⟩ | ⟨⟨i,target⟩,_⟩
  · exact .inl ⟨p,target⟩
  · exact .inr ⟨i,target⟩

theorem readBody (args : Read.Arguments) {ctx last : Context} {out}
    (h : SoloSiteFiles tid source ctx.kernel)
    (ran : (Read.execute args).run ctx = .ok (out,last)) : SoloSiteFiles tid source last.kernel := by
  unfold Read.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran; exact same ▸ h
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedRead _ _ _ _ test).trans same
    have after : SoloSiteFiles tid source c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact after
    · have kinds := transferRows h d
      simp only [pure_bind] at tail
      unfold FileOperations.read at tail
      split at tail <;> first
        | exact readFile h d _ _ _ after tail
        | exact pipeScalar _ _ _ _ _ after tail
        | (rename_i target; rcases kinds with ⟨_,hp⟩ | ⟨_,hf⟩ <;> simp_all only [reduceCtorEq])

theorem readvBody (args : Readv.Arguments) {ctx last : Context} {out}
    (h : SoloSiteFiles tid source ctx.kernel)
    (ran : (Readv.execute args).run ctx = .ok (out,last)) : SoloSiteFiles tid source last.kernel := by
  unfold Readv.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran; exact same ▸ h
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedReadVector _ _ test).trans same
    have after : SoloSiteFiles tid source c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact after
    · have kinds := transferRows h d
      unfold FileOperations.readv at tail
      split at tail <;> first
        | exact map _ (readvFile h d _ _ _) after tail
        | exact pipeVector _ _ _ _ _ after tail
        | (rename_i target; rcases kinds with ⟨_,hp⟩ | ⟨_,hf⟩ <;> simp_all only [reduceCtorEq])

/-! ## The `SIGPIPE` group exit -/

/-- The process facts of the inline exit stages, and the descriptor frame. -/
abbrev RawF (tid : Tid) (source : PipeId) (k : KernelData) := SoloRaw tid k ∧ SoloSiteFiles tid source k

theorem RawF.current {k : KernelData} (h : RawF tid source k) (sel : Option Tid) :
    RawF tid source {k with current := sel} :=
  ⟨⟨⟨⟨h.1.1.1.owner,h.1.1.1.group⟩,h.1.1.2.1,h.1.1.2.2⟩,h.1.2⟩,h.2.same⟩

private theorem foldResources {α : Type} (f : KernelData → α → KernelData)
    (keep : ∀ k x, Quiet.ExitNotify.resources (f k x) = Quiet.ExitNotify.resources k) (xs : List α)
    (k : KernelData) : Quiet.ExitNotify.resources (xs.foldl f k) = Quiet.ExitNotify.resources k := by
  induction xs generalizing k with
  | nil => rfl
  | cons x rest ih => rw [List.foldl_cons, ih, keep]

section Stages
open LinuxUserProofs.VM

/-- Group commitment stages the caller's own group, which leaves the caller exiting, or no task. -/
private theorem commitF {pid status} :
    Files.WriteActions.KernelKeeps (RawF tid source)
      ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status) := by
  intro ctx last members h ran
  refine ⟨(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloGroupExit
    ProvableZdr.Gate.Proof.Extra.EngineReplay.soloCommit) h.1 ran,?_⟩
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  cases chosen : ctx.kernel.process? pid with
  | none => rw [chosen] at ran; contradiction
  | some group =>
    rw [chosen] at ran
    cases ran
    have own := h.1.1.1
    cases atTask : ctx.kernel.task? tid with
    | some t =>
      by_cases same : pid = t.process
      · subst pid
        have leaders : Procs.TaskLeaders ctx.kernel := by
          intro id v hit
          obtain ⟨rfl,eq⟩ := own.owner _ _ hit
          exact eq
        refine ofResources h.2 ((foldResources _ ?_ _ _).trans rfl) ?_
        · intro k x
          cases x
          exact Quiet.ExitEffects.beginThread _ _ _ _ _
        · intro v hit active
          exact KfSigkill.staged_exiting leaders atTask group status v hit active
      · have noMembers : ctx.kernel.threadsInOrder pid = [] := by
          simp [KernelData.threadsInOrder,own.singleton atTask,Ne.symm same]
        rw [noMembers]
        exact h.2.same
    | none =>
      have empty : ctx.kernel.tasks.toList = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        rintro ⟨id,v⟩ mem
        have row := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
        obtain ⟨rfl,_⟩ := own.owner _ _ row
        cases atTask.symm.trans row
      have noMembers : ctx.kernel.threadsInOrder pid = [] := by simp [KernelData.threadsInOrder,empty]
      rw [noMembers]
      exact h.2.same

/-- One inline exit stage of the lone caller. -/
theorem advanceF {work clear} {ctx last : Context} {out task}
    (h : RawF tid source ctx.kernel) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (cur : ctx.kernel.current = some tid) (row : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work)
    (ran : (Exit.advance work clear).run ctx = .ok (out,last)) : RawF tid source last.kernel := by
  refine ⟨soloAdvanceRaw h.1 ordinary cur row phase ran,?_⟩
  have wait : work.wait = none := by simpa only [phase,SoloMode] using h.1.1.2.1 tid task row
  cases stage : work.stage with
  | cleanup =>
    have waits : GateWaits ctx.kernel := by
      intro id t entry wt hit blocked
      have mode := h.1.1.2.1 id t hit
      simp only [blocked,SoloMode] at mode
    obtain ⟨_,v,w,frame,_,eq⟩ := cleanupRaw cur row waits stage ran
    rw [eq]
    cases frame
    exact exiting h.2 w rfl rfl
  | release =>
    let k := ctx.kernel
    let base := finishExitStage k tid work .notify
    let marked := {task with phase := .exiting {work with stage := .notify}}
    have one := h.1.1.1.singleton row
    have rows : base.tasks.toList = [(tid,marked)] :=
      (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.aloneModify) k tid task _ row one
    have released : base.releaseDeparted [task] = .ok base :=
      releaseDeparted_terminal (by simp [rows,marked,Task.holdsResources,Task.exitWork])
    have raw := exit_release_run k tid task work clear ctx.answers ctx.events ctx.failedGrowths ctx.cpu cur row stage
    rw [released] at raw
    dsimp only at raw
    rw [LinuxUser.Syscalls.setReleased_run] at raw
    dsimp only [Except.map] at raw
    rw [raw] at ran
    cases ran
    exact exiting h.2 _ rfl rfl
  | notify =>
    obtain ⟨proc,group,_⟩ := h.1.1.1.group task row
    have pid := (h.1.1.1.owner _ _ row).2
    have group : ctx.kernel.process? task.process = some proc := pid ▸ group
    let retired := retireExitTask ctx.kernel tid task.process
    have empty := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.retired_empty)
      ctx.kernel tid task row (h.1.1.1.singleton row)
    obtain ⟨f,_,lookup⟩ := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.ProcessesKept.retire)
      ctx.kernel tid task.process task.process
    have entry : retired.process? task.process = some (f proc) := by rw [lookup,group]; rfl
    obtain ⟨adopted,q,reparent,gone,found,_,_,_⟩ := reparent_last_ordinary retired tid task (f proc)
      ctx empty entry (by simp [ProcessId.requireNotGlobalInit,pid,ordinary])
      (fun bad => (ordinary (pid ▸ bad)).elim)
    have rep : Quiet.ExitNotify.resources adopted = Quiet.ExitNotify.resources retired :=
      Quiet.ExitNotify.reparent reparent
    have ret : Quiet.ExitNotify.resources retired = Quiet.ExitNotify.resources ctx.kernel := by
      simp only [retired]
      unfold VM.retireExitTask KernelData.retireSignalTarget KernelData.rememberLeader
      dsimp only [Id.run]
      repeat first | rfl | split
    have kept := rep.trans ret
    simp only [Quiet.ExitNotify.resources, Prod.mk.injEq] at kept
    obtain ⟨_,_,_,_,_,opened,kvm⟩ := kept
    have list : adopted.tasks.toList = [] := List.isEmpty_iff.mp ((Std.TreeMap.isEmpty_toList).trans gone)
    have check : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.checkInitExit) adopted task.process).run ctx = .ok ((),ctx) := by
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.checkInitExit))))
      simp [ProcessId.requireNotGlobalInit,pid,ordinary]; rfl
    have currentTask : ctx.kernel.currentTask? = some task := by simp [KernelData.currentTask?,cur,row]
    simp only [Exit.advance,getCurrent,getCurrentTask,cur,currentTask,stage,
      StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at ran
    simp only [retired,retireExitTask] at reparent
    rw [reparent] at ran
    simp only [Bind.bind,Except.bind,list,List.any_nil,Bool.false_eq_true,ite_false] at ran
    simp only [StateT.bind,StateT.run] at check ran
    rw [check] at ran
    simp only [Bind.bind,Except.bind,found,finishProcess_last adopted _ q _ _ found gone] at ran
    cases parent : q.parentThread.isSome <;> simp only [parent,Bool.false_eq_true,ite_false,ite_true] at ran
    · cases ep : q.externalParent.isNone <;> rw [ep] at ran <;> cases ran <;> exact vacant h.2 gone opened kvm
    · cases ran

theorem runStagesF (ordinary : tid.toProcessId ≠ .namespaceInit) (who stages clear) :
    Files.WriteActions.KernelKeeps (RawF tid source) (Exit.runStages who stages clear) := by
  intro ctx last v h ran
  unfold Exit.runStages at ran
  obtain ⟨_,mid,looped,tail⟩ := run_bind_ok ran
  cases tail
  refine Walk.loop_kept _ _ (fun due _ c l v inv body => ?_) h looped
  have action := Transfers.run_get_bind body
  try dsimp only at action
  split at action
  · rename_i work picked
    split at action
    · obtain ⟨_,c1,set,rest⟩ := run_bind_ok action
      cases set
      obtain ⟨_,c2,advanced,finish⟩ := run_bind_ok rest
      cases finish
      obtain ⟨t,row,exiting⟩ := Option.bind_eq_some_iff.mp picked
      have phase : t.phase = .exiting work := by
        unfold Task.exitWork at exiting
        split at exiting
        · cases exiting; assumption
        · contradiction
      obtain rfl := (inv.1.1.1.owner who t row).1
      exact advanceF (ctx := {c with kernel := {c.kernel with current := some who}})
        (RawF.current inv _) ordinary rfl row phase advanced
    · cases action; exact inv
  · cases action; exact inv

/-- `soloFatalRaw`, carrying the descriptor frame. -/
theorem fatalF (ordinary : tid.toProcessId ≠ .namespaceInit) (pid status) :
    Files.WriteActions.KernelKeeps (RawF tid source) (Exit.fatal pid status) := by
  unfold Exit.fatal
  dsimp +zetaHave only
  refine Files.WriteActions.KernelKeeps.seq (Procs.action_read Walk.Reads.getState) (fun _ => ?_)
  rw [Files.check_init_exit_eq]
  refine Files.WriteActions.KernelKeeps.seq (Procs.action_read (Execs.reads_liftRequire _)) (fun _ => ?_)
  refine Files.WriteActions.KernelKeeps.seq commitF (fun members => ?_)
  refine Files.WriteActions.KernelKeeps.seq (Procs.action_read Walk.Reads.getState) (fun _ => ?_)
  refine Files.WriteActions.KernelKeeps.seq (fun h ran => ?_) (fun _ => ?_)
  · cases ran; exact RawF.current h none
  · split
    · refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => Files.WriteActions.KernelKeeps.ret _)
      intro c last v h ran
      apply Walk.loop_kept _ _ _ h ran
      intro x _ _ _ _
      apply Files.WriteActions.KernelKeeps.seq (runStagesF ordinary _ _ _)
      intro _; exact Files.WriteActions.KernelKeeps.ret _
    · exact Files.WriteActions.KernelKeeps.ret _

end Stages

/-! ## The write walk -/

private theorem pipeSignal (ordinary : tid.toProcessId ≠ .namespaceInit) (target : Tid) (receiver : Task) :
    Files.WriteActions.KernelKeeps (RawF tid source) (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro c last out old ran
  unfold Tkill.send at ran
  obtain ⟨delivery,mid,prep,tail⟩ := run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) target receiver Signal.SI_USER c mid delivery prep
  have base : RawF tid source mid.kernel := eq ▸ old
  cases delivery with
  | dropped => cases tail; exact base
  | queued info =>
    obtain ⟨_,next,queued,done_⟩ := run_bind_ok tail
    cases done_; cases queued
    refine ⟨⟨⟨base.1.1.1.modifyTask target _ (fun _ => rfl),base.1.1.2.1.modify target _ (fun _ ok => ok),base.1.1.2.2⟩,?_⟩,
      modifyTask base.2 target _ (fun _ => rfl) (fun _ h => h)⟩
    intro t tab fd slot f row atTable desc hit
    rw [task?_modifyTask] at row
    split at row
    · subst target
      obtain ⟨before,found,rfl⟩ := Option.map_eq_some_iff.mp row
      exact base.1.2 found atTable desc hit
    · exact base.1.2 row atTable desc hit
  | fatal =>
    obtain ⟨caller,next,read,fatal⟩ := run_bind_ok tail
    obtain ⟨rfl,_⟩ := run_getCurrentTask read
    exact fatalF ordinary _ _ base fatal

private theorem notifyAfter (id : PipeId) (first : Bool) : Keeps tid source
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | with_reducible apply notifyReaders | with_reducible apply notifyWriters | files_io_step

private theorem readBuffers (buffers : List UserBuffer) (n : Nat) (fault : Option Nat) :
    Keeps tid source (LinuxUser.Syscalls.Files.readBuffers buffers n fault) := by
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first | with_reducible apply Procs.action_read (Reads.access ..) | with_reducible exact Procs.action_read Reads.space | files_io_step

private theorem pipeReadState (id : PipeId) : Reads
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

private theorem discardAnswer : Keeps tid source (discard readAnswer) := by
  rintro ⟨k,ans,events,failed,cpu⟩ _ _ h ran
  cases ans <;> cases ran; exact h

private theorem peeked (count : Nat) : Keeps tid source (peekAnswers count) := by
  unfold peekAnswers
  repeat' files_io_step

/-- The write pass's failure choice (lean-x86): the reply's chunk and errno, read ahead. -/
private theorem writeChoice (chunks : Nat) : Keeps tid source (Pipe.WriteChoice.read chunks) := by
  unfold Pipe.WriteChoice.read
  repeat' first | with_reducible exact peeked _ | with_reducible exact discardAnswer | files_io_step

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem writePass (ordinary : tid.toProcessId ≠ .namespaceInit) (file opened id bs n written first)
    {c last : Context} {out} (h : RawF tid source c.kernel)
    (ran : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id bs n written first).run c = .ok (out,last)) : SoloSiteFiles tid source last.kernel := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass)) at $(Lean.mkIdent `ran):ident))
  obtain ⟨pipe,mid,got,rest⟩ := run_bind_ok ran
  have base : RawF tid source mid.kernel := pipeReadState id got ▸ h
  have tail := Transfers.run_get_bind rest
  change (ite ((!mid.kernel.pipeHasReader id) = true) _ _ : SysM Outcome).run mid = .ok (out,last) at tail
  by_cases missing : (!mid.kernel.pipeHasReader id) = true
  · rw [ite_eq_left missing] at tail
    obtain ⟨who,c1,select,afterSelection⟩ := run_bind_ok tail
    obtain ⟨sameSelection,_⟩ := run_getCurrent select
    subst c1
    obtain ⟨task,c2,read,afterTask⟩ := run_bind_ok afterSelection
    obtain ⟨sameTask,_⟩ := run_getCurrentTask read
    subst c2
    obtain ⟨sent,c3,signal,afterSignal⟩ := run_bind_ok afterTask
    have after := pipeSignal ordinary who task base signal
    obtain ⟨_,c4,notify,finish⟩ := run_bind_ok afterSignal
    have held := notifyAfter id first after.2 notify
    split at finish <;> cases finish <;> exact held
  · rw [ite_eq_right missing] at tail
    have keep : ∀ {α} {op : SysM α} {v}, Keeps tid source op → op.run mid = .ok (v,last) →
        SoloSiteFiles tid source last.kernel :=
      fun kept acted => kept base.2 acted
    apply keep _ tail
    repeat' first
      | with_reducible apply readBuffers
      | with_reducible apply writeChoice
      | with_reducible apply setPipe
      | with_reducible apply notifyAfter
      | with_reducible apply notifyReaders
      | with_reducible apply block
      | with_reducible exact discardAnswer
      | files_io_step

private theorem writeScalar (ordinary : tid.toProcessId ≠ .namespaceInit) (file opened id buf n)
    {c last : Context} {out} (h : RawF tid source c.kernel)
    (ran : (Pipe.write file opened id buf n).run c = .ok (out,last)) : SoloSiteFiles tid source last.kernel := by
  unfold Pipe.write at ran
  dsimp +zetaHave only at ran
  split at ran
  · cases ran; exact h.2
  · exact writePass ordinary _ _ _ _ _ _ _ h ran

private theorem writeVector (ordinary : tid.toProcessId ≠ .namespaceInit) (file opened id buf n)
    {c last : Context} {out} (h : RawF tid source c.kernel)
    (ran : (Pipe.vector file opened id buf n true).run c = .ok (out,last)) : SoloSiteFiles tid source last.kernel := by
  unfold Pipe.vector at ran
  obtain ⟨v,mid,got,rest⟩ := run_bind_ok ran
  have after : RawF tid source mid.kernel := Reads.importIovecs _ _ got ▸ h
  cases v <;> dsimp only at rest
  · cases rest; exact after.2
  · cases rest; exact after.2
  · exact writePass ordinary _ _ _ _ _ _ _ after rest

/-- At a safe solo cut the engine can write only to a pipe (as `SoloGroupIO`): both regular
descriptions are read-only. -/
def WritablePipes (tid : Tid) (k : KernelData) : Prop :=
  ∀ {t tab fd slot f}, k.task? tid = some t → k.fileTable? t.fileTable = some tab →
    tab.descriptors.get? fd = some slot → k.openFiles.openFiles.get? slot.openFileId = some f →
    f.Writable → ∃ p, f.target = .pipe p

theorem WritablePipes.atPrefix {loaded ports past s} (safe : Llama2c.PrefixSafe loaded tid ports)
    (hist : AdmittedEdges loaded past s) (prior : ∀ e ∈ past, Ladder.exitStatus? e.events = none) :
    WritablePipes tid s.external := by
  have cut := (extend_solo_prefix hist prior []).1
  simp only [Ladder.trace,List.append_nil] at cut
  have opened := (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (past.map Edge.decision)).opened
  rw [cut] at opened
  intro t tab fd slot f row atTab desc hit writable
  have seen : LinuxUserPrelude.descriptorFile? s tid fd = some f := by
    simp only [LinuxUserPrelude.descriptorFile?,Option.bind_eq_bind,row,atTab,desc,Option.bind_some,hit]
  rcases opened _ _ seen with ⟨_,hp⟩ | ⟨_,hp⟩ | ⟨_,ro⟩
  · exact ⟨_,hp⟩
  · exact ⟨_,hp⟩
  · rcases writable.2 with one | two <;> omega

theorem WritablePipes.grows {k u : KernelData} (h : WritablePipes tid k) (g : KernelFrame.Grows k u) :
    WritablePipes tid u := by
  apply g.induct_state (A := WritablePipes tid) @h
  intro v id start count region hit old
  unfold StackGrowth.grow
  split <;> exact old

private theorem writableTarget {ctx : Context} {table : FileTable} (cur : ctx.kernel.current = some tid)
    (files : WritablePipes tid ctx.kernel) (found : ctx.kernel.currentFileTable? = some table)
    (d : DescriptorContext ctx.kernel table) (access : WriteAccess d) : ∃ p, d.openFile.target = .pipe p := by
  simp only [KernelData.currentFileTable?,KernelData.currentTask?,cur,Option.bind_some,Option.bind_eq_some_iff] at found
  obtain ⟨_,row,atTable⟩ := found
  exact files row atTable d.descriptorPresent d.openFilePresent access.writable

theorem writeBody (ordinary : tid.toProcessId ≠ .namespaceInit) (args : Write.Arguments) {ctx last : Context} {out}
    (h : RawF tid source ctx.kernel) (files : WritablePipes tid ctx.kernel) (cur : ctx.kernel.current = some tid)
    (ran : (Write.execute args).run ctx = .ok (out,last)) : SoloSiteFiles tid source last.kernel := by
  unfold Write.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran; exact (same ▸ h).2
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedWrite _ _ _ _ test).trans same
    have after : RawF tid source c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact after.2
    · rename_i access
      obtain ⟨id,pipe⟩ := writableTarget cur files found d access.toWriteAccess
      try simp only [pure_bind] at tail
      unfold FileOperations.write at tail
      split at tail <;> first
        | exact writeScalar ordinary _ _ _ _ _ after tail
        | (rename_i target; rw [pipe] at target; contradiction)

theorem writevBody (ordinary : tid.toProcessId ≠ .namespaceInit) (args : Writev.Arguments) {ctx last : Context} {out}
    (h : RawF tid source ctx.kernel) (files : WritablePipes tid ctx.kernel) (cur : ctx.kernel.current = some tid)
    (ran : (Writev.execute args).run ctx = .ok (out,last)) : SoloSiteFiles tid source last.kernel := by
  unfold Writev.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,ran⟩ := Transfers.front ran
  cases d <;> dsimp only at ran
  · cases ran; exact (same ▸ h).2
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedWriteVector _ _ test).trans same
    have after : RawF tid source c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact after.2
    · rename_i access
      obtain ⟨id,pipe⟩ := writableTarget cur files found d access
      try simp only [pure_bind] at tail
      unfold FileOperations.writev at tail
      split at tail <;> first
        | exact writeVector ordinary _ _ _ _ _ after tail
        | (rename_i target; rw [pipe] at target; contradiction)

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SoloFilesIO

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files
open SoloFilesIO

set_option maxHeartbeats 700000 in
/-- **The I/O raw frames.** The raw handler of read, write, readv or writev keeps the descriptor
half of `SoloSite`. -/
theorem soloIOFileFrames {loaded tid ports past s nr raw answers cpu r}
    (safe : Llama2c.PrefixSafe loaded tid ports) (hist : AdmittedEdges loaded past s)
    (before : ∀ e ∈ past, Ladder.exitStatus? e.events = none) (facts : SoloFacts tid s.external)
    (h : SoloSiteFiles tid ports.source s.external) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (cur : s.external.current = some tid) (number : nr = 0 ∨ nr = 1 ∨ nr = 19 ∨ nr = 20)
    (ran : Syscalls.execute s.external nr raw answers cpu = .ok r) :
    SoloSiteFiles tid ports.source r.kernel := by
  have rows : SoloFileRows tid s.external := SoloFileRows.atPrefix safe hist before
  have base : SoloRaw tid s.external := ⟨facts,rows.nonSocket⟩
  have files : WritablePipes tid s.external := WritablePipes.atPrefix safe hist before
  rcases number with rfl | rfl | rfl | rfl
  · apply Walk.dispatch_noKvm (handler := fun a => growingStacks (Read.execute (.decode a)))
      (R := SoloSiteFiles tid ports.source) SoloSiteFiles.noKvm rfl _ ran
    intro last out body
    exact KernelFrame.stack_retries (Q := fun _ u => SoloSiteFiles tid ports.source u)
      (fun grows inner => readBody _ (growsF h grows) inner) body
  · apply Walk.dispatch_noKvm (handler := fun a => growingStacks (Write.execute (.decode a)))
      (R := SoloSiteFiles tid ports.source) SoloSiteFiles.noKvm rfl _ ran
    intro last out body
    exact KernelFrame.stack_retries (Q := fun _ u => SoloSiteFiles tid ports.source u)
      (fun grows inner => writeBody ordinary _ ⟨base.quiet grows.quiet,growsF h grows⟩ (files.grows grows)
        (grows.quiet.current.trans cur) inner) body
  · apply Walk.dispatch_noKvm (handler := fun a => growingStacks (Readv.execute (.decode a)))
      (R := SoloSiteFiles tid ports.source) SoloSiteFiles.noKvm rfl _ ran
    intro last out body
    exact KernelFrame.stack_retries (Q := fun _ u => SoloSiteFiles tid ports.source u)
      (fun grows inner => readvBody _ (growsF h grows) inner) body
  · apply Walk.dispatch_noKvm (handler := fun a => growingStacks (Writev.execute (.decode a)))
      (R := SoloSiteFiles tid ports.source) SoloSiteFiles.noKvm rfl _ ran
    intro last out body
    exact KernelFrame.stack_retries (Q := fun _ u => SoloSiteFiles tid ports.source u)
      (fun grows inner => writevBody ordinary _ ⟨base.quiet grows.quiet,growsF h grows⟩ (files.grows grows)
        (grows.quiet.current.trans cur) inner) body

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
