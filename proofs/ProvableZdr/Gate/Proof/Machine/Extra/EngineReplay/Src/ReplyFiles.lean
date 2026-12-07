import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReplyOutput
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.RecordedSite
import ProvableZdr.Gate.Proof.Machine.ProcessRegularRead
import ProvableZdr.Gate.Proof.Machine.KernelFrame.SignalScan
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorUpdates

/-! # The descriptor relation across a paired reply (`ReplyFilesSrc`)

`NextSource.files` relates the joint engine to its standalone run (`FilePair`): descriptors 0 to
4 name the same objects, the two descriptor tables have the same installed and reserved slots,
and the input pipes have the same chunk layout. `open`, `close`, `read` and a `readv` of
descriptor 0 change the slots or consume input on both sides alike; they are the named input
`ReplyFilesPairedSrc`. Every other call of the engine keeps, on each kernel, the rows the relation
reads (`FileRows`): the engine's descriptor table, the targets of its descriptors and the input
pipe. Then `FilePair.joint` and `FilePair.solo` carry the relation.

The frame is one statement about one kernel (`fileRowsFrame`), used on both. Its inputs are the
pending-call facts of the H0 site and three descriptor facts (`FileCallSite`): every descriptor is
a pipe end or a regular file, descriptors 1 and 2, when open for writing, write a pipe other than
the input that still has a reader, and descriptors 3 and 4 are regular files.

The walk (`FileFrame`) keeps `Held`: the engine's table reference, the descriptor tables, the
target of every description other than an epoll instance (a wake-up rewrites an epoll state), the
input pipe and the KVM rows, and the engine's row stays free of pending signals and rseq refreshes.
A write reaches a pipe with a reader (so no `SIGPIPE`) that is not the input; a `readv` of
descriptor 3 or 4 reads a regular file and moves only its offset and memory. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUserProofs.EngineProjection LinuxUserProofs.VM

/-- One kernel at the engine's pending call, with the descriptor facts the file-row frame
reads. -/
structure FileCallSite (k : KernelState) (tid : Tid) (t : Task) (e : SyscallEntry) (source : PipeId) :
    Prop where
  pending : StartupCall.Pending k tid t e
  call : EngineEntryFacts e
  plain : ∀ fd f, descriptorFile? k tid fd = some f →
    (∃ p, f.target = .pipe p) ∨ ∃ i, f.target = .file i
  out : ∀ fd ∈ ([1,2] : List Nat), ∀ f, descriptorFile? k tid fd = some f → f.Writable →
    ∃ p, f.target = .pipe p ∧ p ≠ source ∧ k.external.pipeHasReader p = true
  regular : ∀ fd ∈ ([3,4] : List Nat), ∀ f, descriptorFile? k tid fd = some f → ∃ i, f.target = .file i

/-- The calls both machines pair by their effect on the slots or on the input: `read`, `open`,
`close`, and `readv` of descriptor 0. -/
def PairedFileCall (e : SyscallEntry) : Prop :=
  (Engine.syscallNumber e.context).toNat = Llama2c.SYS_read ∨
    (Engine.syscallNumber e.context).toNat = Llama2c.SYS_open ∨
    (Engine.syscallNumber e.context).toNat = Llama2c.SYS_close ∨
    ((Engine.syscallNumber e.context).toNat = Llama2c.SYS_readv ∧
      ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = 0)

/-- `ReplyFilesSrc` at the paired calls. -/
def ReplyFilesPairedSrc : Prop :=
  ∀ {h j w answers finish events i q run joint b req weights loaded past s t saved next},
    Invariant installed h j w → SourceFacts h j → Recorded h i q run joint → Current h i q run.tid →
    runqLaunch gateElf b req weights run loaded → ProjectionPrefix run joint loaded run.steps past s →
    NextSource run past j s → j.external.current = some run.tid → j.external.task? run.tid = some t →
    t.phase = .syscall saved → PairedFileCall saved →
    Unkilled j run.tid → Engine.step P j (.reply answers) = .next finish events →
    Engine.step P s (.reply answers) = .next next events →
    ∀ t', finish.external.task? run.tid = some t' → t'.exitWork = none → FilePair run finish next

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.FileFrame
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Walk

/-! ## The kept rows -/

/-- What the relation reads of a description: its target, except for an epoll instance, whose
state a wake-up rewrites. -/
def key (f : OpenFile) : Option OpenTarget :=
  match f.target.testEpoll with
  | .is _ => none
  | _ => some f.target

theorem key_plain {f : OpenFile} (plain : (∃ p, f.target = .pipe p) ∨ ∃ i, f.target = .file i) :
    key f = some f.target := by
  rcases plain with ⟨p,h⟩ | ⟨i,h⟩ <;> simp [key,h,OpenTarget.testEpoll]

theorem key_some {f : OpenFile} {t : OpenTarget} (h : key f = some t) : f.target = t := by
  unfold key at h
  split at h
  · cases h
  · exact Option.some.inj h

/-- A wake-up keeps every key. -/
theorem key_epolls (files : OpenFileTable) (g : Epoll.State → Epoll.State) (id : OpenFileId) :
    ((files.mapEpolls g).openFiles.get? id).map key = (files.openFiles.get? id).map key := by
  simp only [OpenFileTable.mapEpolls,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map]
  cases files.openFiles[id]? with
  | none => rfl
  | some f =>
    simp only [Option.map_some]
    congr 1
    cases target : f.target <;> simp [key,target,OpenTarget.testEpoll]

/-- The engine's table reference, the descriptor tables, the keys of the descriptions and the
input pipe of `base`. -/
structure Rows (tid : Tid) (source : PipeId) (base k : KernelData) : Prop where
  row : (k.task? tid).map Task.fileTable = (base.task? tid).map Task.fileTable
  tables : k.fileTables = base.fileTables
  files : ∀ id, (k.openFiles.openFiles.get? id).map key = (base.openFiles.openFiles.get? id).map key
  pipe : k.pipe? source = base.pipe? source

/-- The rows, the KVM rows, and a quiet engine row (the completion resumes it as it is). -/
structure Held (tid : Tid) (source : PipeId) (base k : KernelData) : Prop extends Rows tid source base k where
  kvm : k.drivers.kvm = base.drivers.kvm
  free : VM.NoKvm base
  quiet : ∀ t, k.task? tid = some t → t.signalPending = false ∧ t.rseqNotify = false

variable {tid : Tid} {source : PipeId} {base k u : KernelData}

theorem Rows.same (h : Rows tid source base k) (tasks : u.tasks = k.tasks := by rfl)
    (tables : u.fileTables = k.fileTables := by rfl) (opened : u.openFiles = k.openFiles := by rfl)
    (pipes : u.pipes = k.pipes := by rfl) : Rows tid source base u := by
  refine ⟨?_,tables.trans h.tables,fun id => by rw [opened]; exact h.files id,?_⟩
  · simp only [KernelData.task?,tasks]; exact h.row
  · simp only [KernelData.pipe?,pipes]; exact h.pipe

theorem Rows.modifyTask (h : Rows tid source base k) (i : Tid) (f : Task → Task)
    (table : ∀ t, (f t).fileTable = t.fileTable) : Rows tid source base (k.modifyTask i f) := by
  refine ⟨?_,h.tables,h.files,h.pipe⟩
  rw [task?_modifyTask]
  split
  · rename_i eq
    subst eq
    rw [Option.map_map,show Task.fileTable ∘ f = Task.fileTable from funext table]
    exact h.row
  · exact h.row

theorem Held.same (h : Held tid source base k) (tasks : u.tasks = k.tasks := by rfl)
    (tables : u.fileTables = k.fileTables := by rfl) (opened : u.openFiles = k.openFiles := by rfl)
    (pipes : u.pipes = k.pipes := by rfl) (kvm : u.drivers.kvm = k.drivers.kvm := by rfl) : Held tid source base u :=
  ⟨h.toRows.same tasks tables opened pipes,kvm.trans h.kvm,h.free,
    fun t found => h.quiet t (by simpa only [KernelData.task?,tasks] using found)⟩

theorem Held.init {s : KernelState} {t e} (p : StartupCall.Pending s tid t e) :
    Held tid source s.external s.external := by
  refine ⟨⟨rfl,rfl,fun _ => rfl,rfl⟩,rfl,p.kvm,fun x found => ?_⟩
  cases Option.some.inj (found.symm.trans p.found)
  exact ⟨p.quiet,p.refresh⟩

/-- No description is on a KVM object: the keys of `base` say so, as `base` has none. -/
theorem Held.noKvm (h : Held tid source base k) : VM.NoKvm k := by
  refine ⟨fun id file hit o target => ?_,by rw [h.kvm]; exact h.free.vms⟩
  have same := h.files id
  rw [hit,Option.map_some] at same
  obtain ⟨f,was,eq⟩ := Option.map_eq_some_iff.mp same.symm
  have mine : key file = some file.target := by simp [key,target,OpenTarget.testEpoll]
  rw [mine] at eq
  exact h.free.files id f was o ((key_some eq).trans target)

theorem Held.memory (h : Held tid source base k) (m : Procs.MemoryFrame k u) : Held tid source base u := by
  cases m
  exact h.same

theorem Held.grown (h : Held tid source base k) (g : KernelFrame.Grows k u) : Held tid source base u := by
  apply g.induct_state h
  intro v id a n region _ prev
  unfold StackGrowth.grow
  split <;> exact prev.same

theorem Held.offset (h : Held tid source base k) {id f} (atId : k.openFiles.openFiles.get? id = some f)
    (n : Nat) : Held tid source base (k.setOpenFileOffset id f n) := by
  refine ⟨⟨h.row,h.tables,fun x => ?_,h.pipe⟩,h.kvm,h.free,h.quiet⟩
  rw [← h.files x]
  simp only [KernelData.setOpenFileOffset,OpenFileTable.insert,Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_insert]
  split
  · rename_i eq
    obtain rfl : id = x := Std.LawfulEqCmp.eq_of_compare eq
    simp only [Std.TreeMap.get?_eq_getElem?] at atId
    rw [atId]
    rfl
  · rfl

theorem Held.epolls (h : Held tid source base k) (g : Epoll.State → Epoll.State) :
    Held tid source base {k with openFiles := k.openFiles.mapEpolls g} :=
  ⟨⟨h.row,h.tables,fun x => (key_epolls _ g x).trans (h.files x),h.pipe⟩,h.kvm,h.free,h.quiet⟩

theorem Held.setPipe (h : Held tid source base k) {id : PipeId} (p : LinuxUser.Pipe) (other : id ≠ source) :
    Held tid source base {k with pipes := k.pipes.insert id p} := by
  refine ⟨⟨h.row,h.tables,h.files,?_⟩,h.kvm,h.free,h.quiet⟩
  rw [← h.pipe]
  simp [KernelData.pipe?,Std.TreeMap.getElem?_insert,other]

theorem Held.setTask (h : Held tid source base k) {id t} (has : k.task? id = some t) (next : Task)
    (table : next.fileTable = t.fileTable) (signal : next.signalPending = t.signalPending)
    (rseq : next.rseqNotify = t.rseqNotify) : Held tid source base (k.setTask id next) := by
  refine ⟨⟨?_,h.tables,h.files,h.pipe⟩,h.kvm,h.free,?_⟩
  · rw [task?_setTask]
    split
    · rename_i eq
      subst eq
      rw [← h.row,has]
      simp [table]
    · exact h.row
  · intro y got
    rw [task?_setTask] at got
    split at got
    · rename_i eq
      subst eq
      cases Option.some.inj got
      obtain ⟨a,b⟩ := h.quiet _ has
      exact ⟨signal.trans a,rseq.trans b⟩
    · exact h.quiet _ got

theorem Held.sync (h : Held tid source base k) (file : FileId) : Held tid source base (k.syncFile file) := by
  have facts := BssStep.syncFile_meta k file
  exact h.same facts.1 (KernelFrame.DescriptorOps.syncFile (KernelFrame.DescriptorOps.refl h.noKvm) file).tables
    facts.2.2.1 (Sub.KfFields.SinkRWArms.syncFile_pipes _ _) facts.2.2.2.2.1

/-- The kept rows of a final kernel are the relation's rows of that kernel. -/
theorem Rows.toFileRows {k u : KernelState} (h : Rows tid source k.external u.external)
    (plain : ∀ fd f, descriptorFile? k tid fd = some f → (∃ p, f.target = .pipe p) ∨ ∃ i, f.target = .file i) :
    FileRows tid source k u := by
  have table : ((u.external.task? tid).bind fun t => u.external.fileTable? t.fileTable) =
      (k.external.task? tid).bind fun t => k.external.fileTable? t.fileTable := by
    have row := h.row
    cases atU : u.external.task? tid <;> cases atK : k.external.task? tid <;>
      simp only [atU,atK,Option.map_some,Option.map_none,Option.some.injEq,reduceCtorEq] at row
    · rfl
    · simp only [Option.bind_some,KernelData.fileTable?,h.tables,row]
  refine ⟨table,fun fd => ?_,h.pipe⟩
  have split (x : KernelState) : descriptorFile? x tid fd =
      (((x.external.task? tid).bind fun t => x.external.fileTable? t.fileTable).bind
        fun table => table.descriptors.get? fd).bind
        fun entry => x.external.openFiles.openFiles.get? entry.openFileId := by
    simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_assoc]
  have seen := plain fd
  rw [split] at seen
  rw [split,split,table]
  cases atE : (((k.external.task? tid).bind fun t => k.external.fileTable? t.fileTable).bind
      fun table => table.descriptors.get? fd) with
  | none => rfl
  | some entry =>
    rw [atE] at seen
    simp only [Option.bind_some] at seen ⊢
    have same := h.files entry.openFileId
    cases atK : k.external.openFiles.openFiles.get? entry.openFileId with
    | none =>
      rw [atK,Option.map_none] at same
      rw [Option.map_eq_none_iff.mp same]
    | some f =>
      rw [atK,Option.map_some,key_plain (seen f atK)] at same
      obtain ⟨g,atU,eq⟩ := Option.map_eq_some_iff.mp same
      rw [atU,Option.map_some,Option.map_some,key_some eq]

/-! ## Completion -/

/-- A returning call whose caller has no pending signal and no rseq refresh completes by putting
the caller back in user mode, and changes nothing else in the kernel. -/
private theorem completeReturns {s u : KernelState} {es} {r : Syscalls.Result} {value}
    (returned : r.outcome = .returns value)
    (calm : ∀ t, r.kernel.task? tid = some t → t.signalPending = false ∧ t.rseqNotify = false)
    (step : Engine.completeSyscall P s tid r = .next u es) :
    ∃ c : KernelData.PendingSyscall r.kernel tid,
      u.external = r.kernel.setTask tid {c.task with phase := .user} := by
  simp only [Engine.completeSyscall,Rseq.guardTransition,returned] at step
  split at step <;> try contradiction
  split at step
  · have gaps : ∀ (c : Prop) [Decidable c] (a b),
        (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next u es := by
      intro c _ a b
      split <;> nofun
    exact (gaps _ _ _ step).elim
  cases caller : r.kernel.pendingSyscall? tid with
  | none => simp only [caller] at step; contradiction
  | some c =>
    simp only [caller] at step
    refine ⟨c,?_⟩
    have row : r.kernel.task? tid = some c.task := Option.get_mem c.present
    obtain ⟨sig,rseq⟩ := calm c.task row
    have sig' : ({c.task with phase := .user} : Task).signalPending = false := sig
    have back : (r.kernel.setTask tid {c.task with phase := .user}).task? tid =
        some {c.task with phase := .user} := by
      simp [task?_setTask]
    unfold Engine.deliverSignals at step
    simp only [Engine.resumeSyscall,back,sig',Bool.false_eq_true,ite_false] at step
    rw [ProvableZdr.Gate.Proof.Files.finish_signal_eq] at step
    simp only [Rseq.onUserReturn,Rseq.refreshIfNotified,back,Option.any_some] at step
    simp only [rseq,Bool.and_false,Bool.false_eq_true,ite_false,Step.Result.next.injEq] at step
    rw [← step.1]
    first | rfl | simp only [rseq]

theorem complete {s u : KernelState} {r : Syscalls.Result} {es} (h : Held tid source base r.kernel)
    (ordinary : NoRestore r.outcome) (done_ : Engine.completeSyscall P s tid r = .next u es) :
    Rows tid source base u.external := by
  cases out : r.outcome with
  | executes a b => exact (ordinary.2 _ _ out).elim
  | restores a b => exact (ordinary.1 _ _ out).elim
  | returns value =>
    obtain ⟨c,eq⟩ := completeReturns out h.quiet done_
    rw [eq]
    have row : r.kernel.task? tid = some c.task := Option.get_mem c.present
    exact (h.setTask row {c.task with phase := .user} rfl rfl rfl).toRows
  | blocked =>
    simp only [Engine.completeSyscall,out,Rseq.guardTransition] at done_
    repeat' first
      | contradiction
      | (cases done_; exact h.toRows.same)
      | (cases done_; exact (h.toRows.modifyTask tid Rseq.scheduleRefresh (fun _ => rfl)).same)
      | split at done_
  | exits =>
    simp only [Engine.completeSyscall,out,Rseq.guardTransition] at done_
    repeat' first | contradiction | (cases done_; exact h.toRows) | split at done_

/-! ## Dispatch -/

/-- The driver release at the end of dispatch has nothing to release. -/
theorem dispatch {nr raw answers cpu r handler} (which : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run {kernel := k, answers, cpu} = .ok (out,last) →
      Held tid source base last.kernel ∧ NoRestore out)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    Held tid source base r.kernel ∧ NoRestore r.outcome := by
  unfold Syscalls.execute at ran
  rw [which] at ran
  obtain ⟨last,whole,kernel⟩ := Walk.runOutcome_ok ran
  rw [kernel]
  unfold withDriverReleaseOnReturn at whole
  obtain ⟨out,mid,inner,tail⟩ := run_bind_ok whole
  obtain ⟨h,good⟩ := body inner
  dsimp only at tail
  split at tail
  · obtain ⟨_,c,read,rest⟩ := run_bind_ok tail
    obtain ⟨rfl,_⟩ := run_getCurrentTask read
    obtain ⟨⟨⟩,after,sweep,done_⟩ := run_bind_ok rest
    change Kvm.releaseUnheld _ _ = .ok (_, _) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ h.noKvm.allKvmReferenced] at sweep
    cases sweep
    obtain ⟨eq,rfl⟩ := Prod.mk.inj (Except.ok.inj done_)
    exact ⟨h,eq ▸ good⟩
  · obtain ⟨eq,rfl⟩ := Prod.mk.inj (Except.ok.inj tail)
    exact ⟨h,eq ▸ good⟩

theorem returning {nr raw answers cpu r} {body : RawArguments → SysM (BitVec 64)}
    (which : catalog.lookup nr = some (Handler.returning body))
    (keep : ∀ {v last}, (body raw).run {kernel := k,answers,cpu} = .ok (v,last) →
      Held tid source base last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    Held tid source base r.kernel ∧ NoRestore r.outcome := by
  apply dispatch which _ ran
  intro last out hit
  obtain ⟨_,inner,good⟩ := Walk.returning_run hit
  exact ⟨keep inner,good⟩

/-! ## The engine's descriptors -/

/-- Descriptors 1 and 2, open for writing, write a pipe other than the input that has a reader;
descriptors 3 and 4 are regular files. -/
structure Fds (source : PipeId) (k : KernelData) : Prop where
  out : ∀ {table : FileTable}, k.currentFileTable? = some table → ∀ {fd slot f},
    table.descriptors.get? fd = some slot → k.openFiles.openFiles.get? slot.openFileId = some f →
    fd ∈ ([1,2] : List Nat) → f.Writable → ∃ p, f.target = .pipe p ∧ p ≠ source ∧ k.pipeHasReader p = true
  regular : ∀ {table : FileTable}, k.currentFileTable? = some table → ∀ {fd slot f},
    table.descriptors.get? fd = some slot → k.openFiles.openFiles.get? slot.openFileId = some f →
    fd ∈ ([3,4] : List Nat) → ∃ i, f.target = .file i

theorem Fds.ofSite {s : KernelState} {t e} (site : FileCallSite s tid t e source) : Fds source s.external := by
  have seen {table : FileTable} {fd slot f} (tableAt : s.external.currentFileTable? = some table)
      (desc : table.descriptors.get? fd = some slot)
      (found : s.external.openFiles.openFiles.get? slot.openFileId = some f) :
      descriptorFile? s tid fd = some f := by
    have tab : s.external.fileTable? t.fileTable = some table := by
      simpa only [KernelData.currentFileTable?,KernelData.currentTask?,site.pending.current,
        site.pending.found,Option.bind_some] using tableAt
    simp only [descriptorFile?,Option.bind_eq_bind,site.pending.found,tab,desc,found,Option.bind_some]
  constructor
  · intro table tableAt fd slot f desc found mem writable
    exact site.out _ mem _ (seen tableAt desc found) writable
  · intro table tableAt fd slot f desc found mem
    exact site.regular _ mem _ (seen tableAt desc found)

theorem Fds.grown (h : Fds source k) (g : KernelFrame.Grows k u) : Fds source u := by
  apply g.induct_state (A := Fds source) h
  intro v id a n reg _ prev
  unfold StackGrowth.grow
  split <;> exact ⟨prev.out,prev.regular⟩

/-! ## The walk -/

abbrev Keeps (tid : Tid) (source : PipeId) (base : KernelData) {α : Type} (op : SysM α) :=
  Files.WriteActions.KernelKeeps (Held tid source base) op

private theorem offsetAfter {id file} (h : Held tid source base k)
    (found : k.openFiles.openFiles.get? id = some file) (m : Procs.MemoryFrame k u) (n : Nat) :
    Held tid source base (u.setOpenFileOffset id file n) := by
  apply (h.memory m).offset _ n
  cases m; exact found

private theorem blockHeld (w : Wait) : Keeps tid source base (Syscalls.block w) := by
  intro c after val h ran
  obtain ⟨_,id,t,e,_,found,_,eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  exact h.setTask found _ rfl rfl rfl

private theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, Keeps tid source base (f x a)) : Keeps tid source base (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _

private theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, Keeps tid source base (f i a)) : Keeps tid source base (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop _ z f each

local macro "file_step" : tactic => `(tactic| (try dsimp only) <;> first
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

private theorem map {α β} (f : α → β) {a : SysM α} (kept : Keeps tid source base a) :
    Keeps tid source base (f <$> a) := by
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
    Keeps tid source base (gapOnDeviceNodeOrDevtmpfsFile call metadata) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
  repeat' file_step

/-- The `O_DIRECT` gap check (lean-x86) only reads the description. -/
private theorem directGap {kernel : KernelData} {table : FileTable} (call : String)
    (file : FileContext kernel table) : Keeps tid source base (gapOnDirectTransfer call file) := by
  unfold gapOnDirectTransfer
  repeat' file_step

private theorem iovecsAccess (a : AddressSpace.Access) (buffers : List Iovec) (count : Nat) :
    Keeps tid source base (checkIovecsAccess a buffers count) := by
  induction buffers generalizing count with
  | nil => exact Files.WriteActions.KernelKeeps.ret _
  | cons buffer rest ih =>
    cases count with
    | zero => exact Files.WriteActions.KernelKeeps.ret _
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply Procs.action_read (Reads.access ..) | with_reducible apply ih | file_step

private theorem readvChoice {table : FileTable} (context : Readv.Context k table)
    (regular : Option (ReadIovecRegularContext k context.toTransfer)) :
    Keeps tid source base (Readv.Choice.read k context regular) := by
  unfold Readv.Choice.read
  repeat' file_step

private theorem readvEffect {table : FileTable} (s : Held tid source base k)
    (context : Readv.Context k table) (choice : Readv.Choice k context) :
    Keeps tid source base (Readv.effect k context choice) := by
  unfold Readv.effect
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact offsetAfter s context.openFilePresent (Procs.MemoryFrame.iovecs (by assumption)) _)
    | (apply Files.WriteActions.KernelKeeps.effect; exact s.memory (Procs.MemoryFrame.iovecs (by assumption)))
    | file_step

private theorem readvFile {table : FileTable} (s : Held tid source base k)
    (d : DescriptorContext k table) (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) :
    Keeps tid source base (Readv.executeFile d space vector count) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first
    | with_reducible apply readvEffect s
    | with_reducible apply Procs.action_read (Reads.importIovecs ..)
    | with_reducible apply deviceGap
    | with_reducible apply directGap
    | with_reducible apply iovecsAccess
    | with_reducible apply readvChoice
    | file_step

private theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) (other : id ≠ source) : Keeps tid source base
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  rintro _ _ _ h ⟨⟩
  exact h.setPipe p other

private theorem notifyReaders (id : PipeId) : Keeps tid source base
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  rintro _ _ _ h ⟨⟩
  exact h.epolls _

private theorem notifyWriters (id : PipeId) : Keeps tid source base
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  rintro _ _ _ h ⟨⟩
  exact h.epolls _

private theorem notifyAfter (id : PipeId) (first : Bool) : Keeps tid source base
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | with_reducible apply notifyReaders | with_reducible apply notifyWriters | file_step

private theorem readBuffers (buffers : List UserBuffer) (n : Nat) (fault : Option Nat) :
    Keeps tid source base (LinuxUser.Syscalls.Files.readBuffers buffers n fault) := by
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first | with_reducible apply Procs.action_read (Reads.access ..) | with_reducible exact Procs.action_read Reads.space | file_step

private theorem pipeReadState (id : PipeId) : Reads
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

private theorem discardAnswer : Keeps tid source base (discard readAnswer) := by
  rintro ⟨k,ans,events,failed,cpu⟩ _ _ h ran
  cases ans <;> cases ran; exact h

private theorem peeked (count : Nat) : Keeps tid source base (peekAnswers count) := by
  unfold peekAnswers
  repeat' file_step

/-- The write pass's failure choice (lean-x86): the reply's chunk and errno, read ahead. -/
private theorem writeChoice (chunks : Nat) : Keeps tid source base (Pipe.WriteChoice.read chunks) := by
  unfold Pipe.WriteChoice.read
  repeat' first | with_reducible exact peeked _ | with_reducible exact discardAnswer | file_step

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
/-- A write pass on a pipe with a reader: no `SIGPIPE`, and the pipe is not the input. -/
private theorem writePass (file opened) {id : PipeId} (bs n written first) (other : id ≠ source)
    {c last : Context} {out} (h : Held tid source base c.kernel) (reader : c.kernel.pipeHasReader id = true)
    (ran : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id bs n written first).run c = .ok (out,last)) : Held tid source base last.kernel := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass)) at $(Lean.mkIdent `ran):ident))
  obtain ⟨pipe,mid,got,rest⟩ := run_bind_ok ran
  have same := pipeReadState id got
  have start : Held tid source base mid.kernel := same ▸ h
  have tail := Transfers.run_get_bind rest
  change (ite ((!mid.kernel.pipeHasReader id) = true) _ _ : SysM Outcome).run mid = .ok (out,last) at tail
  have present : ¬ (!mid.kernel.pipeHasReader id) = true := by rw [same,reader]; decide
  rw [ite_eq_right present] at tail
  apply (show Keeps tid source base _ from ?_) start tail
  repeat' first
    | with_reducible apply readBuffers
    | with_reducible exact setPipe _ _ other
    | with_reducible apply notifyAfter
    | with_reducible apply notifyReaders
    | with_reducible apply blockHeld
    | with_reducible exact discardAnswer
    | with_reducible apply writeChoice
    | file_step

private theorem writeScalar (file opened) {id : PipeId} (buf n) (other : id ≠ source)
    {c last : Context} {out} (h : Held tid source base c.kernel) (reader : c.kernel.pipeHasReader id = true)
    (ran : (Pipe.write file opened id buf n).run c = .ok (out,last)) :
    Held tid source base last.kernel ∧ NoRestore out := by
  unfold Pipe.write at ran
  dsimp +zetaHave only at ran
  split at ran
  · cases ran; exact ⟨h,fun _ _ => nofun,fun _ _ => nofun⟩
  · exact ⟨writePass _ _ _ _ _ _ other h reader ran,
      (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloWrite
        ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.writeOutcome) _ _ _ _ _ _ _ ran⟩

private theorem writeVector (file opened) {id : PipeId} (buf n) (other : id ≠ source)
    {c last : Context} {out} (h : Held tid source base c.kernel) (reader : c.kernel.pipeHasReader id = true)
    (ran : (Pipe.vector file opened id buf n true).run c = .ok (out,last)) :
    Held tid source base last.kernel ∧ NoRestore out := by
  unfold Pipe.vector at ran
  obtain ⟨v,mid,got,rest⟩ := run_bind_ok ran
  have same := Reads.importIovecs _ _ got
  have after : Held tid source base mid.kernel := same ▸ h
  cases v <;> dsimp only at rest
  · cases rest; exact ⟨after,fun _ _ => nofun,fun _ _ => nofun⟩
  · cases rest; exact ⟨after,fun _ _ => nofun,fun _ _ => nofun⟩
  · exact ⟨writePass _ _ _ _ _ _ other after (same ▸ reader) rest,
      (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloWrite
        ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.writeOutcome) _ _ _ _ _ _ _ rest⟩

private theorem front {ctx last : Context} {out : Outcome} {fd : Nat}
    {tail : (t : FileTable) → AddressSpace → Option (DescriptorContext ctx.kernel t) → SysM Outcome}
    (ran : (getFileTable >>= fun table => getAddressSpace >>= fun space =>
      descriptorContext? ctx.kernel table fd >>= fun d => tail table space d).run ctx = .ok (out,last)) :
    ∃ table space d mid, ctx.kernel.currentFileTable? = some table ∧ mid.kernel = ctx.kernel ∧
      (∀ x, d = some x → x.descriptor = fd) ∧ (tail table space d).run mid = .ok (out,last) := by
  obtain ⟨table,c1,tr,rest⟩ := run_bind_ok ran
  obtain ⟨rfl,found⟩ := Transfers.run_getFileTable tr
  obtain ⟨space,c2,sr,rest⟩ := run_bind_ok rest
  obtain ⟨d,mid,dr,after⟩ := run_bind_ok rest
  refine ⟨table,space,d,mid,found,(Walk.Reads.descriptor _ _ _ dr).trans (Walk.Reads.space sr),?_,after⟩
  rintro x rfl
  unfold descriptorContext? at dr
  split at dr
  · cases dr
  · split at dr
    · cases dr
    · cases dr; rfl

theorem writeBody (args : Write.Arguments) {ctx last : Context} {out}
    (h : Held tid source base ctx.kernel) (fds : Fds source ctx.kernel)
    (fd : args.descriptor.toNat ∈ ([1,2] : List Nat))
    (ran : (Write.execute args).run ctx = .ok (out,last)) : Held tid source base last.kernel ∧ NoRestore out := by
  unfold Write.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,number,ran⟩ := front ran
  cases d <;> dsimp only at ran
  · cases ran; exact ⟨same ▸ h,fun _ _ => nofun,fun _ _ => nofun⟩
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedWrite _ _ _ _ test).trans same
    have after : Held tid source base c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact ⟨after,fun _ _ => nofun,fun _ _ => nofun⟩
    · rename_i access
      obtain ⟨p,pipe,other,reader⟩ := fds.out found d.descriptorPresent d.openFilePresent
        (number d rfl ▸ fd) access.toWriteAccess.writable
      have reader' : c.kernel.pipeHasReader p = true := eq ▸ reader
      try simp only [pure_bind] at tail
      unfold FileOperations.write at tail
      split at tail <;> first
        | (rename_i id' target; rw [pipe] at target; cases target;
            exact writeScalar _ _ _ _ other after reader' tail)
        | (rename_i target; rw [pipe] at target; contradiction)

theorem writevBody (args : Writev.Arguments) {ctx last : Context} {out}
    (h : Held tid source base ctx.kernel) (fds : Fds source ctx.kernel)
    (fd : args.descriptor.toNat ∈ ([1,2] : List Nat))
    (ran : (Writev.execute args).run ctx = .ok (out,last)) : Held tid source base last.kernel ∧ NoRestore out := by
  unfold Writev.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,number,ran⟩ := front ran
  cases d <;> dsimp only at ran
  · cases ran; exact ⟨same ▸ h,fun _ _ => nofun,fun _ _ => nofun⟩
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedWriteVector _ _ test).trans same
    have after : Held tid source base c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact ⟨after,fun _ _ => nofun,fun _ _ => nofun⟩
    · rename_i access
      obtain ⟨p,pipe,other,reader⟩ := fds.out found d.descriptorPresent d.openFilePresent
        (number d rfl ▸ fd) access.writable
      have reader' : c.kernel.pipeHasReader p = true := eq ▸ reader
      try simp only [pure_bind] at tail
      unfold FileOperations.writev at tail
      split at tail <;> first
        | (rename_i id' target; rw [pipe] at target; cases target;
            exact writeVector _ _ _ _ other after reader' tail)
        | (rename_i target; rw [pipe] at target; contradiction)

theorem readvBody (args : Readv.Arguments) {ctx last : Context} {out}
    (h : Held tid source base ctx.kernel) (fds : Fds source ctx.kernel)
    (fd : args.descriptor.toNat ∈ ([3,4] : List Nat))
    (ran : (Readv.execute args).run ctx = .ok (out,last)) : Held tid source base last.kernel ∧ NoRestore out := by
  unfold Readv.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table,space,d,mid,found,same,number,ran⟩ := front ran
  cases d <;> dsimp only at ran
  · cases ran; exact ⟨same ▸ h,fun _ _ => nofun,fun _ _ => nofun⟩
  · rename_i d
    obtain ⟨checked,c,test,tail⟩ := run_bind_ok ran
    have eq : c.kernel = ctx.kernel := (Transfers.checkedReadVector _ _ test).trans same
    have after : Held tid source base c.kernel := eq ▸ h
    cases checked <;> dsimp only at tail
    · cases tail; exact ⟨after,fun _ _ => nofun,fun _ _ => nofun⟩
    · obtain ⟨i,file⟩ := fds.regular found d.descriptorPresent d.openFilePresent (number d rfl ▸ fd)
      unfold FileOperations.readv at tail
      split at tail <;> first
        | exact ⟨map _ (readvFile h d _ _ _) after tail,
            (Transfers.Ends.returning (Transfers.readvFile (.refl _) d _ _ _) (eq ▸ Handled.refl _) tail).2⟩
        | (rename_i target; rw [file] at target; contradiction)
        | (rename_i id' target; rw [file] at target; contradiction)

/-! ## The engine's calls -/

theorem readvReply {raw ans cpu r} (h : Held tid source k k) (fds : Fds source k)
    (fd : (raw.arg1.setWidth 32).toNat ∈ ([3,4] : List Nat))
    (ran : Syscalls.execute k 19 raw ans cpu = .ok r) : Held tid source k r.kernel ∧ NoRestore r.outcome := by
  apply dispatch (handler := fun a => growingStacks (Readv.execute (.decode a))) rfl _ ran
  intro last out body
  apply KernelFrame.stack_retries (Q := fun o u => Held tid source k u ∧ NoRestore o) _ body
  intro c after val growth inner
  exact readvBody _ (h.grown growth) (fds.grown growth) fd inner

theorem writeReply {nr raw ans cpu r} (h : Held tid source k k) (fds : Fds source k)
    (fd : (raw.arg1.setWidth 32).toNat ∈ ([1,2] : List Nat)) (number : nr = 1 ∨ nr = 20)
    (ran : Syscalls.execute k nr raw ans cpu = .ok r) : Held tid source k r.kernel ∧ NoRestore r.outcome := by
  rcases number with rfl | rfl
  · apply dispatch (handler := fun a => growingStacks (Write.execute (.decode a))) rfl _ ran
    intro last out body
    apply KernelFrame.stack_retries (Q := fun o u => Held tid source k u ∧ NoRestore o) _ body
    intro c after val growth inner
    exact writeBody _ (h.grown growth) (fds.grown growth) fd inner
  · apply dispatch (handler := fun a => growingStacks (Writev.execute (.decode a))) rfl _ ran
    intro last out body
    apply KernelFrame.stack_retries (Q := fun o u => Held tid source k u ∧ NoRestore o) _ body
    intro c after val growth inner
    exact writevBody _ (h.grown growth) (fds.grown growth) fd inner

theorem basic {nr raw ans cpu r} (h : Held tid source base k)
    (number : nr = 8 ∨ nr = 9 ∨ nr = 10 ∨ nr = 11 ∨ nr = 12 ∨ nr = 218)
    (ran : Syscalls.execute k nr raw ans cpu = .ok r) : Held tid source base r.kernel ∧ NoRestore r.outcome := by
  rcases number with rfl | rfl | rfl | rfl | rfl | rfl
  · exact returning (body := fun a => LinuxUser.Syscalls.Files.Lseek.execute (.decode a)) rfl
      (fun inner => Procs.Seek.body_preserves (fun held hit n => held.offset hit n) _ h inner) ran
  · exact returning (body := fun a => Memory.Mmap.execute (.decode a)) rfl
      (fun inner => Procs.MmapCall.body_preserves Held.memory Held.sync _ h inner) ran
  · exact returning (body := fun a => Memory.Mprotect.execute (.decode a)) rfl
      (fun inner => Procs.protect_body_preserves Held.memory _ h inner) ran
  · exact returning (body := fun a => Memory.Munmap.execute (.decode a)) rfl
      (fun inner => Procs.unmap_body_preserves Held.memory _ h inner) ran
  · exact returning (body := fun a => Memory.Brk.execute (.decode a)) rfl
      (fun inner => Procs.break_body_preserves Held.memory _ h inner) ran
  · apply returning (body := fun a => SetTidAddress.execute a.arg1) rfl _ ran
    intro v last inner
    apply Procs.tid_address_preserves _ _ h inner
    intro ctx after val pre action
    obtain ⟨id,t,_,found,eq⟩ := run_modifyCurrentTask action
    rw [eq]
    exact pre.setTask found _ rfl rfl rfl

theorem ioctl {s : KernelState} {e t raw ans cpu r} (site : FileCallSite s tid t e source)
    (h : Held tid source s.external s.external)
    (ran : Syscalls.execute s.external 16 raw ans cpu = .ok r) :
    Held tid source s.external r.kernel ∧ NoRestore r.outcome := by
  have files : SoloFileRows tid s.external := by
    intro task table fd slot f found tab desc opened
    exact site.plain fd f (by simp only [descriptorFile?,Option.bind_eq_bind,found,tab,desc,opened,Option.bind_some])
  apply dispatch (handler := fun a => growingStacks (Ioctl.execute (.decode a))) rfl _ ran
  intro last out body
  apply KernelFrame.stack_retries (Q := fun o v => Held tid source s.external v ∧ NoRestore o) _ body
  intro c after val growth inner
  obtain ⟨eq,v,rfl⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloControl
    ProvableZdr.Gate.Proof.Extra.EngineReplay.soloIoctlBody) _ (growth.quiet.current.trans site.pending.current)
      (files.quiet growth.quiet) inner
  exact ⟨eq ▸ h.grown growth,fun _ _ => nofun,fun _ _ => nofun⟩

theorem arch {s : KernelState} {t e ans r} (site : FileCallSite s tid t e source)
    (h : Held tid source s.external s.external) (nr : Engine.syscallNumber e.context = 158)
    (ran : Syscalls.execute s.external (Engine.syscallNumber e.context) (Engine.syscallArguments e.context)
      ans (Engine.cpuInfo P) = .ok r) : Held tid source s.external r.kernel ∧ NoRestore r.outcome := by
  have number : (e.context.get .rax &&& 0xffffffff) = ArchPrctl.number := (VM.syscallNumber_eq _).symm.trans nr
  have option : (Engine.syscallArguments e.context).arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS := by
    have ok := site.call.args
    rw [nr] at ok
    have arg : (Engine.syscallArguments e.context).arg1 = Llama2c.ARCH_SET_FS := beq_iff_eq.mp ok
    rw [arg]; rfl
  have perform (call : StartupCall e) (frame : Held tid source s.external (call.kernel s.external tid t)) :
      Held tid source s.external r.kernel ∧ NoRestore r.outcome := by
    have eq := StartupCall.execute site.pending call ans
    rw [VM.syscallNumber_eq] at ran
    rw [eq] at ran
    split at ran <;> try contradiction
    cases ran
    exact ⟨frame,fun _ _ => nofun,fun _ _ => nofun⟩
  by_cases bound : (Engine.syscallArguments e.context).arg2.toNat < Memory.Range.taskSize
  · exact perform (.setFS number option bound) (h.setTask site.pending.found _ rfl rfl rfl)
  · exact perform (.refusedFS number option (Nat.le_of_not_lt bound)) h

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.FileFrame

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUserProofs.EngineProjection LinuxUserProofs.VM Walk

private theorem writeFd {nr : BitVec 64} {args : RawArguments}
    (ok : Llama2c.argsOk nr.toNat args = true) (number : nr = 1 ∨ nr = 20) :
    (args.arg1.setWidth 32).toNat ∈ ([1,2] : List Nat) := by
  have small (h : Llama2c.fdIn args.arg1 [1,2] = true) : (args.arg1.setWidth 32).toNat ∈ ([1,2] : List Nat) := by
    simp [Llama2c.fdIn] at h
    rcases h with h | h <;> rw [h] <;> decide
  rcases number with rfl | rfl
  · exact small ok
  · exact small (Bool.and_eq_true_iff.mp ok).1

private theorem readvFd {nr : BitVec 64} {args : RawArguments}
    (ok : Llama2c.argsOk nr.toNat args = true) (number : nr = 19)
    (nonzero : (args.arg1.setWidth 32).toNat ≠ 0) : (args.arg1.setWidth 32).toNat ∈ ([3,4] : List Nat) := by
  subst number
  have h := (Bool.and_eq_true_iff.mp ok).1
  simp [Llama2c.fdIn] at h
  rcases h with h | h | h <;> rw [h] at nonzero ⊢ <;> first | decide | exact (nonzero (by decide)).elim

/-- Per-kernel file-row frame: an accepted reply to a call other than a paired
one and `exit_group` keeps the engine's file rows. -/
theorem fileRowsFrame {k u : KernelState} {tid t e source answers events}
    (site : FileCallSite k tid t e source) (other : ¬ PairedFileCall e)
    (leave : (Engine.syscallNumber e.context).toNat ≠ Llama2c.SYS_exit_group)
    (step : Engine.step P k (.reply answers) = .next u events) : FileRows tid source k u := by
  let nr := Engine.syscallNumber e.context
  let args := Engine.syscallArguments e.context
  have entry : PendingEntry k tid t e :=
    ⟨site.pending.current,site.pending.found,site.pending.phase,site.pending.filters⟩
  obtain ⟨r,exec,_⟩ := entry.accepted step
  have ran : Syscalls.execute k.external nr args answers (Engine.cpuInfo P) = .ok r := by
    simpa only [nr,args,VM.syscallNumber_eq] using exec
  obtain ⟨ref,pending,task,saved⟩ := pendingSyscall?_of site.pending.current site.pending.found site.pending.phase
  have finish : Engine.completeSyscall P k tid r = .next u events := by
    simpa only [Engine.step,site.pending.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,
      ite_false,pending,Engine.replySyscall,Engine.seccompVerdict,task,site.pending.filters,saved,
      VM.syscallNumber_eq,exec] using step
  have h : FileFrame.Held tid source k.external k.external := FileFrame.Held.init site.pending
  have fds : FileFrame.Fds source k.external := FileFrame.Fds.ofSite site
  have ok : Llama2c.argsOk nr.toNat args = true := site.call.args
  suffices framed : FileFrame.Held tid source k.external r.kernel ∧ NoRestore r.outcome from
    (FileFrame.complete framed.1 framed.2 finish).toFileRows site.plain
  rcases (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloAdmitted
    ProvableZdr.Gate.Proof.Extra.EngineReplay.soloNumbers) ok with read | write | exit | opn | close | ioctl | arch | basic
  · rcases read with rd | rv
    · exact (other (.inl (congrArg BitVec.toNat rd))).elim
    · have fd := readvFd ok rv (fun zero => other (.inr (.inr (.inr ⟨congrArg BitVec.toNat rv,zero⟩))))
      exact FileFrame.readvReply h fds fd (rv ▸ ran)
  · exact FileFrame.writeReply h fds (writeFd ok write) write ran
  · exact (leave (congrArg BitVec.toNat exit)).elim
  · exact (other (.inr (.inl (congrArg BitVec.toNat opn)))).elim
  · exact (other (.inr (.inr (.inl (congrArg BitVec.toNat close))))).elim
  · exact FileFrame.ioctl site h (ioctl ▸ ran)
  · exact FileFrame.arch site h arch.1 ran
  · exact FileFrame.basic h basic ran

/-- The standalone half of the site, from the prefix theorem's descriptor census. -/
theorem soloFileSite {run : ChildRun} {loaded j s jt st e past}
    (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (history : AdmittedEdges loaded past s)
    (prior : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (reader : s.external.pipeHasReader soloPorts.sink = true) :
    FileCallSite s run.tid st e soloPorts.source := by
  have sink := soloSinkSite site safe history prior
  have cut := (extend_solo_prefix history prior []).1
  simp only [Ladder.trace,List.append_nil] at cut
  have opened := (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (past.map Edge.decision)).opened
  rw [cut] at opened
  refine ⟨sink.pending,sink.call,sink.plain,fun fd mem f seen writable => ?_,fun fd mem f seen => ?_⟩
  · rcases opened _ _ seen with ⟨zero,_⟩ | ⟨_,pipe⟩ | ⟨_,ro⟩
    · subst zero; simp at mem
    · exact ⟨_,pipe,by decide,reader⟩
    · rcases writable.2 with one | two <;> omega
  · rcases opened _ _ seen with ⟨zero,_⟩ | ⟨out,_⟩ | ⟨file | file,_⟩
    · subst zero; simp at mem
    · rcases out with rfl | rfl <;> simp at mem
    · exact ⟨_,file⟩
    · exact ⟨_,file⟩

/-- The joint half of the site: the machine invariant classifies the engine's descriptors, and
`ReplyFdTargets` names the pipe behind descriptors 1 and 2: the stdout pipe, which is not the
input and has a reader. -/
theorem jointFileSite {h j w i q run joint b req weights loaded s jt st e past}
    (inv : Invariant installed h j w) (src : SourceFacts h j) (rec : Recorded h i q run joint)
    (cur : Current h i q run.tid) (launch : runqLaunch gateElf b req weights run loaded)
    (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (history : AdmittedEdges loaded past s)
    (prior : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (reader : j.external.pipeHasReader run.sink = true) :
    FileCallSite j run.tid jt e run.source := by
  have sink := jointSinkSite inv src rec cur launch site safe history prior
  have other : run.tid ≠ pid1 := fun eq => (Nat.ne_of_gt launch.2.1.child.1) (congrArg Tid.val eq)
  have live : jt.exitWork = none := by simp [Task.exitWork,site.joint.phase]
  have image := currentImageFromSource (sourceImageFrameOf execPathSrc) inv src rec cur
    site.joint.found live
  have files := fun fd f => src.machine.childFds.engine run.tid fd f other image
  have cut := (extend_solo_prefix history prior []).1
  simp only [Ladder.trace,List.append_nil] at cut
  have opened := (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (past.map Edge.decision)).opened
  rw [cut] at opened
  refine ⟨sink.pending,sink.call,sink.plain,fun fd mem f seen writable => ?_,fun fd mem f seen => ?_⟩
  · have small : fd ∈ ([0,1,2,3,4] : List Nat) := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
      rcases mem with rfl | rfl <;> decide
    have paired := site.targets fd small
    rw [seen,Option.map_some] at paired
    obtain ⟨sf,solo,target⟩ := Option.map_eq_some_iff.mp paired.symm
    have pipeAt : ∃ p, f.target = .pipe p := by
      rcases files fd f seen with (⟨zero,_,_⟩ | ⟨_,_,pp⟩) | ⟨big,_,_⟩
      · subst zero; simp at mem
      · exact pp
      · simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
        rcases mem with rfl | rfl <;> exact absurd big (by decide)
    obtain ⟨p,pp⟩ := pipeAt
    rcases opened _ _ solo with ⟨zero,_⟩ | ⟨_,pipe⟩ | ⟨file | file,_⟩
    · subst zero; simp at mem
    · rw [pipe] at target
      have ns : soloPorts.sink ≠ soloPorts.source := by decide
      have out : f.target = .pipe run.sink := by rw [← target]; simp [jointTarget,ns]
      exact ⟨run.sink,out,Ne.symm (sourceNeSink launch rec.started),reader⟩
    · rw [file,pp] at target; simp [jointTarget] at target
    · rw [file,pp] at target; simp [jointTarget] at target
  · rcases files fd f seen with (⟨zero,_,_⟩ | ⟨out,_,_⟩) | ⟨_,file | file,_⟩
    · subst zero; simp at mem
    · rcases out with rfl | rfl <;> simp at mem
    · exact ⟨_,file⟩
    · exact ⟨_,file⟩

/-- **`ReplyFilesSrc`** from the recorded site (H0) and the paired calls. -/
theorem replyFilesOfPaired (safe : Llama2c.PrefixConfined engineElf) (h0 : RecordedSiteSrc)
    (paired : ReplyFilesPairedSrc) : ReplyFilesSrc := by
  intro h j w answers finish events i q run joint b req weights loaded past s t saved next
    inv src rec cur launch pre source current found phase leave alive step solo t' row live'
  by_cases pc : PairedFileCall saved
  · exact paired inv src rec cur launch pre source current found phase pc alive step solo t' row live'
  obtain ⟨st,site⟩ := h0 ⟨h,w,i,q,joint,b,req,weights,past,inv,src,rec,cur,launch,pre,source⟩
    current found phase
  have live : t.exitWork = none := by simp [Task.exitWork,phase]
  have pair := source.files t found live
  obtain ⟨_,_,_,_,_,_,jr,sr⟩ := source.output t found live
  have prefixSafe := safe _ _ _ _ _ _ _ _ launch.2.1
  have prior := source.live t found live
  have J := fileRowsFrame
    (jointFileSite inv src rec cur launch site prefixSafe pre.history.admitted prior jr) pc leave step
  have S := fileRowsFrame (soloFileSite site prefixSafe pre.history.admitted prior sr) pc leave solo
  exact FilePair.solo (FilePair.joint pair J) S

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
