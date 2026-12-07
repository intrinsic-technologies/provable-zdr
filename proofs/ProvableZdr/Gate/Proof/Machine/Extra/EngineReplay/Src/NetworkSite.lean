import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkMemory
import ProvableZdr.Gate.TraceProofs.RegularClose
import ProvableZdr.Gate.TraceProofs.MissingDescriptor

/-! Shared tools for the I/O cases of the network premise (N1). A network step keeps every
open description that is not an epoll, every absent description and the caller's tables. A
descriptor without a context (no entry, or an entry naming an absent description) gives the same
EBADF on both sides. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM

/-- A network step keeps an open description whose target is not an epoll. -/
theorem network_file_kept {s u : KernelState} {id event log}
    (step : Engine.step P s (.network id event) = .next u log) {fid : OpenFileId} {f : OpenFile}
    (found : s.external.openFiles.openFiles.get? fid = some f) (notEpoll : ∀ st, f.target ≠ .epoll st) :
    u.external.openFiles.openFiles.get? fid = some f := by
  have same := congrArg (fun v : EngineSocketView => v.file fid) (network_view step)
  let frame (x : OpenFile) : OpenFile := match x.target.testEpoll with
    | .is _ => {x with target := .epoll {}}
    | .isNot | .unknown => x
  change (u.external.openFiles.openFiles.get? fid).map frame =
    (s.external.openFiles.openFiles.get? fid).map frame at same
  have keep : frame f = f := by
    rcases f with ⟨target, offset, status⟩
    cases target <;> first | rfl | exact (notEpoll _ rfl).elim
  rw [found, Option.map_some, keep] at same
  cases hu : u.external.openFiles.openFiles.get? fid with
  | none => rw [hu] at same; contradiction
  | some g =>
    rw [hu, Option.map_some] at same
    have eq := Option.some.inj same
    rcases g with ⟨target, offset, status⟩
    cases target <;> simp only [frame, OpenTarget.testEpoll] at eq <;>
      first
      | exact congrArg some eq
      | exact (notEpoll _ (congrArg OpenFile.target eq).symm).elim

/-- A network step creates no open description. -/
theorem network_file_absent {s u : KernelState} {id event log}
    (step : Engine.step P s (.network id event) = .next u log) {fid : OpenFileId}
    (absent : s.external.openFiles.openFiles.get? fid = none) :
    u.external.openFiles.openFiles.get? fid = none := by
  have same := congrArg (fun v : EngineSocketView => (v.file fid).isSome) (network_view step)
  change ((u.external.openFiles.openFiles.get? fid).map _).isSome =
    ((s.external.openFiles.openFiles.get? fid).map _).isSome at same
  rw [absent] at same
  cases hu : u.external.openFiles.openFiles.get? fid with
  | none => rfl
  | some g => rw [hu] at same; contradiction

/-- What the I/O cases use from one network step at the pending engine call. -/
structure NetworkSite (s u : KernelState) (tid : Tid) (t : Task) (e : SyscallEntry) : Prop where
  before : StartupCall.Pending s tid t e
  after : StartupCall.Pending u tid t e
  view : engineSocketView u = engineSocketView s
  tables : u.external.fileTables = s.external.fileTables
  files : u.external.currentFileTable? = s.external.currentFileTable?
  space : u.external.currentSpace? = s.external.currentSpace?
  kept : ∀ {fid f}, s.external.openFiles.openFiles.get? fid = some f → (∀ st, f.target ≠ .epoll st) →
    u.external.openFiles.openFiles.get? fid = some f
  absent : ∀ {fid}, s.external.openFiles.openFiles.get? fid = none →
    u.external.openFiles.openFiles.get? fid = none

theorem networkSite {h s u tid t e id event log} (src : SourceFacts h s)
    (engine : EngineAt s tid) (selected : s.external.current = some tid)
    (row : s.external.task? tid = some t) (phase : t.phase = .syscall e)
    (quiet : t.signalPending = false) (step : Engine.step P s (.network id event) = .next u log) :
    NetworkSite s u tid t e := by
  obtain ⟨before,after,_⟩ := networkVmSites src engine selected row phase quiet step
  obtain ⟨tasks,spaces,_,current,tables,_⟩ := network_child_tables step
  refine ⟨before,after,network_view step,tables,?_,?_,fun found notEpoll => network_file_kept step found notEpoll,
    fun absent => network_file_absent step absent⟩
  all_goals
    have rows : u.external.task? = s.external.task? := funext fun id => by simp only [KernelData.task?,tasks]
  · have tbls : u.external.fileTable? = s.external.fileTable? :=
      funext fun id => by simp only [KernelData.fileTable?,tables]
    simp only [KernelData.currentFileTable?,KernelData.currentTask?,current,rows,tbls]
  · have sps : u.external.space? = s.external.space? := funext fun id => by simp only [KernelData.space?,spaces]
    simp only [KernelData.currentSpace?,KernelData.currentTask?,current,rows,sps]

/-- The fd's table slot is free, or names an absent description. -/
def NoContext (k : KernelData) (table : FileTable) (fd : Nat) : Prop :=
  ∀ entry, table.descriptors.get? fd = some entry → k.openFiles.openFiles.get? entry.openFileId = none

theorem noContext_run {k : KernelData} {table : FileTable} {fd : Nat} (none : NoContext k table fd)
    (ctx : Context) : (descriptorContext? k table fd).run ctx = pure (Option.none, ctx) := by
  cases slot : table.descriptors.get? fd with
  | none => exact descriptorContext_run_none k table fd ctx slot
  | some entry => exact descriptorContext_run_dangling k table fd entry ctx slot (none entry slot)

/-- `MissingDescriptor`, also for a dangling descriptor. -/
structure NoDescriptor (call : FileDescriptorCall) (k : KernelData) (raw : RawArguments) : Prop where
  absent : ∃ table, k.currentFileTable? = some table ∧ NoContext k table (raw.arg1.setWidth 32).toNat
  mapped : call = .read ∨ call = .readv → k.currentSpace?.isSome = true

private def callBody (call : FileDescriptorCall) (raw : RawArguments) : SysM Outcome :=
  match call with
  | .read => growingStacks (Read.execute (Read.Arguments.decode raw))
  | .readv => growingStacks (Readv.execute (Readv.Arguments.decode raw))
  | .seek => Outcome.returns <$> Lseek.execute (Lseek.Arguments.decode raw)
  | .close => Outcome.returns <$> Close.execute (Close.Arguments.decode raw)

/-- `missing_descriptor_execute` for a free or dangling descriptor. -/
theorem no_descriptor_execute {k raw} (call : FileDescriptorCall) (missing : NoDescriptor call k raw)
    (noKvm : NoKvm k) (cpu : CpuInfo) (answers : List Answer) :
    Syscalls.execute k call.number raw answers cpu =
      if answers = [] then .ok ⟨.returns Errno.EBADF.result,k,[]⟩ else .error (.input .extra) := by
  obtain ⟨table,files,empty⟩ := missing.absent
  let ctx : Context := ⟨k,answers,[],none,cpu⟩
  have body : (callBody call raw).run ctx = .ok (.returns Errno.EBADF.result,ctx) := by
    cases call with
    | close | seek =>
      simp only [callBody,ctx,Close.execute,Close.Arguments.decode,Lseek.execute,Lseek.Arguments.decode,
        getFileTable,StateT.run_map,StateT.run_bind,StateT.run_get,pure_bind,files,StateT.run_pure,
        noContext_run empty] <;> rfl
    | read =>
      obtain ⟨space,selected⟩ := Option.isSome_iff_exists.mp (missing.mapped (.inl rfl))
      have ran : (Read.execute (Read.Arguments.decode raw)).run {ctx with failedGrowths := some []} =
          .ok (.returns Errno.EBADF.result,{ctx with failedGrowths := some []}) := by
        simp only [ctx,Read.execute,Read.Arguments.decode,getFileTable,getAddressSpace,StateT.run_bind,
          StateT.run_get,pure_bind,files,selected,StateT.run_pure,noContext_run empty]
        rfl
      exact growingStacks_run_ok _ ctx _ _ ran
    | readv =>
      obtain ⟨space,selected⟩ := Option.isSome_iff_exists.mp (missing.mapped (.inr rfl))
      have ran : (Readv.execute (Readv.Arguments.decode raw)).run {ctx with failedGrowths := some []} =
          .ok (.returns Errno.EBADF.result,{ctx with failedGrowths := some []}) := by
        simp only [ctx,Readv.execute,Readv.Arguments.decode,getFileTable,getAddressSpace,StateT.run_bind,
          StateT.run_get,pure_bind,files,selected,StateT.run_pure,noContext_run empty]
        rfl
      exact growingStacks_run_ok _ ctx _ _ ran
  have wraps : Syscalls.execute k call.number raw answers cpu =
      runOutcome k answers (withDriverReleaseOnReturn (callBody call raw)) cpu := by cases call <;> rfl
  have present : k.currentTask?.isSome = true := by
    cases lookup : k.currentTask? with
    | none => simp [KernelData.currentFileTable?,lookup] at files
    | some _ => rfl
  exact wraps.trans (runOutcome_release_rest k k answers answers _ _ body noKvm.allKvmReferenced present)

/-- A reply accepted after the network step on a descriptor without a context is the empty
packet, which the source machine accepts with the same EBADF. -/
theorem no_descriptor_reply {s u : KernelState} {tid t e answers next events}
    (before : StartupCall.Pending s tid t e) (after : StartupCall.Pending u tid t e)
    (call : FileDescriptorCall) (number : e.context.get .rax &&& 0xffffffff = call.number)
    (atU : NoDescriptor call u.external (Engine.syscallArguments e.context))
    (atS : NoDescriptor call s.external (Engine.syscallArguments e.context))
    (reply : Engine.step P u (.reply answers) = .next next events) :
    ∃ old es, Engine.step P s (.reply answers) = .next old es := by
  let entry : PendingEntry u tid t e := ⟨after.current,after.found,after.phase,after.filters⟩
  obtain ⟨r,raw,_⟩ := entry.accepted reply
  rw [number,no_descriptor_execute call atU after.kvm] at raw
  by_cases empty : answers = []
  · exact ⟨_,_,engine_reply_returns _ _ _ _ _ _ _ _ _ before.current before.found before.phase before.filters
      (by rw [number,no_descriptor_execute call atS before.kvm,ite_eq_left empty]) rfl (by decide)
      before.current before.found before.phase before.quiet before.refresh (areasKept_of_memory rfl rfl)⟩
  · rw [ite_eq_right empty] at raw
    contradiction

/-- Split a resolved descriptor into its task, table, entry and description. -/
theorem descriptorFile?_some {s : KernelState} {tid : Tid} {fd : Nat} {f : OpenFile}
    (found : descriptorFile? s tid fd = some f) :
    ∃ task table entry, s.external.task? tid = some task ∧ s.external.fileTable? task.fileTable = some table ∧
      table.descriptors.get? fd = some entry ∧ s.external.openFiles.openFiles.get? entry.openFileId = some f := by
  simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at found
  obtain ⟨task,row,table,tbl,entry,slot,opened⟩ := found
  exact ⟨task,table,entry,row,tbl,slot,opened⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
