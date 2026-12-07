import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Census.Prov.WrapperHistory
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Proof.Machine.ChildOpen
import ProvableZdr.Gate.Proof.Machine.ProcessExitNotify
import ProvableZdr.Gate.Proof.Files.RefResumeStep
import ProvableZdr.Gate.Proof.Files.MetadataSyscalls
import ProvableZdr.Gate.Proof.Files.MetadataOpen
import ProvableZdr.Gate.Proof.Files.OpenMetadata
import ProvableZdr.Gate.Proof.Files.CreateReply
import ProvableZdr.Gate.Proof.Files.ExecReturn
import ProvableZdr.Gate.Proof.Files.BlockedReply
import ProvableZdr.Gate.Proof.Files.ChildLimit
import ProvableZdr.Gate.Proof.Files.CloseHistory
import ProvableZdr.Gate.Proof.Files.Random
import ProvableZdr.Gate.Proof.Files.OutsideTask
import ProvableZdr.Gate.Proof.Files.Schedule
import ProvableZdr.Gate.TraceProofs.GeneratedPlatformFrame
import ProvableZdr.Gate.Proof.Files.RefSyscalls
import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Proof.CrossTaskReplyCatalog
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # The model inode's allocator across one accepted edge

`ofRemainingFrames` proves `Extra.ModelFilesEdge` for every
accepted decision from two obligations about the operation taking place now: the 22 raw reply
handlers without a file frame here (`fixed_files_handler`) and the admitted wait retries
(`fixed_files_resume`) keep the file cursor and bound every file reference in the result by the
source cursor (`FixedFiles`).
-/

namespace ProvableZdr.Gate.Proof.ModelFiles
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files

private theorem ofCopy {a b : KernelData} (copy : Files.CopyFrame a b) :
    Extra.ModelFilesEdge a b := by
  constructor
  · rw [copy.filesystem]
    exact copy.refs
  · rw [copy.filesystem]
    exact .refl _
  · exact .inl (congrArg FileSystem.nextFile copy.filesystem)

theorem run {s u : KernelState} {i es} (mi : MachineInv s)
    (step : Engine.step P s (.run i) = .next u es) : Extra.ModelFilesEdge s.external u.external :=
  ofCopy (Files.run_default_frame FrameProofs.generatedPlatformFrame mi.pid1.pid1Process
    mi.defaultActions step)

theorem schedule {s u : KernelState} {tid es} (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    Extra.ModelFilesEdge s.external u.external :=
  ofCopy (Files.schedule_default_frame (.of_process mi.pid1.pid1Process mi.defaultActions) step)

theorem network {s u : KernelState} {sock event es} (mi : MachineInv s)
    (step : Engine.step P s (.network sock event) = .next u es) :
    Extra.ModelFilesEdge s.external u.external := by
  have same : u.external.fileSystem = s.external.fileSystem :=
    congrArg (a₁ := (EngineProjection.engineSocketView u).machine)
      (a₂ := (EngineProjection.engineSocketView s).machine) (fun z : KernelState => z.external.fileSystem)
      (congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step))
  exact ⟨fun old => same ▸ Files.network_references old mi.sockets step,
    same ▸ Files.ModelMetadataStep.refl _, .inl (congrArg FileSystem.nextFile same)⟩

/-- Any successful or failed open without O_CREAT keeps the allocator, including a
truncation that takes effect before returning an error. -/
private theorem noCreateCursor {k rs} {req : Open.Request} (noCreate : req.creates = false)
    (choice : Open.Choice k rs req) :
    (Open.effect k rs req choice).kernel.fileSystem.nextFile = k.fileSystem.nextFile := by
  have notCreatable {path parent name md}
      (lookup : Open.lookup k rs req path = .creatable parent name md) : False := by
    unfold Open.lookup at lookup
    split at lookup <;> try cases lookup
    split at lookup <;> try cases lookup
    split at lookup <;> try cases lookup
    · repeat' split at lookup <;> try cases lookup
    · simp [noCreate] at lookup
  have truncContents (file size : Nat) :
      (k.truncateFileContents file size).fileSystem.nextFile = k.fileSystem.nextFile :=
    congrArg Prod.fst ((privconst% ProvableZdr.Gate.Proof.Files.OpenMetadata
      ProvableZdr.Gate.Proof.Files.contents) k file size)
  cases choice with
  | openedExisting _ _ _ file md _ _ target next got =>
    have kept := Files.open_target_kernel got
    subst next
    change ((privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.truncateOnOpen)
      k rs file md req).fileSystem.nextFile = _
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    split
    · unfold KernelData.truncateFile
      split <;> first | rfl | exact truncContents _ _
    · rfl
  | created _ _ _ _ _ _ hit _ _ => exact (notCreatable hit).elim
  | failed _ why =>
    cases why <;> try rfl
    case createdAfterLookup => exact (notCreatable ‹Open.lookup _ _ _ _ = .creatable _ _ _›).elim
    case truncation stage => cases stage <;> first | rfl | exact truncContents _ _

private theorem dispatchNoCreate {k raw answers cpu r}
    (noCreate : (Open.Arguments.decode raw).toRequest.creates = false)
    (ran : Syscalls.execute k 2 raw answers cpu = .ok r) :
    r.kernel.fileSystem.nextFile = k.fileSystem.nextFile := by
  obtain ⟨inner, rs, choice, before, after⟩ := Files.open_dispatch_effect ran
  rw [after, ← before]
  exact noCreateCursor noCreate choice

/-- The measured creating open only links an inode after a negative lookup for /m.
Both a successful open and an error after linking use the source cursor. -/
private theorem createCursor {h s w u es answers c}
    (inv : Invariant installed h s w) (cursor : Extra.ModelCursor s)
    (observed : (Edge.mk s (.reply answers) u es).call = some c) (parent : c.tid = pid1)
    (ptr : c.args.arg1 = 0x4070ef) (flags : c.args.arg2 = 0x800c1) (mode : c.args.arg3 = 0o444)
    {r : Syscalls.Result} (ran : Syscalls.execute s.external 2 c.args answers (Engine.cpuInfo P) = .ok r) :
    r.kernel.fileSystem.nextFile = s.external.fileSystem.nextFile ∨
      s.external.fileSystem.nextFile = 7 ∧ r.kernel.fileSystem.nextFile = 8 := by
  have layout := inv.endpoint.refined.machine.images
  obtain ⟨_, _, _, sp, _, vm, _⟩ := layout.source
  obtain ⟨t, task, _⟩ := inv.endpoint.pid1Process.task
  have current : s.external.current = some pid1 := (Files.actor_of_call observed).trans (congrArg some parent)
  have active : s.external.currentTask? = some t := by simp [KernelData.currentTask?, current, task]
  obtain ⟨rs, choice, space, _, _, kernel, _⟩ := Files.create_dispatch layout inv.endpoint.noKvm
    active (layout.taskSpace t task) vm ptr flags mode ran
  rw [kernel]
  rcases (Files.create_choice_files s.external rs choice).2 with kept | allocated
  · exact .inl (congrArg FileSystem.nextFile kept)
  obtain ⟨path, dir, name, parentMd, _, prepared, lookup, _, md, _, _, _, _, changed⟩ := allocated
  rw [Files.create_prepare_model layout (space ▸ vm)] at prepared
  cases prepared
  have root := Files.root_metadata_history inv.reached (fun e mem => (inv.edges e mem).files)
  have absent := (Files.create_lookup_any_credentials
    (Files.shape_before_pid1_call inv observed parent) root lookup).2.2.2
  refine .inr ⟨cursor.absent absent, ?_⟩
  rw [changed, cursor.fresh absent]
  rfl

open Census.Prov in
private theorem creatorAtIssue {pre s w} (inv : Invariant installed pre s w)
    (past : CallSetup.PriorTransfers pre) (machines : ∀ e ∈ pre, MachineInv e.before)
    (sel : Control.selected s) (row : (s.RIP.toNat, 2) ∈ Coverage.syscallRows)
    (creates : (Open.Arguments.mk 0 (s.regValue .rsi) 0).toRequest.creates = true) :
    s.regValue .rdi = 0x4070ef ∧ s.regValue .rsi = 0x800c1 ∧ s.regValue .rdx = 0o444 := by
  have sites : ∀ p ∈ Coverage.syscallRows, p.2 = 2 →
      p.1 = 0x400386 ∨ p.1 = 0x4003a6 ∨ p.1 = 0x4003c6 ∨ p.1 = 0x4003e6 := by decide +kernel
  rcases sites _ row rfl with pc | pc | pc | pc
  · obtain ⟨_, _, _, _, regs⟩ := registersAtIssue (b := (0x400386, Wrappers.pre400386))
      (by decide +kernel) inv past machines sel pc
    rw [show s.regValue .rsi = 0x80000 from regs .rsi] at creates
    contradiction
  · obtain ⟨_, _, _, _, regs⟩ := registersAtIssue (b := (0x4003a6, Wrappers.pre4003a6))
      (by decide +kernel) inv past machines sel pc
    rw [show s.regValue .rsi = 0x80002 from regs .rsi] at creates
    contradiction
  · obtain ⟨_, _, _, _, regs⟩ := registersAtIssue (b := (0x4003c6, Wrappers.pre4003c6))
      (by decide +kernel) inv past machines sel pc
    exact ⟨regs .rdi, regs .rsi, regs .rdx⟩
  · obtain ⟨_, _, _, _, regs⟩ := registersAtIssue (b := (0x4003e6, Wrappers.pre4003e6))
      (by decide +kernel) inv past machines sel pc
    rw [show s.regValue .rsi = 0x80201 from regs .rsi] at creates
    contradiction

/-- The creating flag on a pending PID-1 open identifies the measured /m wrapper. Its
three arguments come from the archived issuing state, including when another task ran. -/
private theorem pendingCreator {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1)
    (nr : (Engine.syscallNumber call.entry.context).toNat = 2)
    (creates : (Open.Arguments.decode (Engine.syscallArguments call.entry.context)).toRequest.creates = true) :
    let a := Engine.syscallArguments call.entry.context
    a.arg1 = 0x4070ef ∧ a.arg2 = 0x800c1 ∧ a.arg3 = 0o444 := by
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
  obtain ⟨pre, issue, delay, interval⟩ := Contracts.Reply.entry_interval inv.reached
    (entry := call.entry) ⟨_, found, .inl phase⟩
  obtain ⟨prior, snapshot⟩ := inv.prefix pre.length issue (by simp [interval.split])
  have source : Invariant installed pre issue.before prior := by simpa [interval.split] using snapshot
  have held := (src.past interval.split).1
  obtain ⟨pc, recorded, ret⟩ := interval.issuedSaved source held.1
  obtain ⟨i, run, selected, rip⟩ := CallSetup.parentInstruction_source recorded
  obtain ⟨savedPC, _, ret', row, _⟩ :=
    Coverage.pid1SiteNumbers_of_ctx src.machine.pid1Ctx _ _ found phase 2 nr
  have samePC : pc = savedPC := by
    have same := ret.symm.trans ret'
    exact (BitVec.add_left_inj 2).mp same
  rw [← samePC, ← rip] at row
  have issued : Pid1Phase.Issued issue.before call.entry := by
    rcases Census.pid1_run_row_or_syscall source selected (run ▸ interval.step) with ordinary |
      ⟨t, entry, hit, issued, data⟩
    · obtain ⟨_, hit, saved⟩ := interval.after
      exact (interval.before ⟨_, ordinary.task ▸ hit, saved⟩).elim
    · obtain ⟨t', hit', after | ⟨_, after⟩⟩ := interval.after
      · cases Option.some.inj (hit'.symm.trans hit)
        cases Task.Phase.syscall.inj (after.symm.trans issued)
        exact data
      · cases Option.some.inj (hit'.symm.trans hit)
        rw [issued] at after
        contradiction
  dsimp only
  rw [issued.arguments] at creates ⊢
  exact creatorAtIssue source held.2.transfers
    (fun e mem => src.prefixMachine e (interval.split ▸ List.mem_append_left _ mem))
    selected row creates

private theorem observedDispatch {s u : KernelState} {answers es c} (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (obs : (Edge.mk s (.reply answers) u es).call = some c) :
    ∃ r, Syscalls.execute s.external (BitVec.ofNat 64 c.nr) c.args answers (Engine.cpuInfo P) = .ok r ∧
      Engine.completeSyscall P s c.tid r = .next u es := by
  apply Files.reply_dispatch_of_allow _ step obs rfl
  intro ref _
  unfold Engine.seccompVerdict
  rw [mi.seccomp _ ref.task (Option.get_mem ref.present)]

/-- The actual accepted open reply for either actor. The child call census excludes O_CREAT, and
the archived PID-1 wrapper and source cursor determine the inode on a creating open. -/
theorem openReply {h s w u es answers c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (observed : (Edge.mk s (.reply answers) u es).call = some c) (nr : c.nr = 2) :
    Extra.ModelFilesEdge s.external u.external := by
  obtain ⟨call, _, number, args, _⟩ := Contracts.Attempt.call_reply rfl observed
  obtain ⟨r, ran, completed⟩ := observedDispatch src.machine step observed
  rw [nr] at ran
  change Syscalls.execute s.external 2 c.args answers (Engine.cpuInfo P) = .ok r at ran
  obtain ⟨_, _, _, out⟩ := Files.open_dispatch_tables ran
  have ready := (Opens.kept (.of_process src.machine.pid1.pid1Process src.machine.defaultActions) ran).1.2
  have copy := Files.default_complete_frame out ready completed
  constructor
  · rw [copy.filesystem]
    exact fun old => copy.refs (Files.open_dispatch_references old ran)
  · rw [copy.filesystem]
    exact Files.open_dispatch_metadata ran
  · rw [copy.filesystem]
    cases creates : (Open.Arguments.decode c.args).toRequest.creates with
    | false => exact .inl (dispatchNoCreate creates ran)
    | true =>
      have parent : c.tid = pid1 := by
        by_cases isParent : c.tid = pid1
        · exact isParent
        have atOpen : Engine.syscallNumber call.entry.context = 2 :=
          BitVec.eq_of_toNat_eq (number.symm.trans nr)
        have flags := ((src.machine.childCalls.noWriteOpen _ isParent call).2.2.2.2.2 atOpen).2.1
        rw [args] at creates
        change (Open.Arguments.mk 0 (Engine.syscallArguments call.entry.context).arg2 0).toRequest.creates = true at creates
        rw [flags] at creates
        contradiction
      have measured : c.args.arg1 = 0x4070ef ∧ c.args.arg2 = 0x800c1 ∧ c.args.arg3 = 0o444 := by
        cases c with
        | mk tid n raw result =>
          dsimp only at parent
          subst tid
          rw [args] at creates ⊢
          exact pendingCreator inv src call (number.symm.trans nr) creates
      obtain ⟨ptr, flags, mode⟩ := measured
      exact createCursor inv src.extra.modelCursor observed parent ptr flags mode ran

/-- The measured syscall union excludes alternative inode allocators and namespace mutations
for PID 1, its pre-exec child and the engine. -/
private theorem observedCensus {s u : KernelState} {es answers c} (mi : MachineInv s)
    (observed : (Edge.mk s (.reply answers) u es).call = some c) : c.nr ∈ gateReplyNumbers := by
  obtain ⟨call, _, number, _, _⟩ := Contracts.Attempt.call_reply rfl observed
  rw [number]
  change (Engine.syscallNumber call.entry.context).toNat ∈ childReplyNumbers
  by_cases parent : c.tid = pid1
  · obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    have row : s.external.task? pid1 = some call.task := (congrArg s.external.task? parent.symm).trans found
    obtain ⟨_, _, registers⟩ := mi.pid1Ctx.pending row phase
    exact pid1_reply_census _ registers.1.allowed
  · exact child_reply_census _ (mi.childCalls.pending_number parent call)

/-- No accepted edge can remove inode seven. This conclusion uses only source history and
the current dispatch, including when a reply completes an exit or a blocked call resumes. -/
theorem retains {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) :
    (s.external.fileSystem.metadata.get? 7).isSome = true →
    (u.external.fileSystem.metadata.get? 7).isSome = true := by
  have unchanged (frame : Files.MetaKept s.external u.external)
      (present : (s.external.fileSystem.metadata.get? 7).isSome = true) :
      (u.external.fileSystem.metadata.get? 7).isSome = true := by
    simpa only [frame.metadata] using present
  have actions := src.machine.defaultActions
  cases d with
  | run i => exact (run src.machine step).metadata.retains
  | schedule t => exact (schedule src.machine step).metadata.retains
  | resume t answers => exact unchanged (Files.MetaKept.resume step)
  | trigger id answers => exact unchanged (Files.MetaKept.nontask (by simp [TaskDecision]) step)
  | network id event => exact (network src.machine step).metadata.retains
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact unchanged (Files.MetaKept.nontask (by simp [TaskDecision]) step)
  | reply answers =>
    cases obs : (Edge.mk s (.reply answers) u es).call with
    | none =>
      apply unchanged (Files.MetaKept.reply_nonSyscall actions _ step)
      intro tid current
      cases pending : s.external.pendingSyscall? tid with
      | none => rfl
      | some ref => simp [Edge.call, current, pending] at obs
    | some c =>
      by_cases isOpen : c.nr = 2
      · exact (openReply inv src step obs isOpen).metadata.retains
      obtain ⟨r, ran, complete⟩ := observedDispatch src.machine step obs
      obtain ⟨frame, outcome⟩ := Files.dispatch_nonOpen_gate_reply (observedCensus src.machine obs)
        isOpen inv.endpoint.noKvm ran
      have last := Files.MetaKept.completeSyscall_from_result outcome (frame.actions actions) complete
      have preserved := (frame.trans last.toMeta7).model7
        (Files.reached_model_read_only inv.reached (fun e he => (inv.edges e he).files))
      simpa only [preserved] using id

namespace Release
open Released

private abbrev Kept (n : Nat) (k : KernelData) :=
  Files.BoundedReferences n k ∧ OnlyVsockSockets k

private theorem plain {n k} (h : Kept n k) (ft := k.fileTables) (time := k.time) (backing := k.backing) :
    Kept n {k with fileTables := ft, time, backing} :=
  ⟨⟨h.1.tree, h.1.cwd, h.1.opened, h.1.spaces, h.1.execs⟩, h.2⟩

/-- One description's release keeps the bound and the VSOCK family (`releaseOpenFile_eq`: the
resource release, then the erase of its socket). -/
private theorem release {n k} (h : Kept n k) (fd) : Kept n (k.releaseOpenFile fd) := by
  refine ⟨?_, (Files.release_file_survivors k fd).protocols h.2⟩
  rw [KernelData.releaseOpenFile_eq]
  split
  · exact h.1
  · have released := Files.release_resource_references h.1 fd
    split
    · exact (privconst% ProvableZdr.Gate.Proof.Files.CloseReferences
        ProvableZdr.Gate.Proof.Files.release_socket_references) released _
    all_goals exact released

private theorem fsCmp (a b : FsContextId) : compare a b = compare a.val b.val := by
  cases a; cases b; simp [compare, instOrdFsContextId.ord]

local instance : Std.TransCmp (compare : FsContextId → FsContextId → Ordering) where
  eq_swap := by intros; simp only [fsCmp]; exact Std.OrientedCmp.eq_swap
  isLE_trans := by intros; simp only [fsCmp] at *; exact Std.TransCmp.isLE_trans (by assumption) (by assumption)

local instance : Std.LawfulEqCmp (compare : FsContextId → FsContextId → Ordering) := ⟨by
  intro a b eq
  rw [fsCmp] at eq
  exact congrArg FsContextId.mk (Std.LawfulEqCmp.eq_of_compare (cmp := compare) eq)⟩

private theorem eraseSubset {α β : Type} {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.TreeMap α β cmp) (key : α) : (m.erase key).toList ⊆ m.toList := by
  rintro ⟨i, v⟩ mem
  have hit := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  rw [Std.TreeMap.getElem?_erase] at hit
  split at hit
  · contradiction
  · exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit

private theorem erase {n k} (h : Kept n k) (sp ft fs)
    (spaces : sp = k.spaces ∨ ∃ a, sp = k.spaces.erase a)
    (contexts : fs = k.fsContexts ∨ ∃ a, fs = k.fsContexts.erase a) :
    Kept n {k with spaces := sp, fileTables := ft, fsContexts := fs} := by
  refine ⟨⟨h.1.tree, ?_, h.1.opened, ?_, h.1.execs⟩, h.2⟩
  · rcases contexts with rfl | ⟨_, rfl⟩
    · exact h.1.cwd
    · exact fun p hp => h.1.cwd p (eraseSubset _ _ hp)
  · rcases spaces with rfl | ⟨_, rfl⟩
    · exact h.1.spaces
    · exact fun p hp => h.1.spaces p (eraseSubset _ _ hp)

/-- All references in the kernel just after resource release are bounded, even when the
terminal snapshot keeps a table or the released task shared it. -/
theorem departed {k u : KernelData} {tasks} (sockets : OnlyVsockSockets k)
    (ran : k.releaseDeparted tasks = .ok u) : Extra.ModelFilesEdge k u := by
  have tree := (Files.release_departed_safe sockets ran).2
  refine ⟨?_, tree ▸ Files.ModelMetadataStep.refl _, .inl (congrArg FileSystem.nextFile tree)⟩
  rw [tree]
  intro old
  let n := k.fileSystem.nextFile
  have start : Kept n k := ⟨old, sockets⟩
  refine (KernelData.releaseDeparted_rec (Kept n) start ?_ ?_ ?_ ?_ ran).1
  · intro k sp ft fs h spaces _ contexts
    exact erase h sp ft fs spaces contexts
  · intro k file h
    exact release h file
  · intro k t h
    exact plain h (time := t)
  · intro k pages h
    exact plain h (backing := {k.backing with pages := pages})

end Release

namespace ExitStage
open Walk

private theorem priorCopy {a b c} (before : Files.CopyFrame a b) (step : Extra.ModelFilesEdge b c) :
    Extra.ModelFilesEdge a c := by
  have bounded (old : Files.BoundedReferences a.fileSystem.nextFile a) :
      Files.BoundedReferences b.fileSystem.nextFile b := before.filesystem ▸ before.refs old
  exact ⟨fun old => step.bounded (bounded old), before.filesystem ▸ step.metadata,
    before.filesystem ▸ step.allocator⟩

private theorem cleanup {work : Task.ExitWork} (clear : Option Bool)
    (stage : work.stage = .cleanup) : Files.CopyAction (Exit.advance work clear) := by
  have update (tid f) : Files.CopyAction (modifyKernel fun k => {k.modifyTask tid f with current := none}) := by
    rintro _ _ _ ⟨⟩
    exact ⟨rfl, rfl, fun old =>
      ⟨old.tree, old.cwd, old.opened, old.spaces, old.execs⟩⟩
  unfold Exit.advance
  apply Files.CopyAction.seq Files.CopyAction.current; intro tid
  apply Files.CopyAction.seq Files.CopyAction.task; intro t
  apply Files.CopyAction.seq Files.CopyAction.getState; intro ctx
  rw [stage]
  dsimp only
  repeat' first
    | with_reducible exact update _ _
    | with_reducible apply Files.exit_cleanup_frame
    | with_reducible apply Files.write_user32_frame
    | with_reducible apply Files.CopyAction.ret
    | with_reducible refine Files.CopyAction.seq ?_ (fun _ => ?_)
    | split

private theorem retire (k : KernelData) (tid pid) : Files.CopyFrame k (VM.retireExitTask k tid pid) := by
  unfold VM.retireExitTask KernelData.rememberLeader KernelData.retireSignalTarget
  repeat' first
    | exact ⟨rfl, rfl, fun old =>
        ⟨old.tree, old.cwd, old.opened, old.spaces, old.execs⟩⟩
    | split
    | dsimp only [Id.run]

set_option maxHeartbeats 1200000 in
private theorem notify {ctx last : Context} {tid task work child clear out}
    (facts : Procs.Facts ctx.kernel child) (off : tid ≠ pid1) (current : ctx.kernel.current = some tid)
    (found : ctx.kernel.task? tid = some task) (stage : work.stage = .notify)
    (raw : (Exit.advance work clear).run ctx = .ok (out, last)) :
    Files.CopyFrame ctx.kernel last.kernel := by
  have leader := facts.leaders tid task found
  obtain ⟨g, group⟩ := Procs.row_process facts.tasks found
  have retired : Procs.Retirement ctx.kernel (VM.retireExitTask ctx.kernel tid task.process) tid := by
    rw [leader] at group ⊢
    exact Procs.Retirement.retire _ _ _ _ found group
  have other : task.process ≠ .namespaceInit := fun eq => off (congrArg ProcessId.leaderTid (leader.symm.trans eq))
  unfold Exit.advance at raw
  obtain ⟨caller, c1, getId, raw⟩ := run_bind_ok raw
  obtain ⟨one, selected⟩ := run_getCurrent getId
  rw [one] at raw
  obtain rfl : tid = caller := Option.some.inj (current.symm.trans selected)
  obtain ⟨t, c2, getTask, raw⟩ := run_bind_ok raw
  obtain ⟨two, row⟩ := run_getCurrentTask getTask
  rw [two] at raw
  obtain rfl : task = t := by
    simpa only [KernelData.currentTask?, current, Option.bind_some, found, Option.some.injEq] using row
  have raw := Transfers.run_get_bind raw
  rw [stage] at raw
  dsimp only at raw
  obtain ⟨adopted, c3, reparented, tail⟩ := run_bind_ok raw
  have plain := reparent_run (VM.retireExitTask ctx.kernel tid task.process) tid task ctx other
    (retired.noChildren facts off)
  obtain ⟨same, stayed⟩ := Prod.mk.inj (Except.ok.inj (reparented.symm.trans plain))
  rw [same, stayed] at tail
  have copy := retire ctx.kernel tid task.process
  split at tail
  · obtain ⟨_, _, set, done_⟩ := run_bind_ok tail
    cases set; cases done_; exact copy
  · obtain ⟨_, _, checked, more⟩ := run_bind_ok tail
    split at more
    · obtain ⟨⟨final, events⟩, _, finished, more⟩ := run_bind_ok more
      obtain ⟨_, _, set, tail⟩ := run_bind_ok more
      cases set; cases tail
      exact copy.trans (Files.finish_process_frame (run_liftM_gap finished))
    · first | cases more | (obtain ⟨_, _, bad, _⟩ := run_bind_ok more; cases bad)

/-- Stack retries copy their file kind from the actual upper mapping. The successful execution
gets that frame as well as the task and process facts needed by the notify and release bodies. -/
private theorem retry {α} {body : SysM α} {A : KernelData → Prop} {Q : α → KernelData → Prop}
    (grow : ∀ k id start n perm kind, A k → A (StackGrowth.grow k id start n perm kind))
    {ctx last : Context} {v}
    (finish : ∀ {c m v}, A c.kernel → Files.CopyFrame ctx.kernel c.kernel →
      body.run c = .ok (v, m) → Q v m.kernel)
    (fact : A ctx.kernel) (ran : (growingStacks body).run ctx = .ok (v, last)) : Q v last.kernel := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran
  generalize answersEq : ctx.answers = answers at ran
  have frame : Files.CopyFrame ctx.kernel state := stateEq ▸ .refl _
  rw [stateEq] at fact
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · rename_i stack mapping
        have added := (privconst% ProvableZdr.Gate.Proof.Files.CopyPacket ProvableZdr.Gate.Proof.Files.stack_copy) mapping
        exact ih _ (grow _ _ _ _ _ _ fact) _ ran (frame.trans added)
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact finish (c := {ctx with kernel := state, answers, failedGrowths := some []}) (m := mid) fact frame accepted
    · contradiction

/-- Every completed exit-stage reply, including cleanup, optional erasure of shared/retained
rows on release, child retirement and immediate auto-reap. -/
theorem completed {s u : KernelState} {tid task work answers r es} (mi : MachineInv s)
    (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (phase : task.phase = .exiting work)
    (ran : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Extra.ModelFilesEdge s.external u.external := by
  obtain ⟨child, facts⟩ := mi.procs
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨t, row, _, alive, _⟩ := mi.pid1.pid1Process.task
    cases Option.some.inj (row.symm.trans found)
    simp [Task.exitWork, phase] at alive
  obtain ⟨last, accepted, eq⟩ := runOutcome_ok ran
  suffices result : r.outcome = .exits ∧ Extra.ModelFilesEdge s.external last.kernel by
    rw [(completeSyscall_exits result.1 done_).1, eq]
    exact result.2
  let A (k : KernelData) := Procs.Facts k child ∧ k.current = some tid ∧ k.task? tid = some task
  apply retry (A := A) (Q := fun out k => out = .exits ∧ Extra.ModelFilesEdge s.external k)
    (ctx := {kernel := s.external, answers, cpu := Engine.cpuInfo P}) _ _ ⟨facts, current, found⟩ accepted
  · rintro k id start n perm kind ⟨f, cur, row⟩
    refine ⟨f.grow id start n perm kind, ?_⟩
    unfold StackGrowth.grow
    split <;> exact ⟨cur, row⟩
  · rintro ctx last out ⟨f, cur, row⟩ copy raw
    cases stage : work.stage with
    | cleanup => exact ⟨(Procs.exit_cleanup_body f cur row stage raw).1, ofCopy (copy.trans (cleanup none stage raw))⟩
    | notify => exact ⟨(Procs.exit_notify_finish f off cur row stage raw).1, ofCopy (copy.trans (notify f off cur row stage raw))⟩
    | release =>
      obtain ⟨k, answers, events, growths, cpu⟩ := ctx
      rw [VM.exit_release_run k tid task work none answers events growths cpu cur row stage] at raw
      cases rel : (VM.finishExitStage k tid work .notify).releaseDeparted [task] with
      | error err => rw [rel] at raw; first | contradiction | cases raw
      | ok next =>
        rw [rel] at raw; cases raw
        have step : Files.CopyFrame k (VM.finishExitStage k tid work .notify) :=
          ⟨rfl, rfl, fun old =>
            ⟨old.tree, old.cwd, old.opened, old.spaces, old.execs⟩⟩
        have ready := copy.trans step
        have sockets : OnlyVsockSockets (VM.finishExitStage k tid work .notify) := fun id sock hit =>
          mi.sockets id sock (by simpa only [KernelData.socket?, ready.sockets] using hit)
        exact ⟨rfl, priorCopy ready (Release.departed sockets rel)⟩

end ExitStage

private theorem start {s u : KernelState} {ctx : Machine.ThreadContext} {tid addr answers r es}
    (mi : MachineInv s) (ran : Syscalls.run s.external answers (Clone.start addr) (Engine.cpuInfo P) = .ok r)
    (last : Engine.deliverSignals P {ctx.installUser s with
      external := r.kernel.modifyTask tid fun t => {t with phase := .user}} tid r.events = .next u es) :
    Extra.ModelFilesEdge s.external u.external := by
  have action : Files.CopyAction (Clone.start addr) := by
    unfold Clone.start
    apply Files.CopyAction.growing
    apply Files.CopyAction.seq Files.CopyAction.current; intro t
    split <;> repeat' first | with_reducible apply Files.CopyAction.ret |
      with_reducible apply Files.write_user32_frame | with_reducible refine Files.CopyAction.seq ?_ (fun _ => ?_)
  obtain ⟨v, final, raw, result⟩ := Resume.run_value ran
  have fromHandler : Files.CopyFrame s.external r.kernel := result ▸ action raw
  have handled := Walk.run_action (Walk.cloneStart addr) ran
  have ready := (handled.started tid).2 (.of_process mi.pid1.pid1Process mi.defaultActions)
  exact ofCopy ((fromHandler.trans (.modifyTask ..)).trans (Files.default_delivery_frame ready last))

/-- The remaining non-allocating operations need only preserve the source numeric bound and
cursor. Retention of metadata at seven was checked separately for every decision. -/
def FixedFiles (a b : KernelData) : Prop :=
  b.fileSystem.nextFile = a.fileSystem.nextFile ∧ Files.BoundedReferences a.fileSystem.nextFile b

/-- Existing dispatch proofs cover close, pause, both credential drops, set_tid_address
as well as prlimit64 and getrandom, for either task. -/
def framedNumbers : List Nat := [3, 34, 117, 119, 218, 302, 318]

example : (gateReplyNumbers.filter (fun n => !(2 :: framedNumbers).contains n)).length = 22 := by
  decide +kernel

private theorem directlyFixed {k : KernelData} {nr raw answers cpu r}
    (refs : Files.BoundedReferences k.fileSystem.nextFile k) (sockets : OnlyVsockSockets k)
    (mem : (nr : BitVec 64).toNat ∈ framedNumbers)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : FixedFiles k r.kernel := by
  have fromCopy (f : Files.CopyFrame k r.kernel) : FixedFiles k r.kernel :=
    ⟨congrArg FileSystem.nextFile f.filesystem, f.refs refs⟩
  simp only [framedNumbers, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with close | pause | uid | gid | tid | limit | random
  · obtain rfl : nr = 3 := BitVec.eq_of_toNat_eq close
    exact ⟨congrArg FileSystem.nextFile (Files.close_dispatch_tables sockets ran).1,
      Files.close_dispatch_references refs sockets ran⟩
  · obtain rfl : nr = 34 := BitVec.eq_of_toNat_eq pause
    exact fromCopy (Files.pause_dispatch ran).1
  · exact fromCopy (Files.setresid_dispatch (.inl (BitVec.eq_of_toNat_eq uid)) ran).1
  · exact fromCopy (Files.setresid_dispatch (.inr (BitVec.eq_of_toNat_eq gid)) ran).1
  · obtain rfl : nr = 218 := BitVec.eq_of_toNat_eq tid
    exact fromCopy (Files.set_tid_address_dispatch ran).1
  · obtain rfl : nr = 302 := BitVec.eq_of_toNat_eq limit
    exact fromCopy (Files.prlimit_dispatch ran).1
  · obtain rfl : nr = 318 := BitVec.eq_of_toNat_eq random
    exact fromCopy (Files.getrandom_dispatch ran).1

private theorem ofFixed {a b} (h : FixedFiles a b)
    (retains : (a.fileSystem.metadata.get? 7).isSome = true → (b.fileSystem.metadata.get? 7).isSome = true) :
    Extra.ModelFilesEdge a b :=
  ⟨fun _ => h.1 ▸ h.2, ⟨retains, fun changed => (changed h.1).elim⟩, .inl h.1⟩

/-- A reduction of the original claim. Both parameters concern only the operation taking
place now. The source invariant already contains the bound used to prove them. -/
theorem ofRemainingFrames {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es)
    (onResume : ∀ tid a, d = .resume tid a → FixedFiles s.external u.external)
    (onHandler : ∀ {tid answers} (call : KernelData.PendingSyscall s.external tid) (r : Syscalls.Result),
      d = .reply answers → s.external.pendingSyscall? tid = some call →
      (Engine.syscallNumber call.entry.context).toNat ∉ 2 :: framedNumbers →
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
      Engine.completeSyscall P s tid r = .next u es → FixedFiles s.external r.kernel) :
    Extra.ModelFilesEdge s.external u.external := by
  have keep := retains inv src step
  obtain ⟨_, facts⟩ := src.machine.procs
  cases d with
  | run i => exact run src.machine step
  | schedule tid => exact schedule src.machine step
  | network id event => exact network src.machine step
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers src.machine.timers.unarmed] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    rw [reapExternal_rejected facts.parents src.machine.pid1.pid1Process] at step
    contradiction
  | resume tid a => exact ofFixed (onResume tid a rfl) keep
  | reply answers =>
    rcases reply_cases src.machine.seccomp step with ⟨_, _, notify, _⟩ | ⟨tid, current, cases⟩
    · simp [KernelData.notifyParent, facts.noNotification] at notify
    rcases cases with ⟨call, r, pending, ran, done_⟩ | ⟨task, work, r, row, phase, ran, done_⟩ |
      ⟨task, _, row, phase, _, _⟩ | ⟨task, ctx, addr, r, row, phase, ran, done_⟩
    · by_cases isOpen : (Engine.syscallNumber call.entry.context).toNat = 2
      · have hasCall : ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧ c.nr = 2 := by
          simp [Edge.call, current, pending, isOpen]
        obtain ⟨c, observed, nr⟩ := hasCall
        exact openReply inv src step observed nr
      have fixed : FixedFiles s.external r.kernel := by
        by_cases known : (Engine.syscallNumber call.entry.context).toNat ∈ framedNumbers
        · exact directlyFixed src.extra.modelCursor.refs src.machine.sockets known ran
        · exact onHandler call r rfl pending (fun h => (List.mem_cons.mp h).elim isOpen known) ran done_
      obtain ⟨⟨_, ready, noRestore⟩, _⟩ := ChildCases.handlerKept inv src.machine pending ran
      have frame : Files.CopyFrame r.kernel u.external := by
        cases out : r.outcome with
        | returns v => exact Files.default_complete_frame out ready done_
        | executes ip sp => exact Files.exec_complete_frame out ready done_
        | restores ctx fp => exact (noRestore ctx fp out).elim
        | blocked => exact Files.stopped_complete_frame (.inl out) done_
        | exits => exact Files.stopped_complete_frame (.inr out) done_
      exact ofFixed ⟨(congrArg FileSystem.nextFile frame.filesystem).trans fixed.1, frame.refs fixed.2⟩ keep
    · exact ExitStage.completed src.machine current row phase ran done_
    · exact (ChildCases.noExecPhase src.machine row phase).elim
    · exact start src.machine ran done_

/-- Each of the 22 raw reply handlers outside `2 :: framedNumbers` (0, 1, 8, 9, 10, 11, 12, 16,
19, 20, 33, 41, 42, 57, 59, 61, 62, 158, 228, 230, 231, 293), run on an accepted pending call,
keeps `fileSystem.nextFile` and leaves every file reference of its result kernel (all seven
`BoundedReferences` projections) below the source cursor. -/
theorem fixed_files_handler {h s w u es tid answers} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.reply answers) = .next u es)
    (call : KernelData.PendingSyscall s.external tid) (r : Syscalls.Result)
    (pending : s.external.pendingSyscall? tid = some call)
    (notFramed : (Engine.syscallNumber call.entry.context).toNat ∉ 2 :: framedNumbers)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done : Engine.completeSyscall P s tid r = .next u es) : FixedFiles s.external r.kernel := by
  obtain ⟨current, _, _⟩ := pendingSyscall_lookup call
  have hasCall : ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧
      c.nr = (Engine.syscallNumber call.entry.context).toNat ∧
      c.args = Engine.syscallArguments call.entry.context := by
    simp [Edge.call, current, pending]
  obtain ⟨c, observed, cnr, cargs⟩ := hasCall
  have mem := cnr ▸ observedCensus src.machine observed
  have sock : (Engine.syscallNumber call.entry.context).toNat = 41 →
      (Engine.syscallArguments call.entry.context).arg1 = 40 ∧
      (Engine.syscallArguments call.entry.context).arg2 = 0x80001 ∧
      (Engine.syscallArguments call.entry.context).arg3 = 0 := fun nr => by
    have socket : c.nr = 41 := cnr.trans nr
    rw [← cargs]
    cases CallPolicy.source inv src.machine (MachineInv.callSites inv src.machine) observed with
    | parent _ registers => exact registers.socket socket
    | child _ _ numbers => exact ((by decide : 41 ∉ childGateNumbers) (socket ▸ numbers)).elim
    | engine _ _ numbers _ => exact ((by decide : 41 ∉ Llama2c.allowedNumbers) (socket ▸ numbers)).elim
  have number : BitVec.ofNat 64 (Engine.syscallNumber call.entry.context).toNat =
      Engine.syscallNumber call.entry.context := by simp
  rw [← number] at ran
  obtain ⟨kept, _⟩ := Files.Ref.dispatch_nonOpen_gate_reply mem
    (fun h => notFramed (List.mem_cons.mpr (.inl h))) inv.endpoint.noKvm sock ran
  obtain ⟨cursor, bound, _⟩ := kept.step ⟨src.extra.modelCursor.refs, src.machine.sockets⟩
  exact ⟨cursor, bound⟩

/-- An accepted `.resume` (a blocked call's retry and its completion) keeps
`fileSystem.nextFile` and leaves every file reference of the target below the source cursor. -/
theorem fixed_files_resume {h s w u es tid answers} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.resume tid answers) = .next u es) :
    FixedFiles s.external u.external := by
  obtain ⟨cursor, refs, _⟩ := (Files.Ref.Retry.resume src.machine step).step
    ⟨src.extra.modelCursor.refs, src.machine.sockets⟩
  exact ⟨cursor, refs⟩

end ProvableZdr.Gate.Proof.ModelFiles

namespace ProvableZdr.Gate.Proof.InvariantExtra
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- What one accepted edge does to the model inode's allocator: `ModelFiles.ofRemainingFrames`
with the handler and retry obligations `ModelFiles.fixed_files_handler` and
`ModelFiles.fixed_files_resume`. -/
theorem modelFiles_edge {h : List Edge} {s : KernelState} {w : Cursor} {d : Decision}
    {u : KernelState} {es : List Event} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (target : MachineInv u) (step : Engine.step P s d = .next u es) :
    Extra.ModelFilesEdge s.external u.external :=
  ModelFiles.ofRemainingFrames inv src step
    (fun _ _ eq => by subst eq; exact ModelFiles.fixed_files_resume inv src step)
    (fun call r eq pending notFramed ran done => by
      subst eq; exact ModelFiles.fixed_files_handler inv src step call r pending notFramed ran done)

end ProvableZdr.Gate.Proof.InvariantExtra
