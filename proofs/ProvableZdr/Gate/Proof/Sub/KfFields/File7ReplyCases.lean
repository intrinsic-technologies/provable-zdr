import LinuxUserProofs.VM.StackGrowthMerge
import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Contracts.Cleanup.InodeContents
import ProvableZdr.Gate.Proof.Files.MetadataSyscalls
import ProvableZdr.Gate.Proof.Files.ChildOpenMetadata
import ProvableZdr.Gate.Proof.Files.BootReferences
import ProvableZdr.Gate.Proof.Machine.ChildOpen
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
import ProvableZdr.Gate.Proof.Machine.ForkRows
import ProvableZdr.Gate.Proof.Machine.Pid1Install
import ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps
import ProvableZdr.Gate.Proof.Machine.ProcessOpen
import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
import ProvableZdr.Gate.Proof.Files.WeightsBirth
import ProvableZdr.Gate.Proof.Files.MetadataEdge
import ProvableZdr.Gate.Proof.Files.WeightsInjective
import ProvableZdr.Gate.Proof.Machine.Fields.PeerPages
import LinuxUserProofs.Process.RetainedBacking
import ProvableZdr.Gate.Proof.Machine.RunTrap
import ProvableZdr.Gate.Proof.Invariant.TimerGenerated
import ProvableZdr.Gate.Proof.Files.DefaultRun
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.Coverage.Forward

/-! # `Fields.File7` across a reply: the per-case lemmas

Reply cases for `Fields.File7` (after `step_run`):
writer metadata, writable inode-7 descriptions, inode contents and layout over every reply, and
the group-exit, blocked-completion, pause, release and notify stages. -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.File7Reply
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.Proof


private abbrev WriterMount (md : FileMetadata) : Prop :=
  md.fileSystemType = some .tmpfs ∧ md.maxBytes = .known (.exact (2^63-1))

private theorem boot_mount {b s} (loaded : sBoot installed gateElf b = some s)
    {id md} (found : s.external.fileSystem.metadata.get? id = some md) : WriterMount md := by
  have member : id ∈ s.external.fileSystem.metadata.keys :=
    Std.TreeMap.mem_keys.mpr (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
  have bound : (id : Nat) < 7 := (Files.boot_references loaded).tree.metaKeys id member
  rw [(Files.boot_files loaded).1] at found
  have ids : id ∈ [0,1,2,3,4,5,6] := (List.mem_range.mpr bound : id ∈ List.range 7)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ids
  rcases ids with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases found <;> exact ⟨rfl, rfl⟩

private theorem mount_at_reply {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    {id md} (found : s.external.fileSystem.metadata.get? id = some md) : WriterMount md := by
  by_cases model : id = 7
  · subst id
    have old := mi.file7.metadata md found
    exact ⟨old.tmpfs, old.maximum⟩
  have carry {pre v} (reached : Reached installed pre v) (edges : ∀ e ∈ pre, OnlyModelFile e)
      (hit : v.external.fileSystem.metadata.get? id = some md) : WriterMount md := by
    induction reached with
    | boot _ loaded => exact boot_mount loaded hit
    | @snoc hist before d after es _ _ ih =>
      have prior := (edges ⟨before,d,after,es⟩ (by simp)).2.2.2.2.2.1 id model
      exact ih (fun e mem => edges e (List.mem_append_left _ mem)) (prior.trans hit)
  exact carry inv.reached (fun e mem => (inv.edges e mem).files) found

open LinuxUser.Syscalls.Files in
private theorem parent_lookup {k rs req path parent name md}
    (selected : Open.lookup k rs req path = .creatable parent name md) :
    k.fileSystem.metadata.get? parent = some md := by
  unfold Open.lookup at selected
  repeat' first | contradiction | split at selected
  cases selected
  assumption

open LinuxUser.Syscalls.Files in
private theorem open_metadata {k rs req} (choice : Open.Choice k rs req)
    (old : ∀ md, k.fileSystem.metadata.get? 7 = some md → Files.WriterMetadata md)
    (ro : Files.modelReadOnly k)
    (mount : ∀ id md, k.fileSystem.metadata.get? id = some md → WriterMount md) :
    ∀ md, (Open.effect k rs req choice).kernel.fileSystem.metadata.get? 7 = some md →
      Files.WriterMetadata md := by
  let created := (privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.createdMetadata)
  have birth {path parent name parentMd} (lookup : Open.lookup k rs req path = .creatable parent name parentMd)
      (inode : Nat) (md : FileMetadata)
      (found : (k.fileSystem.metadata.insert k.freshFile (created rs req parentMd inode))[7]? = some md) :
      Files.WriterMetadata md := by
    rw [Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found
      obtain ⟨tmpfs, maximum⟩ := mount _ _ (parent_lookup lookup)
      exact ⟨rfl, tmpfs, maximum, rfl⟩
    · exact old _ found
  intro md found
  cases choice with
  | created => exact birth (by assumption) _ _ found
  | openedExisting _ _ _ file _ _ _ target next got =>
    obtain ⟨rfl, _⟩ := Opens.opened_source got
    simp only [Open.effect, Files.truncate_on_open_eq] at found
    split at found
    · exact old md (((privconst% ProvableZdr.Gate.Proof.Files.ChildOpenMetadata
        ProvableZdr.Gate.Proof.Files.truncated_lookup) _ ro _ _ _).symm.trans found)
    · exact old md found
  | failed _ why =>
    cases why <;> try exact old md found
    case createdAfterLookup => exact birth (by assumption) _ _ found
    case truncation stage =>
      cases stage <;> try exact old md found
      change (k.truncateFileContents _ 0).fileSystem.metadata.get? 7 = some md at found
      unfold KernelData.truncateFileContents at found
      repeat' split at found
      all_goals first | exact old md found |
        rw [(privconst% ProvableZdr.Gate.Contracts.Launch.ModelMetadata
          ProvableZdr.Gate.Proof.Files.sync_metadata)] at found
        exact old md found

private theorem reply_dispatch {s u : KernelState} {answers es c} (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) :
    ∃ r, Syscalls.execute s.external (BitVec.ofNat 64 c.nr) c.args answers (Engine.cpuInfo P) = .ok r ∧
      Engine.completeSyscall P s c.tid r = .next u es :=
  Files.reply_dispatch_of_allow (fun ref _ => by
    rw [Engine.seccompVerdict, mi.seccomp c.tid ref.task (Option.get_mem ref.present)]) step call (Eq.refl c.tid)

/-- A creating open inherits the tmpfs fields of its parent, even when it returns an error
after creation. The other measured handlers preserve the metadata lookup of inode 7. -/
theorem reply_metadata {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∀ md, u.external.fileSystem.metadata.get? 7 = some md → Files.WriterMetadata md := by
  have ro := Files.reached_model_read_only inv.reached (fun e mem => (inv.edges e mem).files)
  cases call : (Edge.mk s (.reply answers) u es).call with
  | none =>
    have idle (t) (current : s.external.current = some t) : s.external.pendingSyscall? t = none := by
      cases pending : s.external.pendingSyscall? t with
      | none => rfl
      | some ref => simp [Edge.call, current, pending] at call
    have same := (Files.MetaKept.reply_nonSyscall mi.defaultActions idle step).metadata
    simpa only [same] using mi.file7.metadata
  | some c =>
    obtain ⟨r, ran, completed⟩ := reply_dispatch mi step call
    by_cases opening : c.nr = 2
    · rw [opening] at ran
      obtain ⟨inner, rs, choice, before, after⟩ := Files.open_dispatch_effect ran
      obtain ⟨_, _, v, out⟩ := Files.open_dispatch_tables ran
      have ready := (Opens.kept (.of_process mi.pid1.pid1Process mi.defaultActions) ran).1.2
      rw [(Files.default_complete_frame out ready completed).filesystem, after]
      exact open_metadata choice (by simpa only [before] using mi.file7.metadata)
        (by simpa only [Files.modelReadOnly, before] using ro)
        (fun id md found => mount_at_reply inv mi (before ▸ found))
    · have member := (CallPolicy.source inv mi (mi.callSites inv) call).replyNumber
      obtain ⟨handler, outcome⟩ := Files.dispatch_nonOpen_gate_reply member opening mi.pid1.noKvm ran
      have finish := Files.MetaKept.completeSyscall_from_result outcome (handler.actions mi.defaultActions) completed
      rw [(handler.trans finish.toMeta7).model7 ro]
      exact mi.file7.metadata

/-- A surviving model description keeps its source status. New descriptions installed for
sockets and pipes cannot satisfy the model-target premise. -/
private abbrev ModelDescriptions (k u : KernelData) :=
  ∀ id f, u.openFiles.openFiles.get? id = some f → f.target = .file 7 →
    ∃ g, k.openFiles.openFiles.get? id = some g ∧ g.target = .file 7 ∧ f.status = g.status

private theorem descriptions_kept {k u : KernelData} (kept : FilesKept k u) : ModelDescriptions k u := by
  intro id f found file
  obtain ⟨g, old, status, target⟩ := kept.opened id f found
  refine ⟨g, old, ?_, status⟩
  rcases target with same | ⟨_, _, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, _, bad, _⟩
  · exact same.symm.trans file
  all_goals rw [file] at bad; contradiction

private theorem descriptions_trans {a b c : KernelData} (ab : ModelDescriptions a b)
    (bc : ModelDescriptions b c) : ModelDescriptions a c := by
  intro id f row target
  obtain ⟨g, present, model, second⟩ := bc id f row target
  obtain ⟨early, initial, regular, first⟩ := ab id g present model
  exact ⟨early, initial, regular, second.trans first⟩

private theorem descriptions_installed {k : KernelData} {f : OpenFile} (other : f.target ≠ .file 7)
    (table : FileTableId) (fd : DescriptorNumber) (flag : Bool) :
    ModelDescriptions k (k.installOpenFile table fd f flag) := by
  intro id file row target
  rw [openFiles_installOpenFile] at row
  split at row
  · cases row
    contradiction
  · exact ⟨file, row, target, rfl⟩

open LinuxUser.Syscalls in
private theorem allocating_descriptions {k : KernelData} {nr : BitVec 64} {raw answers cpu r}
    (sockets : OnlyVsockSockets k) (numbers : nr.toNat ∈ fieldReplyNumbers)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : ModelDescriptions k r.kernel := by
  have returning (op : RawArguments → SysM (BitVec 64))
      (which : catalog.lookup nr = some (Handler.returning op))
      (handler : ∀ {v last}, (op raw).run {kernel := k, answers, cpu} = .ok (v, last) →
        ModelDescriptions k last.kernel) : ModelDescriptions k r.kernel := by
    refine (Walk.dispatch_keeps (Φ := ModelDescriptions k) (post := fun _ => True) which
      (fun _ _ h m => descriptions_trans m (descriptions_kept h.replied.files)) ?_ ran).1
    intro last out body
    obtain ⟨v, accepted, _⟩ := Walk.returning_run body
    exact ⟨handler accepted, trivial⟩
  simp only [fieldReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at numbers
  rcases numbers with dup | sock | arch | pipe
  · obtain rfl : nr = 33 := BitVec.eq_of_toNat_eq dup
    refine returning (fun a => LinuxUser.Syscalls.Files.Dup2.execute (.decode a)) rfl ?_
    intro v last body
    rcases Installs.dup2_run _ body with same | ⟨table, caller, d, _, _, _, how⟩
    · rw [same]; exact descriptions_kept (.refl _)
    · rcases how with eq | ⟨id, ev, released⟩
      · rw [eq]; exact descriptions_kept (.of_eq rfl)
      · exact descriptions_trans (descriptions_kept (.of_eq rfl))
          (descriptions_kept (Quiet.releaseChecked (k := k.modifyFileTable caller.fileTable
            (·.insert _ ⟨d.entry.openFileId, false⟩)) (fun id sock got => sockets id sock got) released).files)
  · obtain rfl : nr = 41 := BitVec.eq_of_toNat_eq sock
    refine returning (fun raw => Socket.Create.execute (.decode raw)) rfl ?_
    intro v last body
    apply Installs.socket_preserves (ModelDescriptions k) _ _ _ (descriptions_kept (.refl k)) body
    · exact fun _ _ _ m => m
    · intro g table fd sockets id status flag m
      exact descriptions_trans (b := {g with sockets}) m (descriptions_installed (by exact nofun) table fd flag)
  · obtain rfl : nr = 158 := BitVec.eq_of_toNat_eq arch
    refine returning (fun raw => growingStacks (ArchPrctl.execute (raw.arg1.setWidth 32) raw.arg2)) rfl ?_
    intro v last body
    refine Installs.retry_fields (P := ModelDescriptions k) (Q := ModelDescriptions k)
      (fun g id a n perm kind held => descriptions_trans held
        (descriptions_kept (Quiet.grow g id a n perm kind).files)) ?_ (descriptions_kept (.refl k)) body
    intro ctx l v previous accepted
    rcases Installs.arch_run _ _ accepted with ok | ⟨_, _, _, _, _, eq⟩
    · exact descriptions_trans previous (descriptions_kept ok.replied.files)
    · rw [eq]; exact previous
  · obtain rfl : nr = 293 := BitVec.eq_of_toNat_eq pipe
    refine returning (fun raw => growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32))) rfl ?_
    intro v last body
    refine Installs.retry_fields (P := ModelDescriptions k) (Q := ModelDescriptions k)
      (fun g id a n perm kind held => descriptions_trans held
        (descriptions_kept (Quiet.grow g id a n perm kind).files)) ?_ (descriptions_kept (.refl k)) body
    intro ctx l v previous accepted
    rcases Installs.pipe_run_at _ _ (.refl _) accepted with quiet |
      ⟨mid, caller, table, limit, entry, rd, wr, f1, f2, id, pipes, quiet, _, _, _, _, rdFile, wrFile, eq⟩
    · exact descriptions_trans previous (descriptions_kept quiet.files)
    · rw [eq]
      exact descriptions_trans (descriptions_trans (descriptions_trans previous (descriptions_kept quiet.files))
        (descriptions_installed (by rw [rdFile]; exact nofun) _ _ _))
        (descriptions_installed (by rw [wrFile]; exact nofun) _ _ _)

private theorem nonopen_descriptions {h s w u es answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.reply answers) = .next u es)
    (nonopen : ∀ c, (Edge.mk s (.reply answers) u es).call = some c → c.nr ≠ 2) :
    ModelDescriptions s.external u.external := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  rcases reply_cases mi.seccomp step with ⟨_, _, notify, _⟩ | ⟨tid, current, cases⟩
  · obtain ⟨_, facts⟩ := mi.procs
    simp [KernelData.notifyParent, facts.noNotification] at notify
  rcases cases with ⟨ref, r, pending, ran, done_⟩ | exitStage | execStage | start
  · let number := Engine.syscallNumber ref.entry.context
    let args := Engine.syscallArguments ref.entry.context
    let c : Call := ⟨tid, number.toNat, args, (Contracts.Attempt.callValue u tid).map BitVec.toInt⟩
    have call : (Edge.mk s (.reply answers) u es).call = some c := by
      simp [Edge.call, current, pending, c, number, args, Contracts.Attempt.callValue]
      cases u.external.task? tid with
      | none => rfl
      | some task => dsimp only [Option.bind_some, Function.comp_apply]; cases task.phase <;> rfl
    have census : number.toNat ∈ childReplyNumbers := by
      by_cases parent : tid = pid1
      · subst tid
        obtain ⟨_, found, phase⟩ := pendingSyscall_lookup ref
        obtain ⟨_, _, regs⟩ := mi.pid1Ctx.pending found phase
        exact pid1_reply_census _ regs.1.allowed
      · exact child_reply_census _ (mi.childCalls.pending_number parent ref)
    have finish (prior : ModelDescriptions s.external r.kernel) (live : Files.DeliveryReady r.kernel)
        (out : ∀ ctx fp, r.outcome ≠ .restores ctx fp) : ModelDescriptions s.external u.external :=
      descriptions_trans prior (descriptions_kept (ChildKept.complete live out done_).files)
    rcases child_reply_census_split _ census with closed | fields | rest
    · obtain ⟨handled, out⟩ := Handlers.closed ready mi.sockets (ChildCases.callerTargets mi ref)
        (ChildCases.ioctlSite mi ref) closed ran
      exact finish (descriptions_kept handled.replied.files) (handled.ready ready) out.1
    · obtain ⟨_, live, out⟩ := ChildCases.childHandlerKept inv mi ref (.inr fields) ran
      exact finish (allocating_descriptions mi.sockets fields ran) live out.1
    · simp only [openReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at rest
      rcases rest with opened | fork | exec | group
      · exact (nonopen c call opened).elim
      · obtain ⟨frame, value, out⟩ := ForkRows.pending mi ref (BitVec.eq_of_toNat_eq fork) ran
        exact finish (fun id f row target => ⟨f, frame.tables.2.2.1 ▸ row, target, rfl⟩)
          (frame.ready ready) (by rw [out]; exact fun _ _ => nofun)
      · obtain ⟨⟨facts, _, files⟩, ordinary⟩ := ChildCases.childExecveFiles inv mi ref
          (BitVec.eq_of_toNat_eq exec) ran
        exact finish (descriptions_kept files) facts.ready ordinary
      · obtain ⟨departs, ordinary⟩ := ChildCases.childExitGroupDeparts inv mi ref
          (BitVec.eq_of_toNat_eq group) ran
        exact finish (descriptions_kept departs.files) (departs.ready ready) ordinary.1
  · obtain ⟨task, work, r, found, phase, ran, done_⟩ := exitStage
    obtain ⟨departs, ordinary⟩ := ChildCases.childExitDeparts inv mi current found phase ran
    exact descriptions_kept (departs.files.trans
      (ChildKept.complete (departs.ready ready) ordinary.1 done_).files)
  · obtain ⟨task, r, found, phase, _, _⟩ := execStage
    exact (ChildCases.noExecPhase mi found phase).elim
  · obtain ⟨task, ctx, addr, r, found, ph, ran, done_⟩ := start
    obtain ⟨rows, live⟩ := (Walk.run_action (Walk.cloneStart addr) ran).started tid
    exact descriptions_kept (rows.files.trans (ChildKept.default_delivery (live ready) done_).files)

private theorem nonopen_metadata_lookup {h s w u es answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.reply answers) = .next u es)
    (nonopen : ∀ c, (Edge.mk s (.reply answers) u es).call = some c → c.nr ≠ 2) :
    u.external.fileSystem.metadata.get? 7 = s.external.fileSystem.metadata.get? 7 := by
  cases call : (Edge.mk s (.reply answers) u es).call with
  | none =>
    have idle (t) (current : s.external.current = some t) : s.external.pendingSyscall? t = none := by
      cases pending : s.external.pendingSyscall? t with
      | none => rfl
      | some ref => simp [Edge.call, current, pending] at call
    rw [(Files.MetaKept.reply_nonSyscall mi.defaultActions idle step).metadata]
  | some c =>
    obtain ⟨r, ran, done_⟩ := reply_dispatch mi step call
    obtain ⟨kept, outcome⟩ := Files.dispatch_nonOpen_gate_reply
      (CallPolicy.source inv mi (mi.callSites inv) call).replyNumber (nonopen c call) mi.pid1.noKvm ran
    exact (kept.trans (Files.MetaKept.completeSyscall_from_result outcome (kept.actions mi.defaultActions)
      done_).toMeta7).model7 (Files.reached_model_read_only inv.reached (fun e mem => (inv.edges e mem).files))

/-- Writable model OFDs keep their status on every reply except open, including the
pipe and socket allocators, exec and exit, and replies without a pending syscall. -/
theorem reply_nonopen_ofd {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (nonopen : ∀ c, (Edge.mk s (.reply answers) u es).call = some c → c.nr ≠ 2) :
    ∀ id f md, u.external.openFiles.openFiles.get? id = some f → f.target = .file 7 →
      OpenFile.Writable f → u.external.fileSystem.metadata.get? 7 = some md → f.status = 0x8001 := by
  intro id f md row file writable metadataRow
  obtain ⟨g, prior, target, status⟩ := nonopen_descriptions inv mi step nonopen id f row file
  have write : OpenFile.Writable g := by
    simpa only [OpenFile.Writable, OpenFile.hasFlag, ←status] using writable
  exact status.trans (mi.file7.ofd id g md prior target write
    ((nonopen_metadata_lookup inv mi step nonopen).symm.trans metadataRow))

private theorem fresh_ne_opened {k : KernelData} {id f inode}
    (found : k.openFiles.openFiles.get? id = some f) (target : f.target = .file inode) :
    k.freshFile ≠ inode := by
  intro same
  apply Files.fresh_file_unused k
  rw [same]
  have keep {a b : Nat} {s : Std.HashSet Nat} (h : a ∈ s) : a ∈ s.insert b := Std.HashSet.mem_insert.mpr (.inr h)
  have fold {α : Type} {f : Std.HashSet Nat → α → Std.HashSet Nat}
      (step : ∀ s x, inode ∈ s → inode ∈ f s x) (xs : List α) {s} (h : inode ∈ s) :
      inode ∈ xs.foldl f s := by
    induction xs generalizing s with
    | nil => exact h
    | cons x tail ih => exact ih (step s x h)
  unfold KernelData.fileIdsInUse
  simp only [Std.TreeMap.foldl_eq_foldl_toList]
  -- `fileIdsInUse`, outermost first: pending execs (each a fold over its files), address
  -- spaces (executable, interpreter, regions), then the open files, where `inode` is inserted.
  refine fold ?_ _ ?_
  · intro s entry h
    refine fold ?_ _ h
    intro _ _ hold; exact keep hold
  refine fold ?_ _ ?_
  · intro s entry h
    refine fold ?_ _ ?_
    · intro acc region hold
      cases region.2.kind <;> first | exact hold | exact keep hold
    · cases entry.2.interpreter <;> cases entry.2.executable <;>
        first | exact h | exact keep h | exact keep (keep h)
  have inFold {α : Type} {f : Std.HashSet Nat → α → Std.HashSet Nat} (a : α)
      (keep : ∀ s x, inode ∈ s → inode ∈ f s x) (hit : ∀ s, inode ∈ f s a)
      {xs : List α} (mem : a ∈ xs) (s : Std.HashSet Nat) : inode ∈ xs.foldl f s := by
    induction xs generalizing s with
    | nil => cases mem
    | cons x tail ih =>
      rcases List.mem_cons.mp mem with rfl | later
      · exact fold keep tail (hit s)
      · exact ih later _
  refine inFold (id, f) ?_ ?_ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found) _
  · intro s entry h
    cases entry.2.target <;> first | exact h | exact keep h | skip
    rename_i driver
    change inode ∈ driver.node?.elim s s.insert
    cases driver.node? <;> first | exact h | exact keep h
  · intro s
    simp only [target]
    exact Std.HashSet.mem_insert_self

open LinuxUser.Syscalls.Files in
private theorem opened_model_metadata {k : KernelData} {rs req id f}
    (choice : Open.Choice k rs req) (row : k.openFiles.openFiles.get? id = some f)
    (model : f.target = .file 7) (ro : Files.modelReadOnly k) :
    (Open.effect k rs req choice).kernel.fileSystem.metadata.get? 7 = k.fileSystem.metadata.get? 7 := by
  have different := fresh_ne_opened row model
  have born (v : FileMetadata) : (k.fileSystem.metadata.insert k.freshFile v)[7]? = k.fileSystem.metadata[7]? := by
    simp [Std.TreeMap.getElem?_insert, different]
  cases choice with
  | created => apply born
  | openedExisting _ _ _ file _ _ _ target next got =>
    obtain ⟨rfl, _⟩ := Opens.opened_source got
    simp only [Open.effect, Files.truncate_on_open_eq]
    split
    · exact (privconst% ProvableZdr.Gate.Proof.Files.ChildOpenMetadata ProvableZdr.Gate.Proof.Files.truncated_lookup) _ ro _ _ _
    · rfl
  | failed _ why =>
    cases why <;> try rfl
    case createdAfterLookup => apply born
    case truncation stage =>
      cases stage <;> try rfl
      exact congrArg (fun m => Std.TreeMap.get? m 7)
        ((privconst% ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
          ProvableZdr.Gate.Proof.ForkHistory.truncateFileContents_fields) k _ _).2.2.2.2

open LinuxUser.Syscalls in
/-- An open runs after zero or more stack retries. All fields used to identify the
descriptor and its owner still have their entry values. The driver's release is idle. -/
private theorem open_kernel {s : KernelState} {raw answers cpu r} (mi : MachineInv s)
    (ran : Syscalls.execute s.external 2 raw answers cpu = .ok r) :
    ∃ (k : KernelData) (rs : LinuxUser.Syscalls.Files.Open.Resources)
      (choice : LinuxUser.Syscalls.Files.Open.Choice k rs (LinuxUser.Syscalls.Files.Open.Arguments.decode raw).toRequest)
      (caller : Task),
      k.fileSystem = s.external.fileSystem ∧ k.openFiles = s.external.openFiles ∧
      k.tasks = s.external.tasks ∧ k.fileTables = s.external.fileTables ∧ k.current = s.external.current ∧
      k.currentTask? = some caller ∧ rs.fileTableId = caller.fileTable ∧ k.currentFileTable? = some rs.fileTable ∧
      r.kernel = (LinuxUser.Syscalls.Files.Open.effect k rs _ choice).kernel := by
  let req := (LinuxUser.Syscalls.Files.Open.Arguments.decode raw).toRequest
  have which : catalog.lookup 2 = some (Handler.returning fun raw =>
      growingStacks (LinuxUser.Syscalls.Files.Open.execute (.decode raw))) := rfl
  obtain ⟨v, last, space, post, body, _, sweep, result⟩ := Files.dispatch_return which ran
  obtain ⟨index, old⟩ := mi.procs
  let B (k : KernelData) := Procs.HandlerState index k ∧ k.fileSystem = s.external.fileSystem ∧
    k.openFiles = s.external.openFiles ∧ k.tasks = s.external.tasks ∧
    k.fileTables = s.external.fileTables ∧ k.current = s.external.current
  let Q (u : KernelData) := u.allKvmReferenced = true ∧ ∃ (k : KernelData) (rs : LinuxUser.Syscalls.Files.Open.Resources) (choice : LinuxUser.Syscalls.Files.Open.Choice k rs req)
    (caller : Task), B k ∧ k.currentTask? = some caller ∧ rs.fileTableId = caller.fileTable ∧
    k.currentFileTable? = some rs.fileTable ∧ u = (LinuxUser.Syscalls.Files.Open.effect k rs req choice).kernel
  have closed : Q last.kernel := by
    apply Contracts.Sink.growing_stacks_preserves req.execute B Q _ _
      (by exact ⟨Procs.HandlerState.of_machine mi old, rfl, rfl, rfl, rfl, rfl⟩) body
    · intro ctx v last held ok
      obtain ⟨rs, choice, ⟨mid, read⟩, kernel, _⟩ := Files.open_run_effect ok
      obtain ⟨_, caller, task, _, tableId, _, tbl, _⟩ := Files.open_resources_of_ok read
      have safe := (privconst% ProvableZdr.Gate.Proof.Machine.ProcessOpen ProvableZdr.Gate.Proof.Procs.OpenCall.effect)
        held.1 choice
      rw [kernel]
      exact ⟨(privconst% ProvableZdr.Gate.Proof.Machine.ProcessOpen ProvableZdr.Gate.Proof.Procs.OpenCall.Result.sweep)
        safe, _, _, choice, caller, held, task, tableId, tbl, rfl⟩
    · intro k id a n perm kind held
      refine ⟨held.1.grow id a n perm kind, ?_⟩
      unfold StackGrowth.grow
      split <;> exact held.2
  obtain ⟨sweeps, k, rs, choice, caller, held, cur, id, table, inner⟩ := closed
  change Kvm.releaseUnheld space last = .ok ((), post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ sweeps] at sweep
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  exact ⟨k, rs, choice, caller, held.2.1, held.2.2.1, held.2.2.2.1, held.2.2.2.2.1,
    held.2.2.2.2.2, cur, id, table, result.trans inner⟩

open LinuxUser.Syscalls.Files in
private theorem open_install {k rs req} (choice : Open.Choice k rs req) :
    (Open.effect k rs req choice).kernel.openFiles = k.openFiles ∨
    ∃ (mid : KernelData) (fd : DescriptorNumber) (target : OpenTarget),
      mid.tasks = k.tasks ∧ mid.fileTables = k.fileTables ∧ mid.openFiles = k.openFiles ∧
      (∀ n < fd, rs.fileTable.occupied n = true) ∧
      (Open.effect k rs req choice).kernel = mid.installOpenFile rs.fileTableId fd
        ⟨target, 0, Open.openStatus req.flags⟩ (req.flags &&& OpenFlags.O_CLOEXEC != 0) := by
  cases choice with
  | openedExisting reservation _ _ file md _ _ target next got =>
    obtain ⟨rfl, _⟩ := Opens.opened_source got
    right
    let mid := (privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.truncateOnOpen)
      next rs file md req
    have kept : mid.tasks = next.tasks ∧ mid.fileTables = next.fileTables ∧ mid.openFiles = next.openFiles := by
      simp only [mid, Files.truncate_on_open_eq]
      split
      · have fields := (privconst% ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
          ProvableZdr.Gate.Proof.ForkHistory.truncateFile_fields) next file 0 rs.credentials
        exact ⟨fields.1, fields.2.1, fields.2.2.1⟩
      · exact ⟨rfl,rfl,rfl⟩
    exact ⟨mid, _, _, kept.1, kept.2.1, kept.2.2, (lowestFree_spec reservation.lowest).2, rfl⟩
  | created reservation _ _ parent name md _ inode _ =>
    let made := (privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.create) k rs parent name md req inode
    exact .inr ⟨made.2, _, _, rfl, rfl, rfl, (lowestFree_spec reservation.lowest).2, rfl⟩
  | failed _ why =>
    left
    cases why <;> try rfl
    case truncation stage =>
      cases stage <;> try rfl
      exact ((privconst% ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
        ProvableZdr.Gate.Proof.ForkHistory.truncateFileContents_fields) k _ 0).2.2.1

private theorem pending_context_cast {k : KernelData} {a b : Tid} (h : a = b)
    (r : k.PendingSyscall a) : (h ▸ r : k.PendingSyscall b).entry.context = r.entry.context := by
  cases h
  rfl

open LinuxUser.Syscalls.Files in
private theorem reply_open_ofd {h s w u es answers c}
    (inv : Invariant installed h s w) (mi : MachineInv s) (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (source : Extra.ChildSource s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (nr : c.nr = 2) :
    ∀ id f md, u.external.openFiles.openFiles.get? id = some f → f.target = .file 7 →
      OpenFile.Writable f → u.external.fileSystem.metadata.get? 7 = some md → f.status = 0x8001 := by
  obtain ⟨ref, pending, number, args, _⟩ := Contracts.Attempt.call_reply rfl call
  have opens : Engine.syscallNumber ref.entry.context = 2 := BitVec.eq_of_toNat_eq (number.symm.trans nr)
  obtain ⟨r, ran, done_⟩ := reply_dispatch mi step call
  rw [nr] at ran
  have ready := (Opens.kept (.of_process mi.pid1.pid1Process mi.defaultActions) ran).1.2
  obtain ⟨_, _, v, out⟩ := Files.open_dispatch_tables ran
  have finish := ChildKept.complete ready (by rw [out]; exact fun _ _ => nofun) done_
  have fs := (Files.default_complete_frame out ready done_).filesystem
  obtain ⟨k, rs, choice, caller, tree, opened, tasks, tables, selected, who, callerTable, tbl, effect⟩ :=
    open_kernel mi ran
  have ro : Files.modelReadOnly k := by
    simpa only [Files.modelReadOnly, tree] using Files.reached_model_read_only inv.reached
      (fun e mem => (inv.edges e mem).files)
  intro id f md found target write named
  obtain ⟨g, present, model, status⟩ := descriptions_kept finish.files id f found target
  have writable : OpenFile.Writable g := by
    simpa only [OpenFile.Writable, OpenFile.hasFlag, ←status] using write
  apply status.trans
  rw [fs, effect] at named
  have inherited (lookup : k.openFiles.openFiles.get? id = some g) : g.status = 0x8001 := by
    have previous := (opened_model_metadata choice lookup model ro).symm.trans named
    exact mi.file7.ofd id g md (by simpa only [opened] using lookup) model writable
      (by simpa only [tree] using previous)
  rw [effect] at present
  rcases open_install choice with same | ⟨mid, fd, tgt, tks, tbls, ofiles, lowest, installed⟩
  · exact inherited (by simpa only [same] using present)
  rw [installed, openFiles_installOpenFile] at present
  split at present
  case isFalse => exact inherited (by simpa only [ofiles] using present)
  cases present
  change tgt = .file 7 at model
  by_cases parent : c.tid = pid1
  · let parentRef : KernelData.PendingSyscall s.external pid1 := parent ▸ ref
    have context : parentRef.entry.context = ref.entry.context := pending_context_cast parent ref
    have op : Engine.syscallNumber parentRef.entry.context = 2 := context ▸ opens
    by_cases flags : c.args.arg2.toNat ∈ [0x800c1, 0x80201]
    · rcases List.mem_cons.mp flags with eq | tail
      · have eq' : c.args.arg2 = 0x800c1 := BitVec.eq_of_toNat_eq eq
        simp only [Open.Arguments.decode, eq']
        change Open.openStatus (Open.Arguments.mk 0 0x800c1 0).toRequest.flags = _
        decide +kernel
      · have eq' : c.args.arg2 = 0x80201 := BitVec.eq_of_toNat_eq (List.mem_singleton.mp tail)
        simp only [Open.Arguments.decode, eq']
        change Open.openStatus (Open.Arguments.mk 0 0x80201 0).toRequest.flags = _
        decide +kernel
    · have bootSite := Pid1Cases.pid1BootOpenSite inv mi sites parentRef op
          (by simpa only [context, ←args] using flags)
      have free := bootSite.1
      have cur : k.current = some pid1 := selected.trans ((Files.actor_of_call call).trans (congrArg some parent))
      have trow : k.task? pid1 = some caller := by
        simpa only [KernelData.currentTask?, cur, Option.bind_some] using who
      have table : k.fileTable? caller.fileTable = some rs.fileTable := by
        simpa only [KernelData.currentFileTable?, who, Option.bind_some] using tbl
      have free0 := free caller rs.fileTable (by simpa only [KernelData.task?, tasks] using trow)
        (by simpa only [KernelData.fileTable?, tables] using table)
      have zero : fd = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro ne
        have occupied := lowest 0 (by omega)
        rw [free0] at occupied
        contradiction
      have handler : Syscalls.execute s.external (Engine.syscallNumber parentRef.entry.context)
          (Engine.syscallArguments parentRef.entry.context) answers (Engine.cpuInfo P) = .ok r := by
        rw [op, context, ←args]
        exact ran
      have site : Pid1InstallSite s parentRef.entry :=
        ⟨fun sock => by rw [op] at sock; contradiction,
         fun pipe => by rw [op] at pipe; contradiction, fun _ => .inl bootSite⟩
      have «slots» := (Pid1Cases.slots_replyOpen inv mi source parentRef site op handler).1
      have points : descriptorFile? {s with external := r.kernel} pid1 0 =
          some ⟨tgt, 0, Open.openStatus (Open.Arguments.decode c.args).toRequest.flags⟩ := by
        rw [effect, installed, callerTable, zero, descriptorFile?_installed s mid
          (by simpa only [KernelData.task?, tks] using trow)
          (by simpa only [KernelData.fileTable?, tbls] using table), ite_eq_left rfl]
      rcases «slots» with empty | ⟨file, atZero, allowed⟩
      · rw [points] at empty; contradiction
      · rw [points] at atZero; cases atZero
        change tgt = .file 6 ∨ tgt = .driver (.nsm 2) at allowed
        rw [model] at allowed
        exact absurd allowed (by decide +kernel)
  · have flags := ((mi.childCalls.noWriteOpen c.tid parent ref).2.2.2.2.2 opens).2.1
    rw [←args] at flags
    have mode := writable.2
    simp only [Open.Arguments.decode, flags] at mode
    let flags := (Open.Arguments.mk 0 Llama2c.openFlagsRO 0).toRequest.flags
    change (Open.openStatus flags).toNat % 4 = 1 ∨ (Open.openStatus flags).toNat % 4 = 2 at mode
    exact absurd mode (by dsimp only [flags]; decide +kernel)

/-- The writable descriptions for inode 7 have status O_LARGEFILE | O_WRONLY.
The PID 1 boot-path case uses `Pid1Cases.pid1BootOpenSite` for the free
slot and `Pid1Cases.slots_replyOpen` to identify its installed target. -/
theorem reply_ofd {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sites : Sub.Pid1OpenSites.SiteFacts h s) (source : Extra.ChildSource s) (step : Engine.step P s (.reply answers) = .next u es) :
    ∀ id f md, u.external.openFiles.openFiles.get? id = some f → f.target = .file 7 →
      OpenFile.Writable f → u.external.fileSystem.metadata.get? 7 = some md → f.status = 0x8001 := by
  by_cases opening : ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧ c.nr = 2
  · obtain ⟨c, call, nr⟩ := opening
    exact reply_open_ofd inv mi sites source step call nr
  · exact reply_nonopen_ofd inv mi step (fun c seen nr => opening ⟨c, seen, nr⟩)

/-- Logical page layout and zero bytes past EOF are independent of which tasks map the file. -/
def PageContents (k : KernelData) (size : Nat) : Prop :=
  ∃ ps, k.fileSystem.contents.get? 7 = some (.known size ps) ∧
    VM.FilePageLayout k.backing ps ∧ ∀ q, size ≤ q → FileContents.byte ps k.backing q = 0

private theorem allocate_hole {k : KernelData} {size ps} (index : Nat)
    (layout : VM.FilePageLayout k.backing ps)
    (zero : ∀ q, size ≤ q → FileContents.byte ps k.backing q = 0) :
    let (p,v) := k.allocate 1
    PageContents {v with backing := v.backing.clearPages p 1, fileSystem :=
      {v.fileSystem with contents := v.fileSystem.contents.insert 7 (.known size (ps.insert index p))}} size := by
  let b := k.backing
  let next := {b with nextPage := b.nextPage + 1}
  let clear := next.clearPages b.nextPage 1
  have lookup (i : Nat) : (ps.insert index b.nextPage)[i]? = if index = i then some b.nextPage else ps[i]? := by
    simp [Std.TreeMap.getElem?_insert]
  refine ⟨ps.insert index b.nextPage, by simp [b], ⟨?_,?_⟩,?_⟩
  · intro i p cell
    rw [lookup] at cell
    change p < b.nextPage + 1
    split at cell
    · cases cell; omega
    · exact Nat.lt_succ_of_lt (layout.allocated cell)
  · intro i j p first second
    rw [lookup] at first second
    split at first <;> split at second
    · grind
    · cases first; exact False.elim (Nat.lt_irrefl _ (layout.allocated second))
    · cases second; exact False.elim (Nat.lt_irrefl _ (layout.allocated first))
    · exact layout.unique first second
  · intro q ge
    change FileContents.byte (ps.insert index b.nextPage) clear q = 0
    by_cases same : index = q / BackingStore.pageSize
    · rw [VM.fileByte_of_page clear ((lookup _).trans (ite_eq_left same))]
      exact VM.read_clearPages_inside next _ 1 _ _ (Nat.mod_lt _ (by decide)) (by omega)
    · have cell := (lookup (q / BackingStore.pageSize)).trans (ite_eq_right same)
      cases old : ps[q / BackingStore.pageSize]? with
      | none => exact VM.fileByte_of_hole clear (cell.trans old)
      | some p =>
        rw [VM.fileByte_of_page clear (cell.trans old), VM.read_clearPages_outside next b.nextPage 1 p _
          (Nat.mod_lt _ (by decide)) (fun h => Nat.not_le_of_gt (layout.allocated old) h.1)]
        exact (VM.fileByte_of_page b old).symm.trans (zero q ge)

private theorem fill_holes_page_contents {k : KernelData} {size} (old : PageContents k size) (indices : List Nat) :
    PageContents (k.fillHoles 7 indices) size := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun v => PageContents v size) _ _ old
  intro v prior index _
  obtain ⟨ps, present, layout, zero⟩ := prior
  dsimp only
  simp only [present]
  split
  · exact ⟨_,present,layout,zero⟩
  · exact allocate_hole index layout zero

private theorem sync_page_contents {k : KernelData} {size} (old : PageContents k size) :
    PageContents (k.syncFile 7) size := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact old
  · split <;> exact fill_holes_page_contents old _

end ProvableZdr.Gate.Proof.Sub.KfFields.File7Reply
