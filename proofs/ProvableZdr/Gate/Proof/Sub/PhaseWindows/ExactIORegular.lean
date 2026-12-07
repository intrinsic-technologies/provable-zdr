import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactWalk
import ProvableZdr.Gate.Proof.Machine.PrefixCore
import ProvableZdr.Gate.Proof.Machine.ProcessRegularWrite

/-!
Adapted from `Sub/KfFields/FileIORegular.lean` and proved here (no sorry; not a restatement),
over the narrowed `ExactWalk.BodyCore` (`ExactWalk.lean`). Renamed: `RetryWalk` to `ExactWalk`,
the namespace `FileIO` to `ExactIO`, the macro `regular_io_step` to `exact_io_step`. Proofs
verbatim, except (NARROWED, deviation from the original) `RegularEdits`: `tables` keeps the backing
store and the file contents, and native writes have their own hook `written`. So `written` below
proves the delivery, KVM and socket parts with the trivial property and takes the property part
from `RegularEdits.written`; `Stored.fs` takes only metadata updates (set-ID removal).
-/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactIO
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame Fields.File7
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Walk
open Files.WriteActions (KernelKeeps)
/-- Changes performed by regular-file I/O outside the socket and pipe primitives. -/
class RegularEdits (F : KernelData → Prop) : Prop where
  -- NARROWED (deviation from the original): the backing store and the file contents are fixed.
  tables {k u : KernelData} : F k → u.tasks = k.tasks → u.spaces = k.spaces → u.current = k.current → u.hostFacts = k.hostFacts →
    u.backing = k.backing → u.fileSystem.contents = k.fileSystem.contents → F u
  sync {k : KernelData} (id : FileId) : F k → F (k.syncFile id)
  -- NARROWED (deviation from the original): a native file write.
  written {k : KernelData} (file : FileId) (pos : Nat) (bytes : List UInt8) : F k → F (k.writeFile file pos bytes)

/-- A native file write keeps the tasks and the selection. -/
theorem writeFile_tables (k : KernelData) (file : FileId) (pos : Nat) (bytes : List UInt8) :
    (k.writeFile file pos bytes).tasks = k.tasks ∧ (k.writeFile file pos bytes).current = k.current := by
  unfold KernelData.writeFile
  repeat' first
    | exact ⟨rfl, rfl⟩
    | exact ⟨(Handlers.syncFile _ file).tasks, (Handlers.syncFile _ file).current⟩
    | split

variable {F : KernelData → Prop} [rules : ExactWalk.BodyCore F] [edits : RegularEdits F]
variable {k : KernelData} {table : FileTable}

macro "exact_io_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact ExactWalk.read Walk.Reads.getState
  | with_reducible exact ExactWalk.read Walk.Reads.task
  | with_reducible exact ExactWalk.read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret (base := (ExactWalk.State _))
  | with_reducible apply Files.WriteActions.KernelKeeps.stop (base := (ExactWalk.State _))
  | with_reducible apply Files.WriteActions.KernelKeeps.branch (base := (ExactWalk.State _))
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

private theorem iovecs {k u : KernelData} {buffers : List Iovec} {bytes : List UInt8}
    (copied : writeIovecBytes k buffers bytes = some u) : StoreEdits k u := by
  induction buffers generalizing k bytes with
  | nil => cases copied; exact .refl _
  | cons b bs ih =>
    cases bytes with
    | nil => cases copied; exact .refl _
    | cons j js =>
      simp only [writeIovecBytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at copied
      obtain ⟨mid, copy, tail⟩ := copied
      exact (StoreEdits.copy copy).trans (ih tail)

omit rules in
private theorem offset {k id file} (h : ExactWalk.State F k) (found : k.openFiles.openFiles.get? id = some file) (n) :
    ExactWalk.State F (k.setOpenFileOffset id file n) :=
  ⟨edits.tables h.1 rfl rfl rfl rfl rfl rfl, ⟨h.2.1.root,h.2.1.init,h.2.1.actions⟩, VM.noKvm_setOpenFileOffset h.2.2.1 id file n (h.2.2.1.files id file found),h.2.2.2⟩

private theorem offsetAfter {u id file} (s : ExactWalk.State F k) (found : k.openFiles.openFiles.get? id = some file)
    (edit : StoreEdits k u) (n) : ExactWalk.State F (u.setOpenFileOffset id file n) := by
  apply offset (ExactWalk.stores s edit) _ n
  cases Procs.MemoryFrame.of_stores edit
  exact found

omit rules edits in
theorem map {α β} (f : α → β) {a : SysM α} (kept : ExactWalk.Keeps F a) :
    ExactWalk.Keeps F (f <$> a) := by
  intro ctx last out h ran
  rw [StateT.run_map] at ran
  cases one : a.run ctx with
  | error => rw [one] at ran; cases ran
  | ok pair =>
    obtain ⟨v, mid⟩ := pair
    rw [one] at ran
    cases ran
    exact kept h one

omit rules edits in
private theorem deviceGap (call : String) (metadata : FileMetadata) :
    ExactWalk.Keeps F (gapOnDeviceNodeOrDevtmpfsFile call metadata) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
  repeat' exact_io_step

omit rules edits in
private theorem readChoice (call : String) (position : TransferPosition) (k : KernelData)
    (context : ReadTransferContext) (regular : Option (ReadRegularContext k context)) :
    ExactWalk.Keeps F (readTransferChoice call position k context regular) := by
  unfold readTransferChoice
  repeat' exact_io_step

private theorem readEffect {table : FileTable} (s : ExactWalk.State F k)
    (context : Read.FileTarget.Context k table) (choice : Read.FileTarget.Choice k context) :
    ExactWalk.Keeps F (Read.effect k (.file context) choice) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact offsetAfter s context.openFilePresent (StoreEdits.copy (by assumption)) _)
    | (apply Files.WriteActions.KernelKeeps.effect; exact ExactWalk.stores s (StoreEdits.copy (by assumption)))
    | exact_io_step

theorem readFile {table : FileTable} (s : ExactWalk.State F k)
    (d : DescriptorContext k table) (space : AddressSpace) (buffer count : BitVec 64) :
    ExactWalk.Keeps F (Read.executeFile d space buffer count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible apply map
    | with_reducible apply readEffect s
    | with_reducible apply deviceGap
    | with_reducible apply Files.WriteActions.direct
    | with_reducible apply readChoice
    | with_reducible apply ExactWalk.read (Reads.access ..)
    | exact_io_step

omit rules edits in
theorem iovecsAccess (a : AddressSpace.Access) (buffers : List Iovec) (count : Nat) :
    ExactWalk.Keeps F (checkIovecsAccess a buffers count) := by
  induction buffers generalizing count with
  | nil => exact Files.WriteActions.KernelKeeps.ret _
  | cons buffer rest ih =>
    cases count with
    | zero => exact Files.WriteActions.KernelKeeps.ret _
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply ExactWalk.read (Reads.access ..) | with_reducible apply ih | exact_io_step

omit rules edits in
private theorem readvChoice {table : FileTable} (context : Readv.Context k table)
    (regular : Option (ReadIovecRegularContext k context.toTransfer)) :
    ExactWalk.Keeps F (Readv.Choice.read k context regular) := by
  unfold Readv.Choice.read
  repeat' exact_io_step

private theorem readvEffect {table : FileTable} (s : ExactWalk.State F k)
    (context : Readv.Context k table) (choice : Readv.Choice k context) :
    ExactWalk.Keeps F (Readv.effect k context choice) := by
  unfold Readv.effect
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact offsetAfter s context.openFilePresent (iovecs (by assumption)) _)
    | (apply Files.WriteActions.KernelKeeps.effect; exact ExactWalk.stores s (iovecs (by assumption)))
    | exact_io_step

theorem readvFile {table : FileTable} (s : ExactWalk.State F k)
    (d : DescriptorContext k table) (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) :
    ExactWalk.Keeps F (Readv.executeFile d space vector count) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first
    | with_reducible apply readvEffect s
    | with_reducible apply ExactWalk.read (Reads.importIovecs ..)
    | with_reducible apply deviceGap
    | with_reducible apply Files.WriteActions.direct
    | with_reducible apply iovecsAccess
    | with_reducible apply readvChoice
    | exact_io_step

private structure Stored (F : KernelData → Prop) (files : OpenFileTable) (k : KernelData) : Prop where
  state : ExactWalk.State F k
  opened : k.openFiles = files

omit rules in
-- NARROWED (deviation from the original): metadata updates only.
private theorem Stored.fs {files} (s : Stored F files k) (fs : FileSystem)
    (same : fs.contents = k.fileSystem.contents := by rfl) :
    Stored F files {k with fileSystem := fs} := ⟨⟨edits.tables s.state.1 rfl rfl rfl rfl rfl same, ⟨s.state.2.1.root,s.state.2.1.init,s.state.2.1.actions⟩, ⟨s.state.2.2.1.files,s.state.2.2.1.vms⟩, s.state.2.2.2⟩,s.opened⟩

omit rules edits in
private theorem Stored.fs0 {files} (s : Stored (fun _ => True) files k) (fs : FileSystem) (backing := k.backing) :
    Stored (fun _ => True) files {k with fileSystem := fs, backing} := ⟨⟨trivial, ⟨s.state.2.1.root,s.state.2.1.init,s.state.2.1.actions⟩, ⟨s.state.2.2.1.files,s.state.2.2.1.vms⟩, s.state.2.2.2⟩,s.opened⟩

omit rules edits in
private theorem Stored.sync0 {files} (s : Stored (fun _ => True) files k) (file : FileId) :
    Stored (fun _ => True) files (k.syncFile file) := by
  obtain ⟨_,_,opened,sockets,_,_⟩ := BssStep.syncFile_meta k file
  have q := Handlers.syncFile k file
  refine ⟨⟨trivial,(Handled.of_quiet q).ready s.state.2.1,
    ((DescriptorOps.refl s.state.2.2.1).syncFile _).free,?_⟩,opened.trans s.opened⟩
  intro id sk got
  apply s.state.2.2.2 id sk
  simpa only [KernelData.socket?,sockets] using got

omit rules edits in
private theorem written0 (s : ExactWalk.State (fun _ => True) k) (file pos bytes) :
    Stored (fun _ => True) k.openFiles (k.writeFile file pos bytes) := by
  have base := Stored.mk s (Eq.refl k.openFiles)
  unfold KernelData.writeFile
  repeat' first | exact base | exact base.fs0 _ _ | exact (base.fs0 _ _).sync0 _ | split

omit rules in
private theorem written (s : ExactWalk.State F k) (file pos bytes cred) :
    Stored F k.openFiles ((k.writeFile file pos bytes).removeFilePrivileges file cred) := by
  have w := written0 (k := k) ⟨trivial, s.2⟩ file pos bytes
  have kept := edits.written file pos bytes s.1
  exact ⟨⟨edits.tables kept rfl rfl rfl rfl rfl rfl, ⟨w.state.2.1.root,w.state.2.1.init,w.state.2.1.actions⟩,
    ⟨w.state.2.2.1.files,w.state.2.2.1.vms⟩, w.state.2.2.2⟩, w.opened⟩

omit rules in
private theorem Stored.offset {u : KernelData} {id file} (s : Stored F k.openFiles u)
    (found : k.openFiles.openFiles.get? id = some file) (n : Nat) : ExactWalk.State F (u.setOpenFileOffset id file n) :=
  ExactIO.offset s.state (s.opened ▸ found) n

omit edits in
private theorem signal : ExactWalk.Keeps F SendSignal.sendFileSizeSignal := by
  intro c last v h ran
  unfold SendSignal.sendFileSizeSignal at ran
  obtain ⟨id, mid, cur, r1⟩ := run_bind_ok (a := getCurrent) ran
  obtain ⟨t, c2, task, r2⟩ := run_bind_ok (a := getCurrentTask) r1
  obtain ⟨del, next, prep, r3⟩ := run_bind_ok (a := SendSignal.prepare id t Signal.SIGXFSZ Signal.SI_USER) r2
  have eq := io_prepare_kernel (Or.inr rfl) id t Signal.SI_USER _ _ _ prep
  have prior : ExactWalk.State F next.kernel := eq ▸ (run_getCurrentTask task).1 ▸ (run_getCurrent cur).1 ▸ h
  cases del with
  | dropped => cases r3; exact prior
  | fatal => cases r3; exact prior
  | queued info =>
    cases r3
    refine ⟨rules.queue id info prior.1, ⟨prior.2.1.root,?_,prior.2.1.actions⟩,
      ⟨prior.2.2.1.files,prior.2.2.1.vms⟩,prior.2.2.2⟩
    change ((next.kernel.modifyTask id (fun t => {t with pendingSignals := t.pendingSignals ++ [info]})).task? pid1).map Task.process = _
    rw [task?_modifyTask]
    split
    · subst id
      have init : (next.kernel.task? pid1).map Task.process = some .namespaceInit := prior.2.1.init
      cases been : next.kernel.task? pid1 <;> simpa only [been, Option.map_some, Option.map_none] using init
    · exact prior.2.1.init

omit rules in
private theorem writeEffect (s : ExactWalk.State F k) (ctx : Write.FileTarget.Context k table)
    (choice : Write.FileTarget.Choice k ctx) : ExactWalk.State F (Write.effect k (.file ctx) choice).kernel := by
  unfold Write.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Write.Targets `LinuxUser.Syscalls.Files.Write.FileTarget.effect))))
  repeat' (try dsimp only [Effect.returning]) <;> first
    | exact s
    | exact ((Stored.mk s rfl).fs _).state
    | exact (written s _ _ _ _).offset ctx.openFilePresent _
    | exact (written s _ _ _ _).state
    | split

theorem writeFile (s : ExactWalk.State F k) (d : DescriptorContext k table)
    (space : AddressSpace) (buf count : BitVec 64) : ExactWalk.Keeps F (Write.executeFile d space buf count) := by
  intro c last out h ran
  obtain ⟨_, _, post⟩ := Files.WriteActions.file_kernel_result (post := fun _ => (ExactWalk.State F))
    d space buf count signal (fun _ _ kept => kept) (fun _ _ _ => ((Stored.mk s rfl).fs _).state)
    (fun ctx _ _ choice => writeEffect s ctx choice) h ran
  exact post

omit rules in
private theorem writevEffect (s : ExactWalk.State F k) (ctx : Writev.FileTarget.Context k table)
    (choice : Writev.FileTarget.Choice k ctx) : ExactWalk.State F (Writev.effect k (.file ctx) choice).kernel := by
  unfold Writev.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Writev.Targets `LinuxUser.Syscalls.Files.Writev.FileTarget.effect))))
  repeat' (try dsimp only [Effect.returning]) <;> first
    | exact s
    | exact ((Stored.mk s rfl).fs _).state
    | exact (written s _ _ _ _).offset ctx.openFilePresent _
    | exact (written s _ _ _ _).state
    | split

private theorem refusal (s : ExactWalk.State F k) (call md cred file opened lim seals size pos n follows)
    (check : Nat → SysM Unit) (source : ∀ i, ExactWalk.Keeps F (check i)) :
    ExactWalk.Keeps F (writeRefusal? k call md cred file opened lim seals size pos n follows check) := by
  unfold writeRefusal?
  repeat' first
    | (apply KernelKeeps.effect; exact ((Stored.mk s rfl).fs _).state)
    | with_reducible exact source _
    | with_reducible apply KernelKeeps.holds
    | with_reducible apply KernelKeeps.before_seal
    | with_reducible apply KernelKeeps.size_refusal_with signal
    | exact_io_step

omit rules edits in
private theorem writevChoice (ctx : Writev.FileTarget.Context k table) :
    ExactWalk.Keeps F (Writev.Choice.read k (.file ctx)) := by
  unfold Writev.Choice.read Writev.FileTarget.Choice.read
  show ExactWalk.Keeps (α := Writev.FileTarget.Choice k ctx) F _
  unfold WriteError.read
  repeat' first | with_reducible apply KernelKeeps.holds | exact_io_step

theorem writevFile (s : ExactWalk.State F k) (d : DescriptorContext k table)
    (space : AddressSpace) (addr : BitVec 64) (n : BitVec 32) :
    ExactWalk.Keeps F (Writev.executeFile d space addr n) := by
  unfold Writev.executeFile requireUnsealedWrite WriteIovecKnownContext.refusal?
  repeat' first
    | with_reducible exact KernelKeeps.effect (writevEffect s _ _)
    | (with_reducible apply refusal s; intro _; apply iovecsAccess)
    | with_reducible apply writevChoice
    | with_reducible apply KernelKeeps.limit
    | with_reducible apply KernelKeeps.size_refusal_with signal
    | with_reducible apply Files.WriteActions.device
    | with_reducible apply Files.WriteActions.direct
    | with_reducible apply Files.WriteActions.immutable
    | with_reducible apply ExactWalk.read (Reads.importIovecs ..)
    | exact_io_step

end ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactIO
