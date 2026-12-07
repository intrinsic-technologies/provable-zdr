import ProvableZdr.Gate.Proof.Sub.KfFields.RetryWalk
import ProvableZdr.Gate.Proof.Machine.PrefixCore
import ProvableZdr.Gate.Proof.Machine.ProcessRegularWrite

namespace ProvableZdr.Gate.Proof.Sub.KfFields.FileIO
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame Fields.File7
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Walk
open Files.WriteActions (KernelKeeps)
/-- Changes performed by regular-file I/O outside the socket and pipe primitives. -/
class RegularEdits (F : KernelData → Prop) : Prop where
  tables {k u : KernelData} : F k → u.tasks = k.tasks → u.spaces = k.spaces → u.current = k.current → u.hostFacts = k.hostFacts → F u
  sync {k : KernelData} (id : FileId) : F k → F (k.syncFile id)

variable {F : KernelData → Prop} [rules : RetryWalk.BodyProperty F] [edits : RegularEdits F]
variable {k : KernelData} {table : FileTable}

macro "regular_io_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact RetryWalk.read Walk.Reads.getState
  | with_reducible exact RetryWalk.read Walk.Reads.task
  | with_reducible exact RetryWalk.read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret (base := (RetryWalk.State _))
  | with_reducible apply Files.WriteActions.KernelKeeps.stop (base := (RetryWalk.State _))
  | with_reducible apply Files.WriteActions.KernelKeeps.branch (base := (RetryWalk.State _))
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
private theorem offset {k id file} (h : RetryWalk.State F k) (found : k.openFiles.openFiles.get? id = some file) (n) :
    RetryWalk.State F (k.setOpenFileOffset id file n) :=
  ⟨edits.tables h.1 rfl rfl rfl rfl, ⟨h.2.1.root,h.2.1.init,h.2.1.actions⟩, VM.noKvm_setOpenFileOffset h.2.2.1 id file n (h.2.2.1.files id file found),h.2.2.2⟩

private theorem offsetAfter {u id file} (s : RetryWalk.State F k) (found : k.openFiles.openFiles.get? id = some file)
    (edit : StoreEdits k u) (n) : RetryWalk.State F (u.setOpenFileOffset id file n) := by
  apply offset (RetryWalk.stores s edit) _ n
  cases Procs.MemoryFrame.of_stores edit
  exact found

omit rules edits in
theorem map {α β} (f : α → β) {a : SysM α} (kept : RetryWalk.Keeps F a) :
    RetryWalk.Keeps F (f <$> a) := by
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
    RetryWalk.Keeps F (gapOnDeviceNodeOrDevtmpfsFile call metadata) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
  repeat' regular_io_step

omit rules edits in
private theorem readChoice (call : String) (position : TransferPosition) (k : KernelData)
    (context : ReadTransferContext) (regular : Option (ReadRegularContext k context)) :
    RetryWalk.Keeps F (readTransferChoice call position k context regular) := by
  unfold readTransferChoice
  repeat' regular_io_step

private theorem readEffect {table : FileTable} (s : RetryWalk.State F k)
    (context : Read.FileTarget.Context k table) (choice : Read.FileTarget.Choice k context) :
    RetryWalk.Keeps F (Read.effect k (.file context) choice) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact offsetAfter s context.openFilePresent (StoreEdits.copy (by assumption)) _)
    | (apply Files.WriteActions.KernelKeeps.effect; exact RetryWalk.stores s (StoreEdits.copy (by assumption)))
    | regular_io_step

theorem readFile {table : FileTable} (s : RetryWalk.State F k)
    (d : DescriptorContext k table) (space : AddressSpace) (buffer count : BitVec 64) :
    RetryWalk.Keeps F (Read.executeFile d space buffer count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible apply map
    | with_reducible apply readEffect s
    | with_reducible apply deviceGap
    | with_reducible apply Files.WriteActions.direct
    | with_reducible apply readChoice
    | with_reducible apply RetryWalk.read (Reads.access ..)
    | regular_io_step

omit rules edits in
theorem iovecsAccess (a : AddressSpace.Access) (buffers : List Iovec) (count : Nat) :
    RetryWalk.Keeps F (checkIovecsAccess a buffers count) := by
  induction buffers generalizing count with
  | nil => exact Files.WriteActions.KernelKeeps.ret _
  | cons buffer rest ih =>
    cases count with
    | zero => exact Files.WriteActions.KernelKeeps.ret _
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply RetryWalk.read (Reads.access ..) | with_reducible apply ih | regular_io_step

omit rules edits in
private theorem readvChoice {table : FileTable} (context : Readv.Context k table)
    (regular : Option (ReadIovecRegularContext k context.toTransfer)) :
    RetryWalk.Keeps F (Readv.Choice.read k context regular) := by
  unfold Readv.Choice.read
  repeat' regular_io_step

private theorem readvEffect {table : FileTable} (s : RetryWalk.State F k)
    (context : Readv.Context k table) (choice : Readv.Choice k context) :
    RetryWalk.Keeps F (Readv.effect k context choice) := by
  unfold Readv.effect
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact offsetAfter s context.openFilePresent (iovecs (by assumption)) _)
    | (apply Files.WriteActions.KernelKeeps.effect; exact RetryWalk.stores s (iovecs (by assumption)))
    | regular_io_step

theorem readvFile {table : FileTable} (s : RetryWalk.State F k)
    (d : DescriptorContext k table) (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) :
    RetryWalk.Keeps F (Readv.executeFile d space vector count) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first
    | with_reducible apply readvEffect s
    | with_reducible apply RetryWalk.read (Reads.importIovecs ..)
    | with_reducible apply deviceGap
    | with_reducible apply Files.WriteActions.direct
    | with_reducible apply iovecsAccess
    | with_reducible apply readvChoice
    | regular_io_step

private structure Stored (F : KernelData → Prop) (files : OpenFileTable) (k : KernelData) : Prop where
  state : RetryWalk.State F k
  opened : k.openFiles = files

omit rules in
private theorem Stored.fs {files} (s : Stored F files k) (fs : FileSystem) (backing := k.backing) :
    Stored F files {k with fileSystem := fs, backing} := ⟨⟨edits.tables s.state.1 rfl rfl rfl rfl, ⟨s.state.2.1.root,s.state.2.1.init,s.state.2.1.actions⟩, ⟨s.state.2.2.1.files,s.state.2.2.1.vms⟩, s.state.2.2.2⟩,s.opened⟩

omit rules in
private theorem Stored.sync {files} (s : Stored F files k) (file : FileId) : Stored F files (k.syncFile file) := by
  obtain ⟨_,_,opened,sockets,_,_⟩ := BssStep.syncFile_meta k file
  have q := Handlers.syncFile k file
  refine ⟨⟨edits.sync file s.state.1,(Handled.of_quiet q).ready s.state.2.1,
    ((DescriptorOps.refl s.state.2.2.1).syncFile _).free,?_⟩,opened.trans s.opened⟩
  intro id sk got
  apply s.state.2.2.2 id sk
  simpa only [KernelData.socket?,sockets] using got

omit rules in
private theorem written (s : RetryWalk.State F k) (file pos bytes cred) :
    Stored F k.openFiles ((k.writeFile file pos bytes).removeFilePrivileges file cred) := by
  have w : Stored F k.openFiles (k.writeFile file pos bytes) := by
    have base := Stored.mk s (Eq.refl k.openFiles)
    unfold KernelData.writeFile
    repeat' first | exact base | exact base.fs _ _ | exact (base.fs _ _).sync _ | split
  exact w.fs _

omit rules in
private theorem Stored.offset {u : KernelData} {id file} (s : Stored F k.openFiles u)
    (found : k.openFiles.openFiles.get? id = some file) (n : Nat) : RetryWalk.State F (u.setOpenFileOffset id file n) :=
  FileIO.offset s.state (s.opened ▸ found) n

omit edits in
private theorem signal : RetryWalk.Keeps F SendSignal.sendFileSizeSignal := by
  intro c last v h ran
  unfold SendSignal.sendFileSizeSignal at ran
  obtain ⟨id, mid, cur, r1⟩ := run_bind_ok (a := getCurrent) ran
  obtain ⟨t, c2, task, r2⟩ := run_bind_ok (a := getCurrentTask) r1
  obtain ⟨del, next, prep, r3⟩ := run_bind_ok (a := SendSignal.prepare id t Signal.SIGXFSZ Signal.SI_USER) r2
  have eq := io_prepare_kernel (Or.inr rfl) id t Signal.SI_USER _ _ _ prep
  have prior : RetryWalk.State F next.kernel := eq ▸ (run_getCurrentTask task).1 ▸ (run_getCurrent cur).1 ▸ h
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

private theorem writeEffect (s : RetryWalk.State F k) (ctx : Write.FileTarget.Context k table)
    (choice : Write.FileTarget.Choice k ctx) : RetryWalk.State F (Write.effect k (.file ctx) choice).kernel := by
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

theorem writeFile (s : RetryWalk.State F k) (d : DescriptorContext k table)
    (space : AddressSpace) (buf count : BitVec 64) : RetryWalk.Keeps F (Write.executeFile d space buf count) := by
  intro c last out h ran
  obtain ⟨_, _, post⟩ := Files.WriteActions.file_kernel_result (post := fun _ => (RetryWalk.State F))
    d space buf count signal (fun _ _ kept => kept) (fun _ _ _ => ((Stored.mk s rfl).fs _).state)
    (fun ctx _ _ choice => writeEffect s ctx choice) h ran
  exact post

private theorem writevEffect (s : RetryWalk.State F k) (ctx : Writev.FileTarget.Context k table)
    (choice : Writev.FileTarget.Choice k ctx) : RetryWalk.State F (Writev.effect k (.file ctx) choice).kernel := by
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

private theorem refusal (s : RetryWalk.State F k) (call md cred file opened lim seals size pos n follows)
    (check : Nat → SysM Unit) (source : ∀ i, RetryWalk.Keeps F (check i)) :
    RetryWalk.Keeps F (writeRefusal? k call md cred file opened lim seals size pos n follows check) := by
  unfold writeRefusal?
  repeat' first
    | (apply KernelKeeps.effect; exact ((Stored.mk s rfl).fs _).state)
    | with_reducible exact source _
    | with_reducible apply KernelKeeps.holds
    | with_reducible apply KernelKeeps.before_seal
    | with_reducible apply KernelKeeps.size_refusal_with signal
    | regular_io_step

omit rules edits in
private theorem writevChoice (ctx : Writev.FileTarget.Context k table) :
    RetryWalk.Keeps F (Writev.Choice.read k (.file ctx)) := by
  unfold Writev.Choice.read Writev.FileTarget.Choice.read
  show RetryWalk.Keeps (α := Writev.FileTarget.Choice k ctx) F _
  unfold WriteError.read
  repeat' first | with_reducible apply KernelKeeps.holds | regular_io_step

theorem writevFile (s : RetryWalk.State F k) (d : DescriptorContext k table)
    (space : AddressSpace) (addr : BitVec 64) (n : BitVec 32) :
    RetryWalk.Keeps F (Writev.executeFile d space addr n) := by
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
    | with_reducible apply RetryWalk.read (Reads.importIovecs ..)
    | regular_io_step

end ProvableZdr.Gate.Proof.Sub.KfFields.FileIO
