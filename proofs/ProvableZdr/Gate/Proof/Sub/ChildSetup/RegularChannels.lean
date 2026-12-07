import ProvableZdr.Gate.Proof.Sub.ChildSetup.RetryResources
import ProvableZdr.Gate.Proof.Machine.ProcessRegularWrite

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.RegularChannels
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files KernelFrame Walk
open Files.WriteActions (KernelKeeps)
variable {base k : KernelData} {table : FileTable}
local notation "Rows" => RetryResources.StateAt base
local notation "Keeps" => KernelKeeps Rows

local macro "keepTables" : term => `(privconst% ProvableZdr.Gate.Proof.Sub.ChildSetup.RetryResources
  ProvableZdr.Gate.Proof.Sub.ChildSetup.RetryResources.tables)

theorem readOnly {α : Type} {act : SysM α} (read : Reads act) : Keeps act := fun h ran => read ran ▸ h

macro "channel_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact RegularChannels.readOnly Walk.Reads.getState
  | with_reducible exact RegularChannels.readOnly Walk.Reads.task
  | with_reducible exact RegularChannels.readOnly Walk.Reads.answer
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

private theorem changedOffset {id file inode} (h : Rows k) (found : k.openFiles.openFiles.get? id = some file)
    (regular : file.target = .file inode) (n : Nat) : Rows (k.setOpenFileOffset id file n) := by
  apply keepTables h (pipes := ?_)
  intro fd pipe p hit kind
  have ne : id ≠ fd := by
    rintro rfl
    cases Option.some.inj (found.symm.trans hit)
    cases regular.symm.trans kind
  change (k.openFiles.openFiles.insert id {file with offset := n})[fd]? = some pipe
  simpa [Std.TreeMap.getElem?_insert,ne] using hit

private structure Stored (base : KernelData) (files : OpenFileTable) (u : KernelData) : Prop where
  rows : RetryResources.StateAt base u
  opened : u.openFiles = files

private theorem Stored.fs {files} (s : Stored base files k) (fs : FileSystem) (backing := k.backing) :
    Stored base files {k with fileSystem := fs,backing} := ⟨keepTables s.rows (ready := ⟨s.rows.2.1.root,s.rows.2.1.init,s.rows.2.1.actions⟩) (sock := s.rows.2.2),s.opened⟩

private theorem Stored.memory {files u} (s : Stored base files k) (edits : Procs.MemoryFrame k u) :
    Stored base files u := by cases edits; exact ⟨keepTables s.rows (ready := ⟨s.rows.2.1.root,s.rows.2.1.init,s.rows.2.1.actions⟩) (sock := s.rows.2.2),s.opened⟩

private theorem Stored.fill {files} (s : Stored base files k) (file : FileId) (indices : List Nat) :
    Stored base files (k.fillHoles file indices) := by
  induction indices generalizing k with
  | nil => exact s
  | cons i tail ih =>
    unfold KernelData.fillHoles
    rw [List.foldl_cons]
    apply ih
    repeat' first | exact s | exact s.fs _ _ | split

private theorem Stored.sync {files} (s : Stored base files k) (file : FileId) : Stored base files (k.syncFile file) := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact s
  · split
    · exact (s.fill file _).memory (.update _ _ _ (funext fun _ => Std.TreeMap.contains_map))
    · exact s.fill file _

private theorem Stored.written {files} (s : Stored base files k) (file : FileId) (pos : Nat) (bytes : List UInt8) :
    Stored base files (k.writeFile file pos bytes) := by
  unfold KernelData.writeFile
  repeat' first | exact s | exact s.fs _ _ | exact (s.fs _ _).sync _ | split

private theorem Stored.offset {u id file inode} (s : Stored base k.openFiles u)
    (found : k.openFiles.openFiles.get? id = some file) (kind : file.target = .file inode) (n : Nat) :
    Rows (u.setOpenFileOffset id file n) := changedOffset s.rows (s.opened ▸ found) kind n

private theorem map {α β} (f : α → β) {act : SysM α} (kept : Keeps act) : Keeps (f <$> act) := by
  intro c u out h ran
  rw [StateT.run_map] at ran
  cases one : act.run c with
  | error => rw [one] at ran; cases ran
  | ok pair =>
    obtain ⟨v,m⟩ := pair
    rw [one] at ran
    cases ran
    exact kept h one

private theorem device (name : String) (md : FileMetadata) : Keeps (gapOnDeviceNodeOrDevtmpfsFile name md) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
  repeat' channel_step

/-- lean-x86: the `O_DIRECT` check before a regular-file transfer is a gap or nothing. -/
private theorem direct {kernel : KernelData} {table : FileTable} (call : String)
    (file : FileContext kernel table) : Keeps (gapOnDirectTransfer call file) := by
  unfold gapOnDirectTransfer
  repeat' channel_step

private theorem readEffect (s : Rows k) (ctx : Read.FileTarget.Context k table) (choice : Read.FileTarget.Choice k ctx) :
    Keeps (Read.effect k (.file ctx) choice) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply KernelKeeps.effect; exact ((Stored.mk s rfl).memory (.copy (by assumption))).offset ctx.openFilePresent ctx.targetIsFile _)
    | (apply KernelKeeps.effect; exact ((Stored.mk s rfl).memory (.copy (by assumption))).rows)
    | channel_step

/-- Advancing a regular file offset cannot advance a pipe description held
by the child. This also covers a short copy and the device-node error arm. -/
theorem readFile (s : Rows k) (d : DescriptorContext k table) (space : AddressSpace) (buffer count : BitVec 64) :
    Keeps (Read.executeFile d space buffer count) := by
  have choice (name : String) (pos : TransferPosition) (k : KernelData) (c : ReadTransferContext)
      (reg : Option (ReadRegularContext k c)) : Keeps (readTransferChoice name pos k c reg) := by
    unfold readTransferChoice
    repeat' channel_step
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible apply map
    | with_reducible apply readEffect s
    | with_reducible apply device
    | with_reducible apply direct
    | with_reducible apply choice
    | with_reducible apply readOnly (Reads.access ..)
    | channel_step

private theorem signal : Keeps SendSignal.sendFileSizeSignal := by
  intro c last v h ran
  unfold SendSignal.sendFileSizeSignal at ran
  obtain ⟨id,mid,cur,r1⟩ := run_bind_ok (a := getCurrent) ran
  obtain ⟨t,c2,task,r2⟩ := run_bind_ok (a := getCurrentTask) r1
  obtain ⟨del,next,prep,r3⟩ := run_bind_ok (a := SendSignal.prepare id t Signal.SIGXFSZ Signal.SI_USER) r2
  have eq := io_prepare_kernel (Or.inr rfl) id t Signal.SI_USER _ _ _ prep
  have prior : Rows next.kernel := eq ▸ (run_getCurrentTask task).1 ▸ (run_getCurrent cur).1 ▸ h
  cases del with
  | dropped | fatal => cases r3; exact prior
  | queued info =>
    cases r3
    refine ⟨prior.1.trans ((privconst% ProvableZdr.Gate.Proof.Sub.ChildSetup.ResourceDelivery
      ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerResources.modify) _ id _ (fun _ => rfl)),
      ⟨prior.2.1.root,?_,prior.2.1.actions⟩,prior.2.2⟩
    change ((next.kernel.modifyTask id (fun t => {t with pendingSignals := t.pendingSignals ++ [info]})).task? pid1).map Task.process = _
    rw [task?_modifyTask]
    split
    · subst id
      have init := prior.2.1.init
      cases been : next.kernel.task? pid1 <;> simpa only [been,Option.map_some,Option.map_none] using init
    · exact prior.2.1.init

private theorem writeEffect (s : Rows k) (ctx : Write.FileTarget.Context k table) (choice : Write.FileTarget.Choice k ctx) :
    Rows (Write.effect k (.file ctx) choice).kernel := by
  have written (file pos bytes cred) : Stored base k.openFiles ((k.writeFile file pos bytes).removeFilePrivileges file cred) :=
    ((Stored.mk s rfl).written file pos bytes).fs _
  unfold Write.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Write.Targets `LinuxUser.Syscalls.Files.Write.FileTarget.effect))))
  repeat' (try dsimp only [Effect.returning]) <;> first
    | exact s
    | exact ((Stored.mk s rfl).fs _).rows
    | exact (written _ _ _ _).offset ctx.openFilePresent ctx.targetIsFile _
    | exact (written _ _ _ _).rows
    | split

theorem writeFile (s : Rows k) (d : DescriptorContext k table) (space : AddressSpace) (buf count : BitVec 64) :
    Keeps (Write.executeFile d space buf count) := by
  intro c last out h ran
  obtain ⟨_,_,post⟩ := Files.WriteActions.file_kernel_result (post := fun _ => Rows)
    d space buf count signal (fun _ _ kept => kept) (fun _ _ _ => ((Stored.mk s rfl).fs _).rows)
    (fun ctx _ _ choice => writeEffect s ctx choice) h ran
  exact post

end ProvableZdr.Gate.Proof.Sub.ChildSetup.RegularChannels
