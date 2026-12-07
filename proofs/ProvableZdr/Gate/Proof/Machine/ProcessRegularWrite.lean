import ProvableZdr.Gate.Proof.Machine.ProcessRegularRead
import ProvableZdr.Gate.Proof.Machine.ProcessStorage
import ProvableZdr.Gate.Proof.Files.WriteActionHandler

namespace ProvableZdr.Gate.Proof.Procs.TransferCall
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files Walk
open Retry (IOState Keeps)
open Files.WriteActions (KernelKeeps)

variable {origin k : KernelData} {tid child} {table : FileTable}

private structure Stored (files : OpenFileTable) (k : KernelData) (origin : KernelData) (tid : Tid)
    (child : Option Tid) : Prop where
  state : IOState origin tid child k
  opened : k.openFiles = files

private theorem Stored.fs {files} (s : Stored files k origin tid child) (fs : FileSystem)
    (backing := k.backing) : Stored files {k with fileSystem := fs, backing} origin tid child :=
  ⟨⟨s.state.handler.fileSystem _ _, s.state.current, s.state.off, s.state.sockets,
    s.state.descriptors.trans (.same s.state.descriptors.free), s.state.pipeKinds⟩, s.opened⟩

private theorem Stored.fill {files} (s : Stored files k origin tid child) (file : FileId) (indices : List Nat) :
    Stored files (k.fillHoles file indices) origin tid child := by
  induction indices generalizing k with
  | nil => exact s
  | cons i tail ih =>
    unfold KernelData.fillHoles
    rw [List.foldl_cons]
    apply ih
    repeat' first | exact s | exact s.fs _ _ | split

private theorem Stored.memory {files u} (s : Stored files k origin tid child) (m : MemoryFrame k u) :
    Stored files u origin tid child := ⟨s.state.memory m, by cases m; exact s.opened⟩

private theorem Stored.sync {files} (s : Stored files k origin tid child) (file : FileId) :
    Stored files (k.syncFile file) origin tid child := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact s
  · split
    · exact (s.fill file _).memory (.update _ _ _ (funext fun _ => Std.TreeMap.contains_map))
    · exact s.fill file _

private theorem Stored.write {files} (s : Stored files k origin tid child) (file : FileId)
    (pos : Nat) (bytes : List UInt8) : Stored files (k.writeFile file pos bytes) origin tid child := by
  unfold KernelData.writeFile
  repeat' first | exact s | exact s.fs _ _ | exact (s.fs _ _).sync _ | split

private theorem written (s : IOState origin tid child k) (file pos bytes cred) :
    Stored k.openFiles ((k.writeFile file pos bytes).removeFilePrivileges file cred) origin tid child :=
  ((Stored.mk s rfl).write file pos bytes).fs _

private theorem Stored.offset {u : KernelData} {id file} (s : Stored k.openFiles u origin tid child)
    (found : k.openFiles.openFiles.get? id = some file) (n : Nat) :
    IOState origin tid child (u.setOpenFileOffset id file n) := s.state.offset (s.opened ▸ found) n

private theorem signal : Keeps origin tid child SendSignal.sendFileSizeSignal := by
  intro c last v h ran
  unfold SendSignal.sendFileSizeSignal at ran
  obtain ⟨id, mid, cur, r1⟩ := run_bind_ok (a := getCurrent) ran
  obtain ⟨t, c2, task, r2⟩ := run_bind_ok (a := getCurrentTask) r1
  obtain ⟨del, next, prep, r3⟩ := run_bind_ok (a := SendSignal.prepare id t Signal.SIGXFSZ Signal.SI_USER) r2
  have eq := io_prepare_kernel (Or.inr rfl) id t Signal.SI_USER _ _ _ prep
  have prior : IOState origin tid child next.kernel := eq ▸ (run_getCurrentTask task).1 ▸ (run_getCurrent cur).1 ▸ h
  cases del with
  | dropped => cases r3; exact prior
  | fatal => cases r3; exact prior
  | queued info =>
    cases r3
    refine ⟨⟨prior.handler.facts.modifyTask_view _ _ (fun _ _ => rfl) (fun _ _ => .inr rfl),
      ⟨prior.handler.noKvm.files, prior.handler.noKvm.vms⟩,
      ⟨prior.handler.ready.root, ?_, prior.handler.ready.actions⟩, prior.handler.empty⟩,
      prior.current, prior.off, prior.sockets,
      prior.descriptors.modifyTask id (fun t => {t with pendingSignals := t.pendingSignals ++ [info]}) (fun _ => rfl), prior.pipeKinds⟩
    change ((next.kernel.modifyTask id (fun t => {t with pendingSignals := t.pendingSignals ++ [info]})).task? pid1).map Task.process = _
    rw [task?_modifyTask]
    split
    · subst id
      have init : (next.kernel.task? pid1).map Task.process = some .namespaceInit := prior.handler.ready.init
      cases been : next.kernel.task? pid1 <;> simpa only [been, Option.map_some, Option.map_none] using init
    · exact prior.handler.ready.init

private theorem writeEffect (s : IOState origin tid child k) (ctx : Write.FileTarget.Context k table)
    (choice : Write.FileTarget.Choice k ctx) : IOState origin tid child (Write.effect k (.file ctx) choice).kernel := by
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

theorem writeFile (s : IOState origin tid child k) (d : DescriptorContext k table)
    (space : AddressSpace) (buf count : BitVec 64) : Keeps origin tid child (Write.executeFile d space buf count) := by
  intro c last out h ran
  obtain ⟨_, _, post⟩ := Files.WriteActions.file_kernel_result (post := fun _ => IOState origin tid child)
    d space buf count signal (fun _ _ kept => kept) (fun _ _ _ => ((Stored.mk s rfl).fs _).state)
    (fun ctx _ _ choice => writeEffect s ctx choice) h ran
  exact post

private theorem writevEffect (s : IOState origin tid child k) (ctx : Writev.FileTarget.Context k table)
    (choice : Writev.FileTarget.Choice k ctx) : IOState origin tid child (Writev.effect k (.file ctx) choice).kernel := by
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

private theorem refusal (s : IOState origin tid child k) (call md cred file opened lim seals size pos n follows)
    (check : Nat → SysM Unit) (source : ∀ i, Keeps origin tid child (check i)) :
    Keeps origin tid child (writeRefusal? k call md cred file opened lim seals size pos n follows check) := by
  unfold writeRefusal?
  repeat' first
    | (apply KernelKeeps.effect; exact ((Stored.mk s rfl).fs _).state)
    | with_reducible exact source _
    | with_reducible apply KernelKeeps.holds
    | with_reducible apply KernelKeeps.before_seal
    | with_reducible apply KernelKeeps.size_refusal_with signal
    | retry_step

private theorem writevChoice (ctx : Writev.FileTarget.Context k table) :
    Keeps origin tid child (Writev.Choice.read k (.file ctx)) := by
  unfold Writev.Choice.read Writev.FileTarget.Choice.read
  show Keeps origin tid child (α := Writev.FileTarget.Choice k ctx) _
  unfold WriteError.read
  repeat' first | with_reducible apply KernelKeeps.holds | retry_step

theorem writevFile (s : IOState origin tid child k) (d : DescriptorContext k table)
    (space : AddressSpace) (addr : BitVec 64) (n : BitVec 32) :
    Keeps origin tid child (Writev.executeFile d space addr n) := by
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
    | with_reducible apply Retry.Keeps.read (Reads.importIovecs ..)
    | retry_step

end ProvableZdr.Gate.Proof.Procs.TransferCall
