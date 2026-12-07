import ProvableZdr.Gate.Proof.Sub.Pid1Entries.CatalogMappings
import ProvableZdr.Gate.Proof.Machine.ProcessRegularRead
import ProvableZdr.Gate.Proof.Files.WriteActionHandler

namespace ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.Catalog
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Procs
open Syscalls.Files Walk
open Files.WriteActions (KernelKeeps)

variable {base k : KernelData}

private theorem reads {α} {op : SysM α} (quiet : Reads op) : KernelKeeps (Same base) op :=
  fun h ran => quiet ran ▸ h

local macro "file_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact reads Walk.Reads.getState
  | with_reducible exact reads Walk.Reads.task
  | with_reducible exact reads Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

theorem mapSame {α β} (f : α → β) {a : SysM α} (keep : KernelKeeps (Same base) a) :
    KernelKeeps (Same base) (f <$> a) := by
  intro ctx last out h ran
  rw [StateT.run_map] at ran
  cases one : a.run ctx with
  | error => rw [one] at ran; cases ran
  | ok pair =>
    obtain ⟨_, mid⟩ := pair
    rw [one] at ran
    cases ran
    exact keep h one

private theorem offsetCopy {u addr bs} (h : Same base k) (copied : k.copyToUser addr bs = some u) (id f n) :
    Same base (u.setOpenFileOffset id f n) := memory (u := u) h (MemoryFrame.copy copied)

private theorem offsetIovec {u addr bs} (h : Same base k) (copied : writeIovecBytes k addr bs = some u) (id f n) :
    Same base (u.setOpenFileOffset id f n) := memory (u := u) h (MemoryFrame.iovecs copied)

private theorem deviceGap (call : String) (metadata : FileMetadata) :
    KernelKeeps (Same base) (gapOnDeviceNodeOrDevtmpfsFile call metadata) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
  repeat' file_step

private theorem readChoice (call : String) (position : TransferPosition) (k : KernelData)
    (context : ReadTransferContext) (regular : Option (ReadRegularContext k context)) :
    KernelKeeps (Same base) (readTransferChoice call position k context regular) := by
  unfold readTransferChoice
  repeat' file_step

private theorem readEffect {table : FileTable} (s : Same base k)
    (context : Read.FileTarget.Context k table) (choice : Read.FileTarget.Choice k context) :
    KernelKeeps (Same base) (Read.effect k (.file context) choice) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact offsetCopy s (by assumption) _ _ _)
    | (apply Files.WriteActions.KernelKeeps.effect; exact memory s (MemoryFrame.copy (by assumption)))
    | file_step

theorem regularRead {table : FileTable} (s : Same base k)
    (d : DescriptorContext k table) (space : AddressSpace) (buffer count : BitVec 64) :
    KernelKeeps (Same base) (Read.executeFile d space buffer count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible apply mapSame
    | with_reducible apply readEffect s
    | with_reducible apply deviceGap
    | with_reducible apply Files.WriteActions.direct
    | with_reducible apply readChoice
    | with_reducible apply reads (Reads.access ..)
    | file_step

theorem iovecsAccess (a : AddressSpace.Access) (buffers : List Iovec) (count : Nat) :
    KernelKeeps (Same base) (checkIovecsAccess a buffers count) := by
  induction buffers generalizing count with
  | nil => exact Files.WriteActions.KernelKeeps.ret _
  | cons buffer rest ih =>
    cases count with
    | zero => exact Files.WriteActions.KernelKeeps.ret _
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply reads (Reads.access ..) | with_reducible apply ih | file_step

private theorem readvChoice {table : FileTable} (context : Readv.Context k table)
    (regular : Option (ReadIovecRegularContext k context.toTransfer)) :
    KernelKeeps (Same base) (Readv.Choice.read k context regular) := by
  unfold Readv.Choice.read
  repeat' file_step

private theorem readvEffect {table : FileTable} (s : Same base k)
    (context : Readv.Context k table) (choice : Readv.Choice k context) :
    KernelKeeps (Same base) (Readv.effect k context choice) := by
  unfold Readv.effect
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact offsetIovec s (by assumption) _ _ _)
    | (apply Files.WriteActions.KernelKeeps.effect; exact memory s (MemoryFrame.iovecs (by assumption)))
    | file_step

theorem regularReadv {table : FileTable} (s : Same base k)
    (d : DescriptorContext k table) (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) :
    KernelKeeps (Same base) (Readv.executeFile d space vector count) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first
    | with_reducible apply readvEffect s
    | with_reducible apply reads (Reads.importIovecs ..)
    | with_reducible apply deviceGap
    | with_reducible apply Files.WriteActions.direct
    | with_reducible apply iovecsAccess
    | with_reducible apply readvChoice
    | file_step

private theorem fileSizeSignal  : KernelKeeps (Same base) SendSignal.sendFileSizeSignal := by
  intro c last v held ran
  unfold SendSignal.sendFileSizeSignal at ran
  obtain ⟨id, mid, cur, r1⟩ := run_bind_ok (a := getCurrent) ran
  obtain ⟨t, c2, task, r2⟩ := run_bind_ok (a := getCurrentTask) r1
  obtain ⟨del, next, prep, r3⟩ := run_bind_ok (a := SendSignal.prepare id t Signal.SIGXFSZ Signal.SI_USER) r2
  have eq := io_prepare_kernel (Or.inr rfl) id t Signal.SI_USER _ _ _ prep
  have prior : Same base next.kernel := eq ▸ (run_getCurrentTask task).1 ▸ (run_getCurrent cur).1 ▸ held
  cases del <;> cases r3 <;> exact prior

private theorem written (k : KernelData) (file pos bytes) : Same k (k.writeFile file pos bytes) := by
  unfold KernelData.writeFile
  repeat' first | rfl | (apply sync <;> rfl) | split

private theorem writeEffect {k : KernelData} {table : FileTable} (ctx : Files.Write.FileTarget.Context k table)
    (choice : Files.Write.FileTarget.Choice k ctx) : Same k (Files.Write.effect k (.file ctx) choice).kernel := by
  unfold Files.Write.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Write.Targets `LinuxUser.Syscalls.Files.Write.FileTarget.effect))))
  repeat' (try dsimp only [Effect.returning]) <;> first | rfl | apply written | split

theorem regularWrite {k : KernelData} {table : FileTable} (d : Files.DescriptorContext k table)
    (space : AddressSpace) (buf count : BitVec 64) : KernelKeeps (Same k) (Files.Write.executeFile d space buf count) := by
  intro c last v old ran
  obtain ⟨_, _, post⟩ := Files.WriteActions.file_kernel_result (base := Same k) (post := fun _ u => Same k u)
    d space buf count fileSizeSignal (fun _ _ held => held) (fun _ _ _ => rfl)
    (fun ctx _ _ choice => writeEffect ctx choice) old ran
  exact post

end ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.Catalog
