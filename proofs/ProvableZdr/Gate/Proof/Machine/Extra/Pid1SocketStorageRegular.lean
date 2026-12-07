import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketStorageCalls
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryRun
import ProvableZdr.Gate.Proof.Files.WriteActionHandler

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles.StorageRegular
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files Walk Transfers
open ProvableZdr.Gate.Proof.Files.WriteActions

variable {shape : BootStorage.DescriptorStorage}
local notation "Tracked" => BootStorage.DescriptorStorage.Holds shape
open BootStorage (DescriptorStorage)

local notation "Keeps" => KernelKeeps Tracked

theorem unchanged {α} {op : SysM α} (frame : Reads op) : Keeps op := fun h exec => frame exec ▸ h

theorem mapped {α β} (f : α → β) {op : SysM α} (body : Keeps op) : Keeps (f <$> op) := by
  intro c l v h ran
  rw [StateT.run_map] at ran
  cases act : op.run c with
  | error err => rw [act] at ran; contradiction
  | ok pair => obtain ⟨x,mid⟩ := pair; rw [act] at ran; cases ran; exact body h act

local macro "wait_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KernelKeeps.getState
  | with_reducible exact KernelKeeps.task
  | with_reducible exact KernelKeeps.answer
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

private theorem signal : Keeps SendSignal.sendFileSizeSignal := by
  intro c last out h ran
  unfold SendSignal.sendFileSizeSignal at ran
  obtain ⟨tid,c1,cur,tail⟩ := run_bind_ok (a := getCurrent) ran
  obtain ⟨task,c2,atTask,tail⟩ := run_bind_ok (a := getCurrentTask) tail
  obtain ⟨del,mid,prep,tail⟩ := run_bind_ok (a := SendSignal.prepare tid task Signal.SIGXFSZ Signal.SI_USER) tail
  have eq := io_prepare_kernel (Or.inr rfl) tid task Signal.SI_USER _ _ _ prep
  have old : Tracked mid.kernel := eq ▸ (run_getCurrentTask atTask).1 ▸ (run_getCurrent cur).1 ▸ h
  cases del with
  | dropped | fatal => cases tail; exact old
  | queued info =>
    cases tail
    exact old

private theorem writeFile {k : KernelData} (h : Tracked k) (file position bytes) :
    Tracked (k.writeFile file position bytes) := by
  unfold KernelData.writeFile
  repeat' first | exact h | (apply BootStorage.sync; exact h) | split

private theorem effect {k : KernelData} {table : FileTable} (old : Tracked k)
    (ctx : Write.FileTarget.Context k table) (choice : Write.FileTarget.Choice k ctx) :
    Tracked (Write.effect k (.file ctx) choice).kernel := by
  unfold Write.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Write.Targets `LinuxUser.Syscalls.Files.Write.FileTarget.effect))))
  repeat' (try dsimp only [Effect.returning]) <;> first
    | exact old
    | exact writeFile old _ _ _
    | split

theorem write {k : KernelData} {table : FileTable} (old : Tracked k)
    (d : DescriptorContext k table) (space : AddressSpace) (addr count : BitVec 64) :
    Keeps (Write.executeFile d space addr count) := by
  intro c last v h run
  obtain ⟨_,_,post⟩ := file_kernel_result (post := fun _ => Tracked) d space addr count signal
    (fun _ _ s => s) (fun _ _ _ => old) (fun ctx _ _ choice => effect old ctx choice) h run
  exact post

private theorem access (a : AddressSpace.Access) (buf : List Iovec) (n : Nat) : Keeps (checkIovecsAccess a buf n) := by
  induction buf generalizing n with
  | nil => simp only [checkIovecsAccess]; exact KernelKeeps.ret _
  | cons b bs ih =>
    cases n with
    | zero => simp only [checkIovecsAccess]; exact KernelKeeps.ret _
    | succ n => simp only [checkIovecsAccess]; repeat' first | with_reducible apply KernelKeeps.access | with_reducible apply ih | wait_walk

local macro "regular_wait" : tactic => `(tactic| first
  | with_reducible apply KernelKeeps.access
  | with_reducible apply KernelKeeps.holds
  | with_reducible apply KernelKeeps.before_seal
  | with_reducible apply KernelKeeps.size_refusal_with signal
  | with_reducible apply KernelKeeps.limit
  | with_reducible apply Files.WriteActions.device
  | with_reducible apply Files.WriteActions.unsealed
  | with_reducible apply access
  | with_reducible apply unchanged (Reads.importIovecs ..)
  | with_reducible apply mapped
  | wait_walk)

private theorem readChoice (call pos k ctx regular) : Keeps (readTransferChoice call pos k ctx regular) := by
  unfold readTransferChoice
  repeat' regular_wait

private theorem offsetCopy {k u : KernelData} (old : Tracked k) {addr bytes}
    (copy : k.copyToUser addr bytes = some u) (id f n) : Tracked (u.setOpenFileOffset id f n) :=
  show Tracked u from DescriptorStorage.memory old (.copy copy)

private theorem readEffect {k : KernelData} {table : FileTable} (old : Tracked k)
    (c : Read.FileTarget.Context k table) (ch : Read.FileTarget.Choice k c) : Keeps (Read.effect k (.file c) ch) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply KernelKeeps.effect; exact offsetCopy old (by assumption) _ _ _)
    | (apply KernelKeeps.effect; exact DescriptorStorage.memory old (.copy (by assumption)))
    | regular_wait

/-- lean-x86 `gapOnDirectTransfer`: a gap for an `O_DIRECT` regular description, else
nothing; the state is untouched. -/
private theorem direct {k : KernelData} {t : FileTable} (call : String) (file : FileContext k t) :
    Keeps (gapOnDirectTransfer call file) := by
  intro c last v h ran
  unfold gapOnDirectTransfer at ran
  split at ran
  · first | contradiction | cases ran | simp at ran
  · cases ran; exact h

theorem read {k : KernelData} {table : FileTable} (old : Tracked k) (d : DescriptorContext k table)
    (space : AddressSpace) (buffer count : BitVec 64) : Keeps (Read.executeFile d space buffer count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible apply readEffect old
    | with_reducible apply readChoice
    | with_reducible apply direct
    | regular_wait


end ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles.StorageRegular
