import ProvableZdr.Gate.Proof.Machine.ProcessIO
import ProvableZdr.Gate.Proof.Machine.ProcessOpenFiles
import ProvableZdr.Gate.Proof.Files.WriteActionHandler

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files Walk

theorem MemoryFrame.iovecs {k u : KernelData} {buffers : List Iovec} {bytes : List UInt8}
    (ok : writeIovecBytes k buffers bytes = some u) : MemoryFrame k u := by
  induction buffers generalizing k bytes with
  | nil => cases ok; exact .refl _
  | cons buffer rest ih =>
    cases bytes with
    | nil => cases ok; exact .refl _
    | cons b bs =>
      simp only [writeIovecBytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
      obtain ⟨mid, copied, tail⟩ := ok
      exact (MemoryFrame.copy copied).trans (ih tail)

theorem Retry.IOState.offset {origin k : KernelData} {tid child file id}
    (h : IOState origin tid child k) (lookup : k.openFiles.openFiles.get? id = some file) (n : Nat) :
    IOState origin tid child (k.setOpenFileOffset id file n) := by
  refine ⟨h.handler.offset lookup n, h.current, h.off, h.sockets, h.descriptors.offset lookup n, fun fd => Eq.trans ?_ (h.pipeKinds fd)⟩
  simp only [Retry.pipeAt, KernelData.setOpenFileOffset, OpenFileTable.insert,
    Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
  split
  · rename_i eq
    obtain rfl : id = fd := Std.LawfulEqCmp.eq_of_compare eq
    simp only [Std.TreeMap.get?_eq_getElem?] at lookup
    rw [lookup]
    rfl
  · rfl

namespace TransferCall
open Retry

variable {origin k : KernelData} {tid child}

private theorem offsetAfter {u : KernelData} {id file} (h : IOState origin tid child k)
    (lookup : k.openFiles.openFiles.get? id = some file) (frame : MemoryFrame k u) (n : Nat) :
    IOState origin tid child (u.setOpenFileOffset id file n) := by
  apply (h.memory frame).offset _ n
  cases frame; exact lookup

theorem map {α β} (f : α → β) {a : SysM α} (kept : Keeps origin tid child a) :
    Keeps origin tid child (f <$> a) := by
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
    Keeps origin tid child (gapOnDeviceNodeOrDevtmpfsFile call metadata) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
  repeat' retry_step

private theorem readChoice (call : String) (position : TransferPosition) (k : KernelData)
    (context : ReadTransferContext) (regular : Option (ReadRegularContext k context)) :
    Keeps origin tid child (readTransferChoice call position k context regular) := by
  unfold readTransferChoice
  repeat' retry_step

private theorem readEffect {table : FileTable} (s : IOState origin tid child k)
    (context : Read.FileTarget.Context k table) (choice : Read.FileTarget.Choice k context) :
    Keeps origin tid child (Read.effect k (.file context) choice) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact offsetAfter s context.openFilePresent (MemoryFrame.copy (by assumption)) _)
    | (apply Files.WriteActions.KernelKeeps.effect; exact s.memory (MemoryFrame.copy (by assumption)))
    | retry_step

theorem readFile {table : FileTable} (s : IOState origin tid child k)
    (d : DescriptorContext k table) (space : AddressSpace) (buffer count : BitVec 64) :
    Keeps origin tid child (Read.executeFile d space buffer count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible apply map
    | with_reducible apply readEffect s
    | with_reducible apply deviceGap
    | with_reducible apply Files.WriteActions.direct
    | with_reducible apply readChoice
    | with_reducible apply Keeps.read (Reads.access ..)
    | retry_step

theorem iovecsAccess (a : AddressSpace.Access) (buffers : List Iovec) (count : Nat) :
    Keeps origin tid child (checkIovecsAccess a buffers count) := by
  induction buffers generalizing count with
  | nil => exact Files.WriteActions.KernelKeeps.ret _
  | cons buffer rest ih =>
    cases count with
    | zero => exact Files.WriteActions.KernelKeeps.ret _
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply Keeps.read (Reads.access ..) | with_reducible apply ih | retry_step

private theorem readvChoice {table : FileTable} (context : Readv.Context k table)
    (regular : Option (ReadIovecRegularContext k context.toTransfer)) :
    Keeps origin tid child (Readv.Choice.read k context regular) := by
  unfold Readv.Choice.read
  repeat' retry_step

private theorem readvEffect {table : FileTable} (s : IOState origin tid child k)
    (context : Readv.Context k table) (choice : Readv.Choice k context) :
    Keeps origin tid child (Readv.effect k context choice) := by
  unfold Readv.effect
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact offsetAfter s context.openFilePresent (MemoryFrame.iovecs (by assumption)) _)
    | (apply Files.WriteActions.KernelKeeps.effect; exact s.memory (MemoryFrame.iovecs (by assumption)))
    | retry_step

theorem readvFile {table : FileTable} (s : IOState origin tid child k)
    (d : DescriptorContext k table) (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) :
    Keeps origin tid child (Readv.executeFile d space vector count) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first
    | with_reducible apply readvEffect s
    | with_reducible apply Keeps.read (Reads.importIovecs ..)
    | with_reducible apply deviceGap
    | with_reducible apply Files.WriteActions.direct
    | with_reducible apply iovecsAccess
    | with_reducible apply readvChoice
    | retry_step

end TransferCall
end ProvableZdr.Gate.Proof.Procs
