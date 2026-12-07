import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.CopyFrame
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadHandlers

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.ReadOperations
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers Quiet.Handlers.Walk

private theorem effectCopy {k u : KernelData} {a bytes} (h : k.copyToUser a bytes = some u)
    {table} (file : Files.FileContext k table) (n : Nat) (v : BitVec 64) :
    TransferFrame k (Effect.returning v (u.setOpenFileOffset file.entry.openFileId file.openFile n)).kernel :=
  TransferFrame.copyOffset h file.openFilePresent n

private theorem effectIovec {k u : KernelData} {bufs bytes} (h : Files.writeIovecBytes k bufs bytes = some u)
    {table} (file : Files.FileContext k table) (n : Nat) (v : BitVec 64) :
    TransferFrame k (Effect.returning v (u.setOpenFileOffset file.entry.openFileId file.openFile n)).kernel :=
  TransferFrame.iovecOffset h file.openFilePresent n

private theorem effectIovecZero {k u : KernelData} {bufs bytes} (h : Files.writeIovecBytes k bufs bytes = some u)
    (v : BitVec 64) : TransferFrame k (Effect.returning v u).kernel := TransferFrame.iovec h

local macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| exact TransferFrame.refl _)

set_option maxHeartbeats 2200000 in
theorem regularRead {k kernel : KernelData} (prior : TransferFrame k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) s b c : From TransferFrame k (Files.Read.executeFile d s b c) := by
  unfold Files.Read.executeFile
  repeat' jwalk
  all_goals
    apply Walk.From.setKernel
    apply prior.trans
    first | apply effectCopy (by assumption) | exact TransferFrame.copy (by assumption)

set_option maxHeartbeats 2400000 in
theorem regularReadv {k kernel : KernelData} (prior : TransferFrame k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) s v c : From TransferFrame k (Files.Readv.executeFile d s v c) := by
  unfold Files.Readv.executeFile
  repeat' jwalk
  all_goals
    apply Walk.From.setKernel
    apply prior.trans
    first | apply effectIovec (by assumption) | apply effectIovecZero (by assumption)

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.ReadOperations
