import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvWalk

/-! # Regular-file `write`, `writev` and `readv` keep the events

The regular-file walks of `write`, `writev` and `readv` (and the iovec import) touch the kernel,
the answers and the user memory only. `SIGXFSZ` (`sendFileSizeSignal`) at most queues an entry:
its default action dumps core, so the send never runs `Exit.fatal`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open Contracts.Reply.HandlerEvents

namespace EvRegular

/-- lean-x86: optional leading answers are read with `peekError?`/`peekAnswer?` and
taken with `discard readAnswer`. -/
private theorem keepDiscard : KeepsEvents (discard readAnswer : SysM PUnit) := by
  rintro ⟨k,ans,log,failed,cpu⟩ v last ran
  cases ans <;> cases ran <;> rfl

theorem sizeSignal : KeepsEvents SendSignal.sendFileSizeSignal := by
  unfold SendSignal.sendFileSizeSignal
  repeat' first
    | (unfold SendSignal.prepare)
    | (unfold SendSignal.discardInitStop)
    | (unfold SendSignal.action)
    | (unfold SendSignal.ignored)
    | (unfold SendSignal.queueEntry)
    | (unfold SendSignal.QueueAllocation.read)
    | (unfold SendSignal.queue)
    | keep_walk

open LinuxUser.Syscalls.Files in
theorem iovecs (a : AddressSpace.Access) (bs : List Iovec) (n : Nat) :
    KeepsEvents (LinuxUser.Syscalls.Files.checkIovecsAccess a bs n) := by
  induction bs generalizing n with
  | nil => simp only [LinuxUser.Syscalls.Files.checkIovecsAccess]; exact keepPure _
  | cons b bs ih =>
    cases n with
    | zero => simp only [LinuxUser.Syscalls.Files.checkIovecsAccess]; exact keepPure _
    | succ n =>
      simp only [LinuxUser.Syscalls.Files.checkIovecsAccess]
      exact keepBind (keepAccess _ _ _) (fun _ => ih _)

open LinuxUser.Syscalls.Files in
theorem importIovecs (vector : BitVec 64) (count : Nat) : KeepsEvents (importUserIovecs vector count) := by
  have allocation : KeepsEvents (IovecAllocationChoice.read count) := by
    unfold IovecAllocationChoice.read
    repeat' first
      | with_reducible exact keepDiscard
      | (unfold LinuxUser.Syscalls.readLeadingError?)
      | (unfold LinuxUser.Syscalls.peekError?)
      | (unfold LinuxUser.Syscalls.peekAnswer?)
      | keep_walk
  have loop (n : Nat) (xs : List Iovec) : KeepsEvents (copyIovecs.loop vector.toNat n xs) := by
    induction n generalizing xs with
    | zero => exact keepPure _
    | succ n ih =>
      simp only [copyIovecs.loop]
      repeat' first
        | with_reducible apply ih
        | keep_walk
  unfold importUserIovecs
  repeat' first
    | with_reducible apply allocation
    | (unfold copyIovecs)
    | with_reducible apply loop
    | keep_walk

/-- The steps of a regular-file walk. -/
local macro "reg_walk" : tactic => `(tactic| first
  | with_reducible apply sizeSignal
  | with_reducible apply iovecs
  | with_reducible apply importIovecs
  | (unfold LinuxUser.Syscalls.Files.gapOnDeviceNodeOrDevtmpfsFile)
  | (unfold LinuxUser.Syscalls.Files.limitRefusal?)
  | (unfold LinuxUser.Syscalls.Files.writeRefusal?)
  | (unfold LinuxUser.Syscalls.Files.WriteKnownContext.refusal?)
  | (unfold LinuxUser.Syscalls.Files.WriteIovecKnownContext.refusal?)
  | (unfold LinuxUser.Syscalls.Files.requireUnsealedWrite)
  | (unfold LinuxUser.Syscalls.Files.writeTransferChoice)
  | (unfold LinuxUser.Syscalls.Files.readTransferChoice)
  | (unfold LinuxUser.Syscalls.Files.WriteError.readAtFileSizeLimit)
  | (unfold LinuxUser.Syscalls.Files.WriteError.readBeforeSizeCeiling)
  | (unfold LinuxUser.Syscalls.Files.WriteError.readBeforeSeal)
  | (unfold LinuxUser.Syscalls.Files.WriteError.read)
  | (unfold LinuxUser.Syscalls.Files.failAtFileSizeLimit)
  | (unfold LinuxUser.Syscalls.Files.gapOnDirectTransfer)
  | (unfold LinuxUser.Syscalls.Files.immutableRefusal?)
  | (unfold LinuxUser.Syscalls.readLeadingError?)
  | (unfold LinuxUser.Syscalls.peekError?)
  | (unfold LinuxUser.Syscalls.peekAnswer?)
  | with_reducible exact keepDiscard
  | keep_walk)

set_option maxHeartbeats 4000000 in
theorem write {k : KernelData} {table : FileTable} (d : LinuxUser.Syscalls.Files.DescriptorContext k table)
    (space : AddressSpace) (buf count : BitVec 64) :
    KeepsEvents (LinuxUser.Syscalls.Files.Write.executeFile d space buf count) := by
  unfold LinuxUser.Syscalls.Files.Write.executeFile
  repeat' reg_walk

set_option maxHeartbeats 1000000 in
private theorem writevChoice {k : KernelData} {table : FileTable}
    (c : LinuxUser.Syscalls.Files.Writev.FileTarget.Context k table) :
    KeepsEvents (LinuxUser.Syscalls.Files.Writev.Choice.read k (.file c)) := by
  unfold LinuxUser.Syscalls.Files.Writev.Choice.read LinuxUser.Syscalls.Files.Writev.FileTarget.Choice.read
  show KeepsEvents (α := LinuxUser.Syscalls.Files.Writev.FileTarget.Choice k c) _
  repeat' reg_walk

set_option maxHeartbeats 4000000 in
theorem writev {k : KernelData} {table : FileTable} (d : LinuxUser.Syscalls.Files.DescriptorContext k table)
    (space : AddressSpace) (addr : BitVec 64) (n : BitVec 32) :
    KeepsEvents (LinuxUser.Syscalls.Files.Writev.executeFile d space addr n) := by
  unfold LinuxUser.Syscalls.Files.Writev.executeFile
  repeat' first
    | with_reducible apply writevChoice
    | reg_walk

set_option maxHeartbeats 4000000 in
theorem readv {k : KernelData} {table : FileTable} (d : LinuxUser.Syscalls.Files.DescriptorContext k table)
    (space : AddressSpace) (addr : BitVec 64) (n : BitVec 32) :
    KeepsEvents (LinuxUser.Syscalls.Files.Readv.executeFile d space addr n) := by
  unfold LinuxUser.Syscalls.Files.Readv.executeFile
  repeat' first
    | (unfold LinuxUser.Syscalls.Files.Readv.Choice.read)
    | (unfold LinuxUser.Syscalls.Files.Readv.effect)
    | (unfold LinuxUser.Syscalls.Files.ReadIovecRegularContext.checkDestination)
    | reg_walk

end EvRegular

end ProvableZdr.Gate.Proof.KfSigkill
