import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentRead
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentRegularWrite

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files KernelFrame

namespace FileState
variable {base k : KernelData}
local notation "Acts" => ParentAction (FileState base)

private theorem driver_write {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (available : file.write? = some method) (request : TransferRequest) : Acts (method request) := by
  cases file <;> simp only [DriverFile.write?] at available <;> cases available
  exact ParentAction.ret _

private theorem writeTarget {table} (h : FileState base k) (d : DescriptorContext k table)
    (plain : Transfers.TransferTarget d.openFile.target) (space : AddressSpace) (buf count : BitVec 64)
    (valid : WriteBuffer d buf.toNat count.toNat) : Acts (FileOperations.write d space buf count valid) := by
  unfold FileOperations.write
  split <;> first
    | exact fileWrite h d space buf count
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact lift (ParentState.pipeWrite ..)
    | exact lift (ParentState.transfer_send ..)
    | apply ParentAction.gap
    | skip
  unfold DriverFile.transferGap
  repeat' first | with_reducible apply driver_write (by assumption) | parent_buffer

theorem write_body {c : Context} (args : Write.Arguments) (h : FileState base c.kernel) (targets : Transfers.CallerTargets c.kernel) :
    AtContext (FileState base) c (Write.execute args) := by
  parent_transfer Write.execute using Transfers.checkedWrite, (privconst%
    ProvableZdr.Gate.Proof.Machine.PrefixTransfers ProvableZdr.Gate.Proof.PrefixTransfers.checkWrite_no_grew),
    writeTarget, h, targets

end FileState

theorem parent_write_handler {s : KernelState} {answers r} (mi : MachineInv s) (pk : ParentBssValid s.external)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ParentFileMemory s.external r.kernel := by
  rw [nr] at ran
  have initial := FileState.from_parent (ParentState.start mi pk (pendingSyscall_lookup call).1)
  exact (transfer_handler (fun a => Write.execute (.decode a)) rfl initial (KernelFrame.callerTargets mi call)
    (fun h => h.now.free) (fun h upper => h.grow upper) (fun _ => FileState.write_body _) ran).memory

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
