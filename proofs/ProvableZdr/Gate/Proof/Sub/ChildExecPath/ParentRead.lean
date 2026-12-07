import ProvableZdr.Gate.Proof.Sub.ChildExecPath.TransferFront
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentRegularRead
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentPipe
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentSocketIO
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files KernelFrame

namespace ParentState
variable {base k : KernelData}
local notation "Acts" => ParentAction (ParentState base)

private theorem driver_read {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (available : file.read? = some method) (request : TransferRequest) : Acts (method request) := by
  cases file <;> simp only [DriverFile.read?] at available <;> cases available
  exact ParentAction.ret _

private theorem readTarget {table} (h : ParentState base k) (d : DescriptorContext k table)
    (plain : Transfers.TransferTarget d.openFile.target) (space : AddressSpace) (buf count : BitVec 64) (valid : ReadBuffer d buf.toNat count.toNat) :
    Acts (FileOperations.read d space buf count valid) := by
  unfold FileOperations.read
  split <;> first
    | exact fileRead h d space buf count
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | apply pipeRead
    | apply ParentAction.gap
    | skip
  · unfold DriverFile.transferGap
    repeat' first | with_reducible apply driver_read (by assumption) | parent_buffer
  · split <;> first | apply ParentAction.ret | apply transfer_receive

theorem read_body {c : Context} (args : Read.Arguments) (h : ParentState base c.kernel) (targets : Transfers.CallerTargets c.kernel) :
    AtContext (ParentState base) c (Read.execute args) := by
  parent_transfer Read.execute using Transfers.checkedRead, (privconst%
    ProvableZdr.Gate.Proof.Machine.PrefixTransfers ProvableZdr.Gate.Proof.PrefixTransfers.checkRead_no_grew),
    readTarget, h, targets

end ParentState

/-- Driver release and any number of growth retries surround the measured
transfer body. The descriptor classification persists across every growth. -/
theorem transfer_handler {R : KernelData → Prop} {k nr raw answers cpu result}
    (op : RawArguments → SysM Outcome) (atNumber : catalog.lookup nr = some (fun a => growingStacks (op a)))
    (start : R k) (targets : Transfers.CallerTargets k) (free : ∀ {u}, R u → VM.NoKvm u)
    (grow : ∀ {u first count m}, R u → u.mappingAt? ⟨0⟩ ((first+count)*BackingStore.pageSize) = some m →
      R (StackGrowth.grow u ⟨0⟩ first count m.permissions m.kind))
    (keep : ∀ c : Context, R c.kernel → Transfers.CallerTargets c.kernel → AtContext R c (op raw))
    (ran : Syscalls.execute k nr raw answers cpu = .ok result) : R result.kernel := by
  apply Walk.dispatch_noKvm free atNumber _ ran
  intro last out body
  apply stack_retries_with (S := fun k => R k ∧ Transfers.CallerTargets k) (Q := fun _ k => R k)
    ⟨start,targets⟩ _ _ body
  · rintro c id a n rem m ⟨old,targets⟩ fail upper
    cases (keep c old targets).grew fail
    exact ⟨grow old upper,targets.grow _ _ _ _ _⟩
  · rintro c next v ⟨old,targets⟩ actual
    exact (keep c old targets).ok actual

theorem parent_read_handler {s : KernelState} {answers r} (mi : MachineInv s) (pk : ParentBssValid s.external)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 0)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ParentMemory s.external r.kernel := by
  rw [nr] at ran
  have initial := ParentState.start mi pk (pendingSyscall_lookup call).1
  exact (transfer_handler (fun a => Read.execute (.decode a)) rfl initial (KernelFrame.callerTargets mi call)
    (fun h => h.free) (fun h upper => h.grow upper) (fun _ => ParentState.read_body _) ran).memory

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
