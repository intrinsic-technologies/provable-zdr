import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketStorageIO
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketStorageRegular

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles.StorageTransfers
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Walk Transfers
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket Files.WriteActions

variable {shape : BootStorage.DescriptorStorage}
local notation "Tracked" => BootStorage.DescriptorStorage.Holds shape
open BootStorage (DescriptorStorage)

local notation "Preserves" => KernelKeeps (StorageIO.State shape)

private theorem fromRead {α : Type} {op : SysM α} (unchanged : Reads op) : Preserves op :=
  fun h act => unchanged act ▸ h

local macro "io_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KernelKeeps.getState
  | with_reducible exact KernelKeeps.task
  | with_reducible exact KernelKeeps.answer
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

/-- lean-x86's VSOCK-only receive: `addressed` (the caller asks for the source) is a gap. -/
private theorem socketReceive (it : SocketTransfer) (addressed : Bool) :
    Preserves (Transfer.receive it addressed) := by
  intro c l out h run
  unfold Transfer.receive at run
  obtain ⟨⟨id,sock⟩,mid,held,tail⟩ := run_bind_ok run
  obtain ⟨rfl,st,kind⟩ := Files.held_socket_protocol h.2.2 held
  dsimp only at tail
  try simp only [kind] at tail
  suffices act : Preserves _ from act h tail
  repeat' first | with_reducible apply StorageIO.receive | with_reducible apply fromRead (Reads.errors _) | io_walk

/-- lean-x86's VSOCK-only send: an addressed or flagged send is a gap. -/
private theorem socketSend (it : SocketTransfer) (addressed : Bool) :
    Preserves (Transfer.send it addressed) := by
  intro c l out h run
  unfold Transfer.send at run
  obtain ⟨⟨id,sock⟩,mid,held,tail⟩ := run_bind_ok run
  obtain ⟨rfl,st,kind⟩ := Files.held_socket_protocol h.2.2 held
  dsimp only at tail
  try simp only [kind] at tail
  suffices act : Preserves _ from act h tail
  repeat' first | with_reducible apply StorageIO.send | with_reducible apply fromRead (Reads.errors _) | io_walk

private theorem driverRead {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.read? = some method) (request : TransferRequest) : KernelKeeps (Tracked) (method request) := by
  cases file <;> simp only [DriverFile.read?] at found <;> cases found
  exact KernelKeeps.ret _

private theorem driverWrite {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.write? = some method) (request : TransferRequest) : KernelKeeps (Tracked) (method request) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  exact KernelKeeps.ret _

private theorem readTarget {k : KernelData} {table : FileTable} (saved : Tracked k)
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace)
    (buf : BitVec 64) (count : BitVec 64) (access : ReadBuffer d buf.toNat count.toNat)
    {c last : Context} {out} (m : (StorageIO.State shape) c.kernel)
    (ran : (FileOperations.read d space buf count access).run c = .ok (out,last)) : Tracked last.kernel := by
  unfold FileOperations.read at ran
  split at ran <;> first
    | exact StorageRegular.read saved d space buf count m.1 ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | exact (StorageIO.firstPipeRead _ _ _ _ _ m ran).1
    | exact (socketReceive _ _ m ran).1
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : KernelKeeps (Tracked) _ from act m.1 ran
    repeat' first
      | with_reducible apply driverRead (by assumption)
      | with_reducible apply StorageRegular.mapped
      | with_reducible apply StorageRegular.unchanged (Reads.importIovecs ..)
      | io_walk
  · split at ran
    · cases ran; exact m.1
    · exact (socketReceive _ _ m ran).1

private theorem writeTarget {k : KernelData} {table : FileTable} (saved : Tracked k)
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace)
    (buf : BitVec 64) (count : BitVec 64) (access : WriteBuffer d buf.toNat count.toNat)
    {c last : Context} {out} (m : (StorageIO.State shape) c.kernel)
    (ran : (FileOperations.write d space buf count access).run c = .ok (out,last)) : Tracked last.kernel := by
  unfold FileOperations.write at ran
  split at ran <;> first
    | exact StorageRegular.write saved d space buf count m.1 ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | exact (StorageIO.firstPipeWrite _ _ _ _ _ m ran).1
    | exact (socketSend _ _ m ran).1
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : KernelKeeps (Tracked) _ from act m.1 ran
    repeat' first
      | with_reducible apply driverWrite (by assumption)
      | with_reducible apply StorageRegular.mapped
      | with_reducible apply StorageRegular.unchanged (Reads.importIovecs ..)
      | io_walk

private abbrev TransferInput (shape : DescriptorStorage) (k : KernelData) := StorageIO.State shape k ∧ CallerTargets k

local notation "Inputs" => TransferInput shape

private theorem grow {k : KernelData} (h : Inputs k) (id a n p kind) :
    Inputs (StackGrowth.grow k id a n p kind) := by
  refine ⟨⟨DescriptorStorage.grow h.1.1 id a n p kind, (Handled.of_quiet (Quiet.grow ..)).ready h.1.2.1,?_⟩,
    h.2.grow id a n p kind⟩
  unfold StackGrowth.grow; split <;> exact h.1.2.2

private theorem readBody (args : Read.Arguments) {ctx last : Context} {out} (h : Inputs ctx.kernel)
    (run : (Read.execute args).run ctx = .ok (out,last)) : Tracked last.kernel := by
  unfold Read.execute at run
  have body := run_get_bind run
  dsimp only at body
  obtain ⟨table,space,d,mid,found,same,body⟩ := front body
  have prior : Inputs mid.kernel := same ▸ h
  cases d with
  | none => cases body; exact prior.1.1
  | some d =>
    dsimp only at body
    obtain ⟨checked,c,check,tail⟩ := run_bind_ok body
    have after : Inputs c.kernel := checkedRead _ _ _ _ check ▸ prior
    cases checked <;> dsimp only at tail
    · cases tail; exact after.1.1
    · exact readTarget h.1.1 d (h.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent)
        space _ _ _ after.1 tail

private theorem writeBody (args : Write.Arguments) {ctx last : Context} {out} (h : Inputs ctx.kernel)
    (run : (Write.execute args).run ctx = .ok (out,last)) : Tracked last.kernel := by
  unfold Write.execute at run
  have body := run_get_bind run
  dsimp only at body
  obtain ⟨table,space,d,mid,found,same,body⟩ := front body
  have prior : Inputs mid.kernel := same ▸ h
  cases d with
  | none => cases body; exact prior.1.1
  | some d =>
    dsimp only at body
    obtain ⟨checked,c,check,tail⟩ := run_bind_ok body
    have after : Inputs c.kernel := checkedWrite _ _ _ _ check ▸ prior
    cases checked <;> dsimp only at tail
    · cases tail; exact after.1.1
    · exact writeTarget h.1.1 d (h.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent)
        space _ _ _ after.1 tail

theorem transfer {s : KernelState} {tid answers r} (mi : MachineInv s) (prior : Tracked s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : Tracked r.kernel := by
  have old : Inputs s.external := ⟨⟨prior,.of_process mi.pid1.pid1Process mi.defaultActions,mi.sockets⟩,
    ChildCases.callerTargets mi call⟩
  have run (op : RawArguments → SysM Outcome) (n : BitVec 64)
      (site : catalog.lookup n = some (fun raw => growingStacks (op raw)))
      (body : ∀ {c l : Context} {out}, Inputs c.kernel →
        (op (Engine.syscallArguments call.entry.context)).run c = .ok (out,l) → Tracked l.kernel)
      (exec : Syscalls.execute s.external n (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
      Tracked r.kernel := by
    apply BootStorage.dispatch site _ exec
    intro last out accepted
    exact Contracts.Sink.growing_stacks_preserves _ Inputs Tracked
      (fun _ _ _ => body) (fun _ a b c d e h => grow h a b c d e) old accepted
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n
  · rw [show Engine.syscallNumber call.entry.context = 0 from BitVec.eq_of_toNat_eq n] at ran
    exact run (fun a => Read.execute (.decode a)) _ rfl (readBody _) ran
  · rw [show Engine.syscallNumber call.entry.context = 1 from BitVec.eq_of_toNat_eq n] at ran
    exact run (fun a => Write.execute (.decode a)) _ rfl (writeBody _) ran

end ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles.StorageTransfers
