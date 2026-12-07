import ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile
import ProvableZdr.Gate.Proof.Machine.ParentReadFirst
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorTransfers

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ParentSession
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket
open Extra.KernelStop Walk Transfers

/-- A first send can fault part way through its packet loop. The remaining
iterator keeps the initial open-file ID, including on the initial reset check.
The loop uses the packet invariant of `Machine/Extra/VsockRetryFile.lean`. -/
theorem send_first_file (it : SocketTransfer) : WaitInstalled (SendFile it.file) (Vsock.send it) := by
  have broken (n flags) : BlockEntry.NeverBlocks (Stream.brokenPipe n flags) := (privconst% ProvableZdr.Gate.Proof.ReplyCatalogBlockEntry ProvableZdr.Gate.Proof.BlockEntry.brokenNever) n flags
  have nonblock {out : Outcome} (ok : out ≠ .blocked) : WaitInstalled (SendFile it.file) (pure out) := by
    intro c last ran
    cases ran
    exact (ok rfl).elim
  have brokenTail (n flags) :
      WaitInstalled (SendFile it.file) (Stream.brokenPipe n flags >>= fun o => pure o) := by
    intro c last ran
    obtain ⟨v,mid,first,tail⟩ := run_bind_ok ran
    cases tail
    exact (broken n flags first).elim
  have base (space : Nat) : (privconst% ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile ProvableZdr.Gate.Proof.Extra.KernelStop.PacketState) it.file (none,it,space) := ⟨rfl,by intro h; cases h⟩
  unfold Vsock.send
  repeat' (try dsimp only) <;> first
    | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.returns _)
    | with_reducible apply WaitInstalled.impossible (broken ..)
    | with_reducible apply brokenTail
    | with_reducible refine (privconst% ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile ProvableZdr.Gate.Proof.Extra.KernelStop.WaitInstalled.after_range) _ _ _ _ (base _) (fun i a valid => ?_) (fun a valid => ?_)
    | (apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile ProvableZdr.Gate.Proof.Extra.KernelStop.Gives.ret); exact ⟨by exact valid.1,by decide⟩)
    | (apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile ProvableZdr.Gate.Proof.Extra.KernelStop.Gives.ret); exact ⟨by exact valid.1,by intro eq; contradiction⟩)
    | with_reducible refine (privconst% ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile ProvableZdr.Gate.Proof.Extra.KernelStop.Gives.bind) (fun _ => ?_)
    | (apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile ProvableZdr.Gate.Proof.Extra.KernelStop.waitingSend); exact valid.1)
    | (apply nonblock; intro eq; subst_vars; exact valid.2 (by simp_all))
    | with_reducible refine WaitInstalled.ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine WaitInstalled.bind (fun _ => ?_)
    | split

  all_goals first
    | exact nonblock ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile ProvableZdr.Gate.Proof.Extra.KernelStop.stopped_ne) _ _)
    | (apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile ProvableZdr.Gate.Proof.Extra.KernelStop.Gives.ret)
       constructor
       · exact valid.1
       · intro eq
         first | cases eq | exact ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile ProvableZdr.Gate.Proof.Extra.KernelStop.stopped_ne) _ _ (Option.some.inj eq)).elim)


private theorem transfer_first {ctx last : Context} (it : SocketTransfer)
    (sockets : OnlyVsockSockets ctx.kernel)
    (run : (Transfer.send it).run ctx = .ok (.blocked,last)) :
    ∃ tid t e w, last.kernel.current = some tid ∧ last.kernel.task? tid = some t ∧
      t.phase = .blocked e w ∧ SendFile it.file w := by
  unfold Transfer.send at run
  obtain ⟨⟨id,sock⟩,mid,held,rest⟩ := run_bind_ok run
  obtain ⟨rfl,st,kind⟩ := (privconst% ProvableZdr.Gate.Proof.ReplyCatalogBlockEntry
    ProvableZdr.Gate.Proof.BlockEntry.held_kind) _ sockets held
  dsimp only at rest
  -- lean-x86: `protocolState` has the one `.vsock` case, which `dsimp` may already reduce.
  try rw [kind] at rest
  try dsimp only at rest
  split at rest
  · first | cases rest | (obtain ⟨_,_,thrown,_⟩ := run_bind_ok rest; cases thrown)
  · exact send_first_file it rest

/-- Recover the actual open-file ID of the VSOCK write iterator after a
scalar write parks on its first dispatch, including stack-growth retries. -/
theorem socket_write_park {k : KernelData} {table raw answers cpu r} (d : DescriptorContext k table)
    (fd : (raw.arg1.setWidth 32).toNat = d.descriptor) (tabled : k.currentFileTable? = some table)
    {id : SocketId} (sock : d.openFile.target = .socket id) (sockets : OnlyVsockSockets k)
    (ran : Syscalls.execute k 1 raw answers cpu = .ok r) (blocked : r.outcome = .blocked) :
    ∃ tid t e w, r.kernel.current = some tid ∧ r.kernel.task? tid = some t ∧ t.phase = .blocked e w ∧
      SendFile d.entry.openFileId w := by
  let F := fun g : KernelData => g.currentFileTable? = some table ∧ g.openFiles = k.openFiles ∧ OnlyVsockSockets g
  obtain ⟨ctx,last,⟨_,files,opened,net⟩,body,kernel⟩ := blocked_catalog_body_at
    (op := fun raw => Write.execute (Write.Arguments.decode raw)) F ⟨tabled,rfl,sockets⟩
    (fun g sid st n pm kind h => by unfold StackGrowth.grow; split <;> exact h) rfl ran blocked
  unfold Write.execute at body
  have tail := run_get_bind body
  dsimp only at tail
  obtain ⟨tb,sp,actual,mid,found,number,base,tail⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ChildReadHandler ProvableZdr.Gate.Proof.ChildFds.read_front)
      tail (fun _ _ => BlockEntry.NeverBlocks.returns _)
  cases Option.some.inj (found.symm.trans files)
  have slot := actual.descriptorPresent
  rw [number] at slot
  change table.descriptors.get? (raw.arg1.setWidth 32).toNat = some actual.entry at slot
  rw [fd] at slot
  have sameEntry := Option.some.inj (slot.symm.trans d.descriptorPresent)
  have live := actual.openFilePresent
  rw [opened,sameEntry] at live
  have kind : actual.openFile.target = .socket id :=
    (Option.some.inj (live.symm.trans d.openFilePresent)) ▸ sock
  obtain ⟨test,start,checked,method⟩ := run_bind_ok tail
  have same := (checkedWrite _ _ _ _ checked).trans base
  cases test with
  | error er => cases method
  | ok access =>
    change (FileOperations.write actual sp raw.arg2 raw.arg3 access).run start = .ok (.blocked,last) at method
    unfold FileOperations.write at method
    split at method <;> first | (rename_i target; rw [kind] at target; contradiction) | skip
    rw [kernel,←sameEntry]
    exact transfer_first _ (same ▸ net) method

end ProvableZdr.Gate.Proof.Sub.KfFields.ParentSession
