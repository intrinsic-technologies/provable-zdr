import ProvableZdr.Gate.Proof.Sub.ChildSetup.RegularChannels
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentWrite

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.TransferChannels
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket
open KernelFrame Walk ChildExecPath
open Files.WriteActions (KernelKeeps)
variable {base k : KernelData} {table : FileTable}
local notation "Rows" => RetryResources.StateAt base
local notation "Keeps" => KernelKeeps Rows

private theorem socketReceive (it : SocketTransfer) (addressed : Bool) : Keeps (Transfer.receive it addressed) := by
  intro c last out h ran
  unfold Transfer.receive at ran
  obtain ⟨⟨id,sock⟩,mid,held,tail⟩ := run_bind_ok ran
  obtain ⟨rfl,st,kind⟩ := Files.held_socket_protocol h.2.2 held
  dsimp only at tail
  try simp only [kind] at tail
  apply (show Keeps _ from ?_) h tail
  repeat' first
    | with_reducible apply RetryResources.receive
    | with_reducible apply RegularChannels.readOnly (Reads.errors _)
    | channel_step

private theorem socketSend (it : SocketTransfer) (addressed : Bool) : Keeps (Transfer.send it addressed) := by
  intro c last out h ran
  unfold Transfer.send at ran
  obtain ⟨⟨id,sock⟩,mid,held,tail⟩ := run_bind_ok ran
  obtain ⟨rfl,st,kind⟩ := Files.held_socket_protocol h.2.2 held
  dsimp only at tail
  try simp only [kind] at tail
  apply (show Keeps _ from ?_) h tail
  repeat' first
    | with_reducible apply RetryResources.send
    | with_reducible apply RegularChannels.readOnly (Reads.errors _)
    | channel_step

private theorem pipeRead (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buf count : BitVec 64) :
    Keeps (Pipe.read file opened id buf count) := by
  unfold Pipe.read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first
    | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Sub.ChildSetup.RetryResources ProvableZdr.Gate.Proof.Sub.ChildSetup.RetryResources.readPass)
    | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Sub.ChildSetup.RetryResources ProvableZdr.Gate.Proof.Sub.ChildSetup.RetryResources.pipeOf)
    | channel_step

private theorem pipeWrite (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buf count : BitVec 64) :
    Keeps (Pipe.write file opened id buf count) := by
  unfold Pipe.write
  dsimp only
  split
  · exact KernelKeeps.ret _
  · exact (privconst% ProvableZdr.Gate.Proof.Sub.ChildSetup.RetryResources ProvableZdr.Gate.Proof.Sub.ChildSetup.RetryResources.writePass) file opened id _ _ 0 true

private theorem driverRead {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.read? = some method) (request : TransferRequest) : Keeps (method request) := by
  cases file <;> simp only [DriverFile.read?] at found <;> cases found
  exact KernelKeeps.ret _

private theorem driverWrite {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.write? = some method) (request : TransferRequest) : Keeps (method request) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  exact KernelKeeps.ret _

private theorem readTarget (h : Rows k) (d : DescriptorContext k table)
    (plain : Transfers.TransferTarget d.openFile.target) (space : AddressSpace) (buffer count : BitVec 64)
    (access : ReadBuffer d buffer.toNat count.toNat) : Keeps (FileOperations.read d space buffer count access) := by
  unfold FileOperations.read
  split <;> first
    | exact RegularChannels.readFile h d space buffer count
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | apply pipeRead
    | exact KernelKeeps.stop _
    | skip
  · unfold DriverFile.transferGap
    repeat' first | with_reducible apply driverRead (by assumption) | channel_step
  · split <;> first | exact KernelKeeps.ret _ | apply socketReceive

private theorem writeTarget (h : Rows k) (d : DescriptorContext k table)
    (plain : Transfers.TransferTarget d.openFile.target) (space : AddressSpace) (buffer count : BitVec 64)
    (access : WriteBuffer d buffer.toNat count.toNat) : Keeps (FileOperations.write d space buffer count access) := by
  unfold FileOperations.write
  split <;> first
    | exact RegularChannels.writeFile h d space buffer count
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | apply pipeWrite
    | apply socketSend
    | exact KernelKeeps.stop _
    | skip
  unfold DriverFile.transferGap
  repeat' first | with_reducible apply driverWrite (by assumption) | channel_step

private theorem readBody (args : Read.Arguments) {c last : Context} {out} (h : Rows c.kernel)
    (targets : Transfers.CallerTargets c.kernel) (ran : (Read.execute args).run c = .ok (out,last)) : Rows last.kernel := by
  unfold Read.execute at ran
  have body := Transfers.run_get_bind ran
  dsimp only at body
  obtain ⟨tab,space,d,mid,found,same,body⟩ := Transfers.front body
  have prior : Rows mid.kernel := same ▸ h
  cases d with
  | none => cases body; exact prior
  | some d =>
    have plain := targets tab d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked,c,check,body⟩ := run_bind_ok body
    have after_ : Rows c.kernel := (Transfers.checkedRead _ _ _ _ check) ▸ prior
    cases checked <;> dsimp only at body
    · cases body; exact after_
    · exact readTarget h d plain space _ _ _ after_ body

private theorem writeBody (args : Write.Arguments) {c last : Context} {out} (h : Rows c.kernel)
    (targets : Transfers.CallerTargets c.kernel) (ran : (Write.execute args).run c = .ok (out,last)) : Rows last.kernel := by
  unfold Write.execute at ran
  have body := Transfers.run_get_bind ran
  dsimp only at body
  obtain ⟨tab,space,d,mid,found,same,body⟩ := Transfers.front body
  have prior : Rows mid.kernel := same ▸ h
  cases d with
  | none => cases body; exact prior
  | some d =>
    have plain := targets tab d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked,c,check,body⟩ := run_bind_ok body
    have after_ : Rows c.kernel := (Transfers.checkedWrite _ _ _ _ check) ▸ prior
    cases checked <;> dsimp only at body
    · cases body; exact after_
    · exact writeTarget h d plain space _ _ _ after_ body

private theorem grow {k} (h : Rows k) (id a n perm kind) : Rows (StackGrowth.grow k id a n perm kind) := by
  unfold StackGrowth.grow
  split <;> exact ⟨h.1.trans ⟨rfl,rfl,fun _ => rfl,fun _ _ _ x _ => x⟩,⟨h.2.1.root,h.2.1.init,h.2.1.actions⟩,h.2.2⟩

/-- PID 1's initial scalar read and write preserve its child's actual pipe
descriptions across stack retries, short copies, blocking and signal delivery. -/
theorem transfer {s : KernelState} {answers r} (mi : MachineInv s) (pk : ParentBssValid s.external)
    (call : KernelData.PendingSyscall s.external pid1) (number : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r) : MarkerResources s.external r.kernel := by
  have parent := ParentState.start mi pk (pendingSyscall_lookup call).1
  have rows : RetryResources.StateAt s.external s.external := ⟨.refl _,parent.ready,mi.sockets⟩
  have targets := KernelFrame.callerTargets mi call
  simp only [List.mem_cons,List.not_mem_nil,or_false] at number
  rcases number with nr|nr
  · rw [BitVec.eq_of_toNat_eq (y := 0#64) nr] at ran
    have both := transfer_handler (R := fun k => ParentState s.external k ∧ RetryResources.StateAt s.external k)
      (fun a => Read.execute (.decode a)) rfl ⟨parent,rows⟩ targets (fun h => h.1.free)
      (fun h upper => ⟨h.1.grow upper,grow h.2 ..⟩) (fun c h ok =>
        ⟨fun run => ⟨(ParentState.read_body _ h.1 ok).ok run,readBody _ h.2 ok run⟩,
          (ParentState.read_body _ h.1 ok).grew⟩) ran
    exact both.2.1
  · rw [BitVec.eq_of_toNat_eq (y := 1#64) nr] at ran
    have both := transfer_handler (R := fun k => FileState s.external k ∧ RetryResources.StateAt s.external k)
      (fun a => Write.execute (.decode a)) rfl ⟨FileState.from_parent parent,rows⟩ targets (fun h => h.1.now.free)
      (fun h upper => ⟨h.1.grow upper,grow h.2 ..⟩) (fun c h ok =>
        ⟨fun run => ⟨(FileState.write_body _ h.1 ok).ok run,writeBody _ h.2 ok run⟩,
          (FileState.write_body _ h.1 ok).grew⟩) ran
    exact both.2.1

end ProvableZdr.Gate.Proof.Sub.ChildSetup.TransferChannels
