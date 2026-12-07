import ProvableZdr.Gate.Proof.Machine.ProcessRead
import ProvableZdr.Gate.Proof.Machine.ProcessRegularWrite
import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryWrite

namespace ProvableZdr.Gate.Proof.Procs.TransferCall
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open Retry (IOState Keeps)
open LinuxUser.Syscalls.Files

variable {origin k : KernelData} {tid child} {table : FileTable}

private theorem pipeWrite (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buf count : BitVec 64)
    (pipe : Retry.pipeAt origin.openFiles file = true) : Keeps origin tid child (Pipe.write file opened id buf count) := by
  unfold Pipe.write
  dsimp only
  split
  · exact Files.WriteActions.KernelKeeps.ret _
  · exact Retry.Keeps.writePassFor _ _ _ _ _ _ true pipe (by simp [Retry.Write.length]) (.inl (by simp))

private theorem pipeWriteVector (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (addr : BitVec 64) (count : BitVec 32) (pipe : Retry.pipeAt origin.openFiles file = true) :
    Keeps origin tid child (Pipe.vector file opened id addr count true) := by
  intro ctx last out h ran
  unfold Pipe.vector at ran
  obtain ⟨result, mid, checked, tail⟩ := run_bind_ok ran
  have after := Retry.Keeps.read (origin := origin) (tid := tid) (child := child)
    (Reads.importIovecs _ _) h checked
  cases result with
  | failed err => cases tail; exact after
  | empty => cases tail; exact after
  | imported iter =>
    obtain ⟨valid, _⟩ := imported checked
    exact Retry.Keeps.writePassFor _ _ _ _ _ _ true pipe valid.total.symm (.inr valid.ranges) after tail

private theorem driverWrite {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.write? = some method) (request : TransferRequest) : Keeps origin tid child (method request) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  exact Files.WriteActions.KernelKeeps.ret _

private theorem writeTarget (h : IOState origin tid child k) (d : DescriptorContext k table)
    (plain : Transfers.TransferTarget d.openFile.target) (space : AddressSpace) (buffer count : BitVec 64)
    (access : WriteBuffer d buffer.toNat count.toNat) :
    Keeps origin tid child (FileOperations.write d space buffer count access) := by
  unfold FileOperations.write
  split <;> first
    | exact writeFile h d space buffer count
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact pipeWrite _ _ _ _ _ (pipeKind h d.openFilePresent (by assumption))
    | apply socketSend
    | exact Files.WriteActions.KernelKeeps.stop _
    | skip
  · unfold DriverFile.transferGap
    repeat' first | with_reducible apply driverWrite (by assumption) | retry_step

private theorem writeBody (args : Write.Arguments) {ctx last : Context} {out}
    (h : State origin tid child ctx.kernel) (targets : Transfers.CallerTargets ctx.kernel)
    (ran : (Write.execute args).run ctx = .ok (out, last)) : State origin tid child last.kernel := by
  unfold Write.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  have prior : State origin tid child mid.kernel := same ▸ h
  cases d <;> dsimp only at ran
  · cases ran; exact prior
  · rename_i d
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c, check, ran⟩ := run_bind_ok ran
    have after : State origin tid child c.kernel := (Transfers.checkedWrite _ _ _ _ check) ▸ prior
    cases checked <;> dsimp only at ran
    · cases ran; exact after
    · exact writeTarget h d plain space _ _ _ after ran

private theorem writevTarget (h : IOState origin tid child k) (d : DescriptorContext k table)
    (plain : Transfers.TransferTarget d.openFile.target) (space : AddressSpace) (addr : BitVec 64)
    (count : BitVec 32) (access : WriteAccess d) :
    Keeps origin tid child (FileOperations.writev d space addr count access) := by
  unfold FileOperations.writev
  split <;> first
    | exact map _ (writevFile h d space addr count)
    | exact (plain.1 _ (by assumption)).elim
    | exact pipeWriteVector _ _ _ _ _ (pipeKind h d.openFilePresent (by assumption))
    | apply socketVector
    | exact Files.WriteActions.KernelKeeps.stop _
    | skip
  unfold DriverFile.transferGap
  repeat' first
    | with_reducible apply driverWrite (by assumption)
    | with_reducible apply Retry.Keeps.read (Reads.importIovecs ..)
    | retry_step

private theorem writevBody (args : Writev.Arguments) {ctx last : Context} {out}
    (h : State origin tid child ctx.kernel) (targets : Transfers.CallerTargets ctx.kernel)
    (ran : (Writev.execute args).run ctx = .ok (out, last)) : State origin tid child last.kernel := by
  unfold Writev.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  have prior : State origin tid child mid.kernel := same ▸ h
  cases d <;> dsimp only at ran
  · cases ran; exact prior
  · rename_i d
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c, check, ran⟩ := run_bind_ok ran
    have after : State origin tid child c.kernel := (Transfers.checkedWriteVector _ _ check) ▸ prior
    cases checked <;> dsimp only at ran
    · cases ran; exact after
    · exact writevTarget h d plain space _ _ _ after ran

theorem writeState {s : KernelState} {child tid answers raw r}
    (mi : MachineInv s) (old : Facts s.external child) (call : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external 1 raw answers (Engine.cpuInfo P) = .ok r)
    : State s.external tid child r.kernel := by
  have h := HandlerState.of_machine mi old
  have targets := ChildCases.callerTargets mi call
  apply dispatch (handler := fun a => growingStacks (Write.execute (.decode a))) rfl _ ran
  exact fun act => retry (fun held plain one => writeBody _ held plain one)
    (start h (Contracts.Attempt.ref_task call).2.2 mi.sockets) targets act

theorem writeCompleted {s u : KernelState} {child tid answers raw r es}
    (mi : MachineInv s) (old : Facts s.external child) (call : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external 1 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  have h := HandlerState.of_machine mi old
  have targets := ChildCases.callerTargets mi call
  apply complete (origin := s.external) (tid := tid) _ (Handlers.write h.ready mi.sockets targets ran).2 done_
  exact writeState mi old call ran

theorem writevState {s : KernelState} {child tid answers raw r}
    (mi : MachineInv s) (old : Facts s.external child) (call : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external 20 raw answers (Engine.cpuInfo P) = .ok r)
    : State s.external tid child r.kernel := by
  have h := HandlerState.of_machine mi old
  have targets := ChildCases.callerTargets mi call
  apply dispatch (handler := fun a => growingStacks (Writev.execute (.decode a))) rfl _ ran
  exact fun act => retry (fun held plain one => writevBody _ held plain one)
    (start h (Contracts.Attempt.ref_task call).2.2 mi.sockets) targets act

theorem writevCompleted {s u : KernelState} {child tid answers raw r es}
    (mi : MachineInv s) (old : Facts s.external child) (call : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external 20 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  have h := HandlerState.of_machine mi old
  have targets := ChildCases.callerTargets mi call
  apply complete (origin := s.external) (tid := tid) _ (Handlers.writev h.ready mi.sockets targets ran).2 done_
  exact writevState mi old call ran

end ProvableZdr.Gate.Proof.Procs.TransferCall
