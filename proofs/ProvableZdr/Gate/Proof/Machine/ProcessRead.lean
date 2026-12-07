import ProvableZdr.Gate.Proof.Machine.ProcessIovecs
import ProvableZdr.Gate.Proof.Machine.ProcessRegularRead
import ProvableZdr.Gate.Proof.Machine.ProcessSocketTransfer
import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryPipe
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps

namespace ProvableZdr.Gate.Proof.Procs.TransferCall
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk Retry
open LinuxUser.Syscalls.Files

variable {origin k : KernelData} {tid child} {table : FileTable}

theorem pipeIterator (file : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer) (n : Nat)
    (valid : origin.taskWaitValid (Keeps.readWait file bs n) = true) :
    Keeps origin tid child ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator)
      file opened id bs n) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first | with_reducible apply Keeps.readPass _ _ _ _ _ _ valid | with_reducible apply Keeps.pipeOf | retry_step

theorem pipeKind (h : IOState origin tid child k) {fd opened id} (row : k.openFiles.openFiles.get? fd = some opened)
    (kind : opened.target = .pipe id) : Retry.pipeAt origin.openFiles fd = true := by
  rw [← h.pipeKinds, Retry.pipeAt, row]
  simp only [Option.any_some, kind]
  rfl

private theorem driverRead {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.read? = some method) (request : TransferRequest) : Keeps origin tid child (method request) := by
  cases file <;> simp only [DriverFile.read?] at found <;> cases found
  exact Files.WriteActions.KernelKeeps.ret _

private theorem readTarget (h : IOState origin tid child k) (d : DescriptorContext k table)
    (plain : Transfers.TransferTarget d.openFile.target) (space : AddressSpace) (buffer count : BitVec 64)
    (access : ReadBuffer d buffer.toNat count.toNat) :
    Keeps origin tid child (FileOperations.read d space buffer count access) := by
  unfold FileOperations.read
  split <;> first
    | exact readFile h d space buffer count
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | (unfold Pipe.read; apply pipeIterator; exact pipeKind h d.openFilePresent (by assumption))
    | exact Files.WriteActions.KernelKeeps.stop _
    | skip
  · unfold DriverFile.transferGap
    repeat' first | with_reducible apply driverRead (by assumption) | retry_step
  · split <;> first | exact Files.WriteActions.KernelKeeps.ret _ | apply socketReceive

private theorem readBody (args : Read.Arguments) {ctx last : Context} {out}
    (h : State origin tid child ctx.kernel) (targets : Transfers.CallerTargets ctx.kernel)
    (ran : (Read.execute args).run ctx = .ok (out, last)) : State origin tid child last.kernel := by
  unfold Read.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  have prior : State origin tid child mid.kernel := same ▸ h
  cases d <;> dsimp only at ran
  · cases ran; exact prior
  · rename_i d
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c, check, ran⟩ := run_bind_ok ran
    have after : State origin tid child c.kernel := (Transfers.checkedRead _ _ _ _ check) ▸ prior
    cases checked <;> dsimp only at ran
    · cases ran; exact after
    · exact readTarget h d plain space _ _ _ after ran

private theorem pipeReadVector (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (vector : BitVec 64) (count : BitVec 32) (pipe : Retry.pipeAt origin.openFiles file = true) :
    Keeps origin tid child (Pipe.vector file opened id vector count false) := by
  intro ctx last out h ran
  unfold Pipe.vector at ran
  obtain ⟨result, mid, checked, tail⟩ := run_bind_ok ran
  have after := Keeps.read (origin := origin) (tid := tid) (child := child)
    (Reads.importIovecs _ _) h checked
  cases result with
  | failed err => cases tail; exact after
  | empty => cases tail; exact after
  | imported iter =>
    obtain ⟨valid, pos⟩ := imported checked
    apply pipeIterator _ _ _ _ _ _ after tail
    unfold Keeps.readWait
    split
    · exact pipe
    · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨pipe, decide_eq_true pos⟩, beq_iff_eq.mpr valid.total⟩,
        List.all_eq_true.mpr valid.ranges⟩

private theorem readvTarget (h : IOState origin tid child k) (d : DescriptorContext k table)
    (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) :
    Keeps origin tid child (FileOperations.readv d space vector count) := by
  unfold FileOperations.readv
  split <;> first
    | exact map _ (readvFile h d space vector count)
    | exact pipeReadVector _ _ _ _ _ (pipeKind h d.openFilePresent (by assumption))
    | apply socketVector
    | exact Files.WriteActions.KernelKeeps.stop _
    | skip
  unfold DriverFile.transferGap
  repeat' first
    | with_reducible apply driverRead (by assumption)
    | with_reducible apply Keeps.read (Reads.importIovecs ..)
    | retry_step

private theorem readvBody (args : Readv.Arguments) {ctx last : Context} {out}
    (h : State origin tid child ctx.kernel)
    (ran : (Readv.execute args).run ctx = .ok (out, last)) : State origin tid child last.kernel := by
  unfold Readv.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table, space, d, mid, _, same, ran⟩ := Transfers.front ran
  have prior : State origin tid child mid.kernel := same ▸ h
  cases d <;> dsimp only at ran
  · cases ran; exact prior
  · rename_i d
    obtain ⟨checked, c, check, ran⟩ := run_bind_ok ran
    have after : State origin tid child c.kernel := (Transfers.checkedReadVector _ _ check) ▸ prior
    cases checked <;> dsimp only at ran
    · cases ran; exact after
    · exact readvTarget h d space _ _ after ran

/-- Run a transfer handler through stack growth with the original caller's process facts. -/
theorem retry {body : SysM Outcome} {ctx last : Context} {out}
    (keep : ∀ {c next : Context} {v}, State origin tid child c.kernel → Transfers.CallerTargets c.kernel →
      body.run c = .ok (v, next) → State origin tid child next.kernel)
    (h : State origin tid child ctx.kernel) (targets : Transfers.CallerTargets ctx.kernel)
    (ran : (growingStacks body).run ctx = .ok (out,last)) : State origin tid child last.kernel :=
  Walk.retry_exit (P := fun k => State origin tid child k ∧ Transfers.CallerTargets k)
    (Q := fun _ k => State origin tid child k)
    (fun _ id a n perm kind old => ⟨grow old.1 id a n perm kind, old.2.grow id a n perm kind⟩)
    (fun old run => keep old.1 old.2 run) ⟨h, targets⟩ ran

theorem readState {s : KernelState} {child tid answers raw r}
    (mi : MachineInv s) (old : Facts s.external child) (call : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external 0 raw answers (Engine.cpuInfo P) = .ok r)
    : State s.external tid child r.kernel := by
  have h := HandlerState.of_machine mi old
  have targets := ChildCases.callerTargets mi call
  apply dispatch (handler := fun a => growingStacks (Read.execute (.decode a))) rfl _ ran
  exact fun act => retry (fun held plain one => readBody _ held plain one)
    (start h (Contracts.Attempt.ref_task call).2.2 mi.sockets) targets act

theorem readCompleted {s u : KernelState} {child tid answers raw r es}
    (mi : MachineInv s) (old : Facts s.external child) (call : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external 0 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  have h := HandlerState.of_machine mi old
  have targets := ChildCases.callerTargets mi call
  apply complete (origin := s.external) (tid := tid) _ (Handlers.read h.ready mi.sockets targets ran).2 done_
  exact readState mi old call ran

theorem readvState {s : KernelState} {child tid answers raw r}
    (mi : MachineInv s) (old : Facts s.external child) (call : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external 19 raw answers (Engine.cpuInfo P) = .ok r)
    : State s.external tid child r.kernel := by
  have h := HandlerState.of_machine mi old
  have targets := ChildCases.callerTargets mi call
  apply dispatch (handler := fun a => growingStacks (Readv.execute (.decode a))) rfl _ ran
  exact fun act => retry (fun held _ one => readvBody _ held one)
    (start h (Contracts.Attempt.ref_task call).2.2 mi.sockets) targets act

theorem readvCompleted {s u : KernelState} {child tid answers raw r es}
    (mi : MachineInv s) (old : Facts s.external child) (call : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external 19 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  have h := HandlerState.of_machine mi old
  have targets := ChildCases.callerTargets mi call
  apply complete (origin := s.external) (tid := tid) _ (Handlers.readv h.ready mi.sockets targets ran).2 done_
  exact readvState mi old call ran

end ProvableZdr.Gate.Proof.Procs.TransferCall
