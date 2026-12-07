import ProvableZdr.Gate.Proof.Machine.ParentSocketRead
import ProvableZdr.Gate.Proof.Machine.ChildReadHandler
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
import ProvableZdr.Gate.Proof.Machine.Pid1Slots

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket Contracts.Wire Walk Transfers

private theorem transfer_hidden_receive {ctx last : Context} {it : SocketTransfer}
    (sockets : OnlyVsockSockets ctx.kernel)
    (run : (Transfer.receive it).run ctx = .ok (.blocked, last)) : ReceiveKernel it ctx.kernel last.kernel .blocked := by
  unfold Transfer.receive at run
  obtain ⟨⟨id, sock⟩, mid, held, rest⟩ := run_bind_ok run
  obtain ⟨rfl, st, kind⟩ := (privconst% ProvableZdr.Gate.Proof.ReplyCatalogBlockEntry
    ProvableZdr.Gate.Proof.BlockEntry.held_kind) _ sockets held
  -- On main `Socket.ProtocolState` has only `vsock`, so `dsimp` already takes the match.
  dsimp only at rest
  try (rw [kind] at rest; dsimp only at rest)
  split at rest
  · cases rest
  · exact vsock_receive_kernel false rest

private def ReadPark (k u : KernelData) (file : OpenFileId) : Prop :=
  ChildFds.PipeReadParked k u file ∨ ∃ it : SocketTransfer, it.file = file ∧ ReceiveKernel it k u .blocked

private theorem read_target_parks {k : KernelData} {table : FileTable} (d : DescriptorContext k table)
    (space : AddressSpace) (buffer count : BitVec 64) (access : ReadBuffer d buffer.toNat count.toNat)
    {ctx last : Context} (sockets : OnlyVsockSockets ctx.kernel)
    (targets : TransferTarget d.openFile.target)
    (body : (FileOperations.read d space buffer count access).run ctx = .ok (.blocked, last)) :
    ReadPark ctx.kernel last.kernel d.entry.openFileId := by
  have noFile : BlockEntry.NeverBlocks (Read.executeFile d space buffer count) := by
    unfold Read.executeFile
    repeat' nonblocking_step
  unfold FileOperations.read at body
  split at body <;> first
    | exact (noFile body).elim
    | exact (targets.1 _ (by assumption)).elim
    | exact (targets.2.1 _ (by assumption)).elim
    | exact (targets.2.2 _ (by assumption)).elim
    | exact .inl (ChildFds.pipe_read_parked _ _ _ _ _ body)
    | (cases body; done)
    | skip
  · refine BlockEntry.NeverBlocks.elim ?_ body
    unfold DriverFile.transferGap
    repeat' nonblocking_step
  · split at body
    · cases body
    · exact .inr ⟨_, rfl, transfer_hidden_receive sockets body⟩

private theorem read_parks {ctx last : Context} {args : Read.Arguments} (targets : CallerTargets ctx.kernel)
    (sockets : OnlyVsockSockets ctx.kernel) (ran : (Read.execute args).run ctx = .ok (.blocked, last)) :
    ∃ table desc, ctx.kernel.currentFileTable? = some table ∧
      table.descriptors.get? args.descriptor.toNat = some desc ∧ ReadPark ctx.kernel last.kernel desc.openFileId := by
  unfold Read.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, tabled, fd, same, checked⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ChildReadHandler ProvableZdr.Gate.Proof.ChildFds.read_front)
      tail (fun _ _ => BlockEntry.NeverBlocks.returns _)
  obtain ⟨access, start, test, method⟩ := run_bind_ok checked
  have kernel := (checkedRead _ _ _ _ test).trans same
  cases access with
  | error err => cases method
  | ok access =>
    refine ⟨table, d.entry, tabled, fd ▸ d.descriptorPresent, ?_⟩
    have kinds := targets table d.descriptor d.entry d.openFile tabled d.descriptorPresent d.openFilePresent
    simpa only [kernel] using read_target_parks d space args.buffer args.count access (kernel ▸ sockets) kinds method

private theorem read_dispatch_parks {s : KernelState} {r raw answers cpu}
    (targets : CallerTargets s.external) (sockets : OnlyVsockSockets s.external)
    (ran : Syscalls.execute s.external 0 raw answers cpu = .ok r) (blocked : r.outcome = .blocked) :
    ∃ (ctx : Context), ∃ table desc, Contracts.Attempt.SameTables s.external ctx.kernel ∧
      ctx.kernel.currentFileTable? = some table ∧ table.descriptors.get? (raw.arg1.setWidth 32).toNat = some desc ∧
      ReadPark ctx.kernel r.kernel desc.openFileId := by
  obtain ⟨ctx, last, ⟨tables, kinds, vsocks⟩, body, kernel⟩ := blocked_catalog_body_at
    (op := fun a => Read.execute (Read.Arguments.decode a))
    (fun k => CallerTargets k ∧ OnlyVsockSockets k) ⟨targets, sockets⟩
    (fun g id start n perm kind old => ⟨old.1.grow id start n perm kind, by
      unfold StackGrowth.grow; split <;> exact old.2⟩) rfl ran blocked
  obtain ⟨table, desc, tabled, slot, effect⟩ := read_parks kinds vsocks body
  exact ⟨ctx, table, desc, tables, tabled, slot, kernel ▸ effect⟩

/-- A blocked scalar read by PID 1 either parked on a pipe or retained the issuing
socket descriptor in the actual file table. This includes every stack-growth retry. -/
theorem pid1_blocked_read_descriptor {s : KernelState} {r raw answers cpu}
    (current : s.external.current = some pid1) (targets : CallerTargets s.external) (sockets : OnlyVsockSockets s.external)
    (ran : Syscalls.execute s.external 0 raw answers cpu = .ok r) (blocked : r.outcome = .blocked) :
    Pid1BlockedSessionDescriptor {s with external := r.kernel} := by
  obtain ⟨ctx, table, desc, tables, tabled, slot, effect⟩ := read_dispatch_parks targets sockets ran blocked
  have selected := tables.current.trans current
  intro t e it found waiting
  rcases effect with ⟨tid, b, en, w, chosen, row, phase, pipe, update⟩ | ⟨iter, name, effect⟩
  · cases Option.some.inj (selected.symm.trans chosen)
    change r.kernel.task? pid1 = some t at found
    rw [update, task?_setTask, ite_eq_left rfl] at found
    cases found
    rcases pipe with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases waiting with h | h <;> cases h
  · cases effect with
    | @blocked tid b en chosen row phase update =>
      cases Option.some.inj (selected.symm.trans chosen)
      change r.kernel.task? pid1 = some t at found
      rw [update, task?_setTask, ite_eq_left rfl] at found
      cases found
      rcases waiting with read | write
      · cases read
        exact ⟨b.fileTable, table, _, desc, by
          rw [update]
          change ctx.kernel.fileTable? b.fileTable = some table
          simpa only [KernelData.currentFileTable?, KernelData.currentTask?, selected, row, Option.bind_some] using tabled, slot, name.symm⟩
      · cases write

private theorem read_parked_phase {s : KernelState} {r raw answers cpu}
    (call : KernelData.PendingSyscall s.external pid1) (targets : CallerTargets s.external)
    (sockets : OnlyVsockSockets s.external)
    (ran : Syscalls.execute s.external 0 raw answers cpu = .ok r) (blocked : r.outcome = .blocked) :
    ∃ t w, r.kernel.task? pid1 = some t ∧ t.phase = .blocked call.entry w := by
  obtain ⟨current, found, pending⟩ := pendingSyscall_lookup call
  obtain ⟨ctx, _, _, tables, _, _, effect⟩ := read_dispatch_parks targets sockets ran blocked
  have raw : ctx.kernel.task? pid1 = some call.task := by simpa only [KernelData.task?, tables.tasks] using found
  have selected := tables.current.trans current
  have finish {id b en w} (chosen : ctx.kernel.current = some id) (was : ctx.kernel.task? id = some b)
      (phase : b.phase = .syscall en) (update : r.kernel = ctx.kernel.setTask id {b with phase := .blocked en w}) :
      ∃ t reason, r.kernel.task? pid1 = some t ∧ t.phase = .blocked call.entry reason := by
    cases Option.some.inj (selected.symm.trans chosen)
    cases Option.some.inj (raw.symm.trans was)
    cases pending.symm.trans phase
    exact ⟨_, _, by rw [update, task?_setTask, ite_eq_left rfl], rfl⟩
  rcases effect with ⟨id, b, e, w, sel, got, phase, _, update⟩ | ⟨_, _, effect⟩
  · exact finish sel got phase update
  · cases effect with
    | blocked sel got phase update => exact finish sel got phase update

/-- On a PID 1 scalar read that blocks, every clause of the descriptor field
survives the actual dispatch, completion and optional rseq refresh. -/
theorem fds_parent_blocked_read {s u : KernelState} {answers es r}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external pid1)
    (reading : Engine.syscallNumber call.entry.context = 0)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (blocked : r.outcome = .blocked) (done_ : Engine.completeSyscall P s pid1 r = .next u es) : Pid1Fds u := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have targets := ChildCases.callerTargets mi call
  have plain : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers := by rw [reading]; decide
  obtain ⟨handler, normal⟩ := Handlers.closed ready mi.sockets targets (ChildCases.ioctlSite mi call) plain ran
  have completion := ChildKept.complete (handler.ready ready) normal.1 done_
  have «slots» : Pid1FdsSlots u := mi.fds.1.of_back
    ((Pid1SlotsBack.of_replied handler.replied).trans (Pid1SlotsBack.of_kept completion))
  obtain ⟨sel, _, _⟩ := pendingSyscall_lookup call
  rw [reading] at ran
  have retained : Pid1BlockedSessionDescriptor u := Pid1BlockedSessionDescriptor.complete (handler.ready ready) normal.1
    (pid1_blocked_read_descriptor sel targets mi.sockets ran blocked) done_
  obtain ⟨task, w, hit, waiting⟩ := read_parked_phase call targets mi.sockets ran blocked
  have endState : u.external.current = none ∧ ∃ t, u.external.task? pid1 = some t ∧ t.phase = .blocked call.entry w := by
    simp only [Engine.completeSyscall, Rseq.guardTransition, blocked] at done_
    split at done_ <;> try contradiction
    split at done_
    · cases done_
      exact ⟨rfl, _, hit, waiting⟩
    · split at done_ <;> try contradiction
      split at done_ <;> try contradiction
      cases done_
      refine ⟨rfl, Rseq.scheduleRefresh task, ?_, waiting⟩
      change (r.kernel.modifyTask pid1 Rseq.scheduleRefresh).task? pid1 = _
      simp [task?_modifyTask, hit]
  obtain ⟨off, t, found, phase⟩ := endState
  refine ⟨«slots», ⟨?_, ?_⟩, fun n => ⟨?_, retained⟩, ?_⟩
  · rintro e n ⟨b, row, pending, _⟩
    cases Option.some.inj (found.symm.trans row)
    cases phase.symm.trans pending
  · rintro e ⟨b, reason, ofd, row, saved, write, _⟩
    cases Option.some.inj (found.symm.trans row)
    cases (Task.Phase.blocked.inj (phase.symm.trans saved)).1
    rw [reading] at write
    contradiction
  · intro pending _ _
    exact False.elim (by have current := (pendingSyscall_lookup pending).1; rw [off] at current; contradiction)
  · intro chosen
    exact False.elim (by have current := chosen.1; rw [off] at current; contradiction)

end ProvableZdr.Gate.Proof
