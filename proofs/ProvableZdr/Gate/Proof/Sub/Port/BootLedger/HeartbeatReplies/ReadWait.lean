import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.WaitOrigin
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.SocketReply
import ProvableZdr.Gate.Proof.Machine.Extra.CopyGrowth
import ProvableZdr.Gate.Proof.Machine.ParentReadFirst
import ProvableZdr.Gate.Proof.Machine.CallPolicyWriteOrigin

namespace ProvableZdr.Gate.Proof.Boot.K2d
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket
open Contracts.Wire Walk Transfers

private theorem first_read_wait {s : KernelState} (c : KernelData.PendingSyscall s.external pid1)
    {a b : Context} {ofd f id} (growth : KernelFrame.Grows s.external a.kernel)
    (sockets : OnlyVsockSockets s.external)
    (slot : descriptorId s pid1 ((Engine.syscallArguments c.entry.context).arg1.setWidth 32).toNat = some ofd)
    (opened : s.external.openFiles.openFiles.get? ofd = some f) (sock : f.target = .socket id)
    (body : (Read.execute (.decode (Engine.syscallArguments c.entry.context))).run a = .ok (.blocked, b)) :
    let raw := Engine.syscallArguments c.entry.context
    ReceiveKernel (Stream.scalar ofd (Message.effectiveFlags f 0) raw.arg2 (min raw.arg3.toNat maxRwCount))
      a.kernel b.kernel .blocked := by
  unfold Read.execute at body
  have tail := Transfers.run_get_bind body
  dsimp only at tail
  obtain ⟨table, sp, d, mid, tab, fd, same, checked⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ChildReadHandler ProvableZdr.Gate.Proof.ChildFds.read_front)
      tail (fun _ _ => BlockEntry.NeverBlocks.returns _)
  have grown := Extra.KernelStop.CopyGrowth.kernel_after_growth growth
  have sameTable := congrArg KernelData.currentFileTable? grown
  rw [show a.kernel.currentFileTable? = s.external.currentFileTable? from sameTable] at tab
  obtain ⟨cur, found, _⟩ := pendingSyscall_lookup c
  have fileTable : s.external.fileTable? c.task.fileTable = some table := by
    simpa only [KernelData.currentFileTable?, KernelData.currentTask?, cur, found, Option.bind_some] using tab
  change d.descriptor = ((Engine.syscallArguments c.entry.context).arg1.setWidth 32).toNat at fd
  have bound : d.entry.openFileId = ofd := by
    rw [← fd] at slot
    simpa only [descriptorId, found, fileTable, d.descriptorPresent, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.some.injEq] using slot
  have file : d.openFile = f := by
    apply Option.some.inj
    exact (show s.external.openFiles.openFiles.get? d.entry.openFileId = some d.openFile from
      (congrArg KernelData.openFiles grown) ▸ d.openFilePresent).symm.trans (bound ▸ opened)
  obtain ⟨access, start, test, method⟩ := run_bind_ok checked
  have kernel := (checkedRead _ _ _ _ test).trans same
  cases access with
  | error _ => cases method
  | ok access =>
    change (FileOperations.read d sp _ _ access).run start = .ok (.blocked, b) at method
    have target : d.openFile.target = .socket id := file ▸ sock
    let raw := Engine.syscallArguments c.entry.context
    let it := Stream.scalar d.entry.openFileId (Message.effectiveFlags d.openFile 0)
      raw.arg2 (min raw.arg3.toNat maxRwCount)
    have received : (Transfer.receive it).run start = .ok (.blocked, b) := by
      unfold FileOperations.read at method
      split at method <;> try (rename_i wrong; rw [target] at wrong; contradiction)
      split at method
      · cases method
      · exact method
    have vs : OnlyVsockSockets start.kernel := by
      rw [kernel]
      simpa only [OnlyVsockSockets, KernelData.socket?, congrArg KernelData.sockets grown] using sockets
    have effect := (privconst% ProvableZdr.Gate.Proof.Machine.ParentReadFirst
      ProvableZdr.Gate.Proof.transfer_hidden_receive) vs received
    simpa only [kernel, it, bound, file] using effect

/-- A blocked heartbeat read reply installs the unadvanced scalar iterator from its descriptor. -/
theorem heartbeat_read_issued : HeartbeatWaitIssued 0 := by
  rintro h s w answers u es task entry wait file opened id inv parts nr one ⟨call, pend, rfl⟩
    slot live target step found phase
  obtain ⟨cur, _, _⟩ := pendingSyscall_lookup call
  obtain ⟨r, dispatch, finish⟩ := K2c.reply_run parts.machine call cur pend step
  obtain ⟨⟨_, ready, noRestore⟩, ordinary⟩ := KernelFrame.handlerKept parts.machine pend dispatch
  have blocked := CallPolicy.completionBlocked finish ready ⟨noRestore, ordinary rfl⟩ found phase
  obtain ⟨t, hit, held⟩ := (KernelFrame.completion ready noRestore finish).rows.waits pid1 _ _ ⟨task, found, phase⟩
  rw [nr] at dispatch
  let raw := Engine.syscallArguments call.entry.context
  have route : catalog.lookup 0 = some (fun a => growingStacks (Read.execute (.decode a))) := rfl
  obtain ⟨last, body, eq⟩ := blocked_catalog_handler route dispatch blocked
  obtain ⟨start, grew, inner, ran, final⟩ :=
    KernelFrame.stack_retries (Q := fun out k => ∃ start : Context, KernelFrame.Grows s.external start.kernel ∧
      ∃ inner : Context, (Read.execute (.decode raw)).run start = .ok (out, inner) ∧ k = inner.kernel)
      (fun growth act => ⟨_, growth, _, act, rfl⟩) body
  have effect := first_read_wait call grew parts.machine.sockets slot live target ran
  cases effect with
  | @blocked tid before saved selected lookup pending updated =>
    obtain rfl := Option.some.inj (selected.symm.trans (grew.quiet.current.trans cur))
    rw [eq, final, updated, task?_setTask, ite_eq_left rfl] at hit
    obtain rfl := Option.some.inj hit
    exact ⟨_, by simpa only [nr, ↓reduceIte] using (Task.Phase.blocked.inj held).2.symm⟩

/-- Reblocking the heartbeat read preserves the original socket receive iterator. -/
theorem heartbeat_read_reblocked : HeartbeatWaitReblocked 0 := by
  intro h s w answers u es before after entry old wait file inv parts nr one row phase slot shape step found blocked
  obtain ⟨flags, eq⟩ := shape
  simp only [nr, ↓reduceIte] at eq
  subst old
  have retained := parts.machine.fds.blockedSession row (.inl phase)
  obtain ⟨g, m, t, saved, old, pre, post, lookup, previous, _, trace, _⟩ :=
    (KernelFrame.resume parts.machine step).trace
  cases Option.some.inj (row.symm.trans lookup)
  cases phase.symm.trans previous
  have kept := receiveRetry_rows (by
    simpa only [Pid1DescriptorRetains, KernelData.fileTable?, pre.tables] using retained) trace
  exact kept.blocked after entry wait (by simpa only [KernelData.task?, post.tasks] using found) blocked

end ProvableZdr.Gate.Proof.Boot.K2d
