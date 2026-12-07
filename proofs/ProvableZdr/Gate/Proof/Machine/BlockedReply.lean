import ProvableZdr.Gate.Proof.Machine.BlockedWait4
import ProvableZdr.Gate.Proof.Machine.ChildIoctl

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts.Attempt Transfers

theorem BlockEntry.NonSendEntry.sendWaitNumber {k e} (held : BlockEntry.NonSendEntry e k) :
    Coverage.SendWaitNumber k := by
  rintro entry it ⟨task, found, phase⟩
  exact ((held task entry _ found phase).2 it rfl).elim

namespace BlockEntry

private theorem ioctl_no_block {args : Ioctl.Arguments} {ctx last : Context}
    (site : IoctlSite args.descriptor.toNat ctx.kernel)
    (ran : (Ioctl.execute args).run ctx = .ok (.blocked, last)) : False := by
  unfold Ioctl.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, _, gotTable, rest⟩ := run_bind_ok tail
  obtain ⟨rfl, found⟩ := run_getFileTable gotTable
  obtain ⟨d, _, got, body⟩ := run_bind_ok rest
  cases d with
  | none => cases body
  | some d =>
    have number := run_descriptorContext got
    have kind := site table d.entry d.openFile found (number ▸ d.descriptorPresent) d.openFilePresent
    dsimp only at body
    unfold LinuxUser.Syscalls.Files.FileOperations.ioctl at body
    rcases kind with ⟨node, eq⟩ | ⟨pipe, eq⟩
    · simp only [eq] at body
      refine NeverBlocks.elim ?_ body
      unfold DriverFile.ioctl
      repeat' nonblocking_step
    · simp only [eq] at body
      refine NeverBlocks.elim ?_ body
      repeat' nonblocking_step

theorem ioctl {k raw answers cpu r} (site : IoctlSite (raw.arg1.setWidth 32).toNat k)
    (ran : Syscalls.execute k 16 raw answers cpu = .ok r) : r.outcome ≠ .blocked := by
  intro blocked
  obtain ⟨ctx, last, ⟨_, site⟩, body, _⟩ := blocked_catalog_body_at
    (op := fun a => Ioctl.execute (Ioctl.Arguments.decode a)) _ site
    (fun k id start count permissions kind site => site.grow id start count permissions kind)
    rfl ran blocked
  exact ioctl_no_block site body

private theorem fatal_no_block (target signal) : NeverBlocks (SendSignal.killCaller target signal) := by
  have exits : NeverBlocks (pure .exits) := by rintro _ _ ⟨⟩
  unfold SendSignal.killCaller Exit.fatal
  repeat' first | with_reducible exact exits | nonblocking_step

set_option maxHeartbeats 1000000 in
private theorem kill_no_block (raw : RawArguments) : NeverBlocks (Kill.execute raw) := by
  unfold Kill.execute
  repeat' first | with_reducible apply fatal_no_block | nonblocking_step

theorem kill {k raw answers cpu r} (ran : Syscalls.execute k 62 raw answers cpu = .ok r) :
    r.outcome ≠ .blocked := by
  intro blocked
  obtain ⟨_, body, _⟩ := blocked_catalog_handler (op := Kill.execute) rfl ran blocked
  exact kill_no_block raw body

open LinuxUser.Syscalls.Files

private theorem file_no_block {k : KernelData} {table : FileTable} (d : DescriptorContext k table)
    (space buffer count) : NeverBlocks (Read.executeFile d space buffer count) := by
  unfold Read.executeFile
  repeat' nonblocking_step

private theorem read_target {k : KernelData} {table : FileTable} (d : DescriptorContext k table)
    (space : AddressSpace) (buffer count : BitVec 64) (access : ReadBuffer d buffer.toNat count.toNat)
    {ctx last : Context} {e} (sockets : OnlyVsockSockets ctx.kernel)
    (targets : TransferTarget d.openFile.target) (selected : ctx.kernel.current = some pid1)
    (found : ∃ t, ctx.kernel.task? pid1 = some t ∧ t.phase = .syscall e)
    (body : (FileOperations.read d space buffer count access).run ctx = .ok (.blocked,last)) :
    NonSendEntry e last.kernel := by
  unfold FileOperations.read at body
  split at body <;> first
    | exact (file_no_block _ _ _ _ body).elim
    | exact (targets.1 _ (by assumption)).elim
    | exact (targets.2.1 _ (by assumption)).elim
    | exact (targets.2.2 _ (by assumption)).elim
    | exact pipe_read_blocked_wait _ _ _ _ _ selected found body
    | (cases body; done)
    | skip
  · refine NeverBlocks.elim ?_ body
    unfold DriverFile.transferGap
    repeat' nonblocking_step
  · split at body
    · cases body
    · exact vsock_receive_blocked_wait _ _ sockets selected found body

/-- Every descriptor the gate may read is covered, including a missing descriptor or an access error. -/
theorem read {k : KernelData} {raw answers cpu out}
    (call : KernelData.PendingSyscall k pid1) (targets : CallerTargets k) (sockets : OnlyVsockSockets k)
    (ran : Syscalls.execute k 0 raw answers cpu = .ok out) (blocked : out.outcome = .blocked) :
    NonSendEntry call.entry out.kernel := by
  obtain ⟨ctx, last, ⟨tables, targets, sockets⟩, body, result⟩ := blocked_catalog_body_at
    (op := fun a => Read.execute (Read.Arguments.decode a))
    (fun g => CallerTargets g ∧ OnlyVsockSockets g) ⟨targets, sockets⟩
    (fun g id st n perm kind old => ⟨old.1.grow id st n perm kind, by unfold StackGrowth.grow; split <;> exact old.2⟩)
    rfl ran blocked
  rw [result]
  have phase : call.task.phase = .syscall call.entry := by
    have ok := call.pending
    change call.task.phase.syscallEntry?.isSome = true at ok
    cases eq : call.task.phase <;> simp [eq,Task.Phase.syscallEntry?] at ok
    simp [KernelData.PendingSyscall.entry,eq,Task.Phase.syscallEntry?]
  have found : ctx.kernel.task? pid1 = some call.task := by
    change ctx.kernel.tasks.get? _ = _
    rw [tables.tasks]
    exact Option.eq_some_of_isSome call.present
  unfold Read.execute at body
  have afterState := run_get_bind body
  dsimp only at afterState
  obtain ⟨table, space, desc, mid, tabled, unchanged, tail⟩ := front afterState
  cases desc with
  | none => cases tail
  | some d =>
    have target := targets table d.descriptor d.entry d.openFile tabled d.descriptorPresent d.openFilePresent
    obtain ⟨access, m, checked, transfer⟩ := run_bind_ok tail
    have same := (checkedRead _ _ _ _ checked).trans unchanged
    cases access with
    | error fail => cases transfer
    | ok good =>
      exact read_target d space _ _ good (by simpa only [same] using sockets) target
        (by simpa only [same] using tables.current.trans call.selected)
        ⟨_, by simpa only [same] using found, phase⟩ transfer

/-- Split the gate's measured wrapper numbers into the outcome handlers and the
catalog entries whose result is always a scalar return. -/
private theorem dispatch_cases (nr : BitVec 64)
    (listed : nr.toNat ∈ [0, 1, 2, 3, 9, 16, 34, 41, 42, 57, 61, 62, 228, 230, 293, 318]) :
    (nr = 0 ∨ nr = 1 ∨ nr = 16 ∨ nr = 34 ∨ nr = 42 ∨ nr = 61 ∨ nr = 62 ∨ nr = 230) ∨
      ∃ body, catalog.lookup nr = some (Handler.returning body) := by
  have atNat (n : Nat) (ok : n ∈ [0, 1, 2, 3, 9, 16, 34, 41, 42, 57, 61, 62, 228, 230, 293, 318]) :
      let x := BitVec.ofNat 64 n
      (x = 0 ∨ x = 1 ∨ x = 16 ∨ x = 34 ∨ x = 42 ∨ x = 61 ∨ x = 62 ∨ x = 230) ∨
        ∃ body, catalog.lookup x = some (Handler.returning body) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ok
    rcases ok with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact .inl (by decide) | exact .inr ⟨_, rfl⟩
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using atNat nr.toNat listed

/-- In a blocked reply, the non-write, non-pause gate calls either install another
kind of wait or contradict the outcome required by their handler. -/
theorem pid1 {k : KernelData} {answers cpu r} (call : KernelData.PendingSyscall k pid1)
    (listed : (Engine.syscallNumber call.entry.context).toNat ∈
      [0, 1, 2, 3, 9, 16, 34, 41, 42, 57, 61, 62, 228, 230, 293, 318])
    (targets : CallerTargets k) (sockets : OnlyVsockSockets k)
    (ioctls : Engine.syscallNumber call.entry.context = 16 →
      IoctlSite ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat k)
    (prior : Coverage.SendWaitNumber k)
    (write : (Engine.syscallNumber call.entry.context).toNat ≠ 1)
    (pause : Engine.syscallNumber call.entry.context ≠ 34)
    (ran : Syscalls.execute k (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers cpu = .ok r)
    (blocked : r.outcome = .blocked) : Coverage.SendWaitNumber r.kernel := by
  rcases dispatch_cases _ listed with cases | ⟨body, lookup⟩
  · rcases cases with rd | wr | io | pa | connect | wait | signal | sleep
    · rw [rd] at ran
      exact (read call targets sockets ran blocked).sendWaitNumber
    · exact (write (by rw [wr]; rfl)).elim
    · rw [io] at ran
      exact (ioctl (ioctls io) ran blocked).elim
    · exact (pause pa).elim
    · rw [connect] at ran
      exact (connect_blocked_wait call sockets ran blocked).sendWaitNumber
    · rw [wait] at ran
      exact prior.wait4 ran blocked
    · rw [signal] at ran
      exact (kill ran blocked).elim
    · rw [sleep] at ran
      exact (clock_nanosleep_blocked_wait call ran blocked).sendWaitNumber
  · obtain ⟨_, _, _, _, _, out, _⟩ := Files.dispatch_return lookup ran
    rw [blocked] at out
    cases out

end BlockEntry
end ProvableZdr.Gate.Proof
