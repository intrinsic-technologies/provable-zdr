import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.SocketKernel
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.Return
import ProvableZdr.Gate.Contracts.Reply.DescriptorEvents
import ProvableZdr.Gate.Proof.Files.Dispatch

/-! # Boot ledger: the reply to PID 1's pending `socket`

`socket_reply`: the reply returns `v` to PID 1, which is selected again in user mode at
`entry.complete v`; nothing is emitted, the NSM log and every other task are unchanged, and a
non-negative `v` names a fresh socket descriptor. -/

namespace ProvableZdr.Gate.Proof.Boot.K2c
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- The dispatch of PID 1's pending call. -/
theorem reply_run {s u : KernelState} {answers es} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ r, Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r ∧
      Engine.completeSyscall P s pid1 r = .next u es := by
  simp only [Engine.step,cur,Option.isNone_some,Bool.false_and,Bool.false_eq_true,
    ite_false,pend,Engine.replySyscall,mi.pid1.pid1Process.seccomp call] at step
  cases ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) with
  | error stop => rw [ran] at step; cases stop <;> contradiction
  | ok r =>
    rw [ran] at step
    exact ⟨r, rfl, step⟩

/-- What the reply to PID 1's `socket` leaves. -/
structure SocketReplied (s u : KernelState) (es : List Event) (entry : SyscallEntry) (task : Task)
    (v : BitVec 64) : Prop where
  events : es = []
  found : u.external.task? pid1 = some {task with phase := .user}
  current : u.external.current = some pid1
  context : Machine.ThreadContext.capture u = entry.complete v
  others : ∀ t, t ≠ pid1 → u.external.task? t = s.external.task? t
  nsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests
  fd : v.toNat < 2^63 → ∃ id status, descriptorFile? u pid1 v.toNat =
    some { target := .socket id, offset := 0, status := status } ∧ FreshSocket u.external id

theorem socket_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1) (cur : s.external.current = some pid1)
    (pend : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 41)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ v, SocketReplied s u es call.entry call.task v := by
  obtain ⟨_, row, phase⟩ := pendingSyscall_lookup call
  obtain ⟨_, _, regs, _, _⟩ := mi.pid1Ctx.pending row phase
  obtain ⟨family, kind, protocol⟩ := regs.socket (by rw [nr]; rfl)
  obtain ⟨r, ran, done_⟩ := reply_run mi call cur pend step
  rw [nr] at ran
  have events := Contracts.Reply.socket_create_reply_events inv family kind protocol ran done_
  have which : catalog.lookup 41 = some (Handler.returning (fun raw =>
      Socket.Create.execute (Socket.Create.Arguments.decode raw))) := rfl
  obtain ⟨v, last, space, post, body, out, sweep, eq⟩ := Files.dispatch_return which ran
  have postFacts := socket_body_post _ (fun created => socket_created_protocol family kind protocol created) body
  -- the driver sweep releases nothing: no KVM reference
  have clean : VM.NoKvm last.kernel := by
    apply Installs.socket_preserves VM.NoKvm _ _ _ mi.pid1.noKvm body
    · intro k table fd old
      exact ⟨old.files,old.vms⟩
    · intro k owner fd sockets id status flag old
      refine ⟨?_,old.vms⟩
      intro n file hit driver
      rw [openFiles_installOpenFile] at hit
      split at hit
      · cases hit; intro bad; cases bad
      · exact old.files _ _ hit driver
  change Kvm.releaseUnheld space last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ clean.allKvmReferenced] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  have tasks : r.kernel.tasks = s.external.tasks := eq ▸ postFacts.tasks
  have rowR : r.kernel.task? pid1 = some call.task := by
    simpa only [KernelData.task?, tasks] using row
  obtain ⟨parent, saved, rfl, _⟩ := quiet_return out
    (fun t got => mi.pid1.pid1Quiet.not_pending (by simpa only [KernelData.task?,tasks] using got))
    (fun t got => (mi.pid1.settled t (by simpa only [KernelData.task?,tasks] using got)).notify)
    done_
  obtain ⟨_, prow, pphase⟩ := pendingSyscall_lookup parent
  have ptask : parent.task = call.task := Option.some.inj (prow.symm.trans rowR)
  have pentry : parent.entry = call.entry := by
    have e : Task.Phase.syscall parent.entry = .syscall call.entry :=
      pphase.symm.trans ((congrArg Task.phase ptask).trans phase)
    injection e
  have curR : r.kernel.current = some pid1 := (eq ▸ postFacts.current).trans cur
  refine ⟨v, events, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Engine.resumeSyscall, task?_setTask, ptask]
  · exact curR
  · rw [pentry]; exact capture_installUser (call.entry.complete v) {s with external := r.kernel}
  · intro t ne
    simp [Engine.resumeSyscall, task?_setTask, Ne.symm ne]
    simp only [KernelData.task?, tasks]
  · show r.kernel.drivers.nsmRequests = _
    rw [eq]; exact postFacts.nsm
  · intro small
    obtain ⟨id, status, got, fresh⟩ := postFacts.fd small cur s
    refine ⟨id, status, ?_, ?_⟩
    · rw [← got, ← eq]
      unfold descriptorFile?
      simp [Engine.resumeSyscall, task?_setTask, rowR, ptask]
      rfl
    · change FreshSocket r.kernel id
      exact eq ▸ fresh

end ProvableZdr.Gate.Proof.Boot.K2c
