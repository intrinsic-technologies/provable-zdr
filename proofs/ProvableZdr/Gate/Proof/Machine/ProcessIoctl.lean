import ProvableZdr.Gate.Proof.Machine.ProcessHandlers
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

open Files.WriteActions.KernelKeeps in
theorem nsm_preserves_write {S : KernelData → Prop} (command addr : BitVec 64)
    (write : ∀ p bytes full, Files.WriteActions.KernelKeeps S (writeUserBytes p bytes full))
    (log : ∀ {k} request, S k → S {k with drivers.nsmRequests := k.drivers.nsmRequests.push request}) :
    Files.WriteActions.KernelKeeps S (Nsm.ioctl command addr) := by
  have record (request) : Files.WriteActions.KernelKeeps S
      (modifyKernel fun k => {k with drivers.nsmRequests := k.drivers.nsmRequests.push request}) := by
    rintro _ _ _ h ⟨⟩; exact log _ h
  have read (addr count) : Files.WriteActions.KernelKeeps S (readUserBytes addr count) :=
    fun h ran => Walk.Reads.readBytes _ _ ran ▸ h
  -- The ioctl reads the device's response as an `Nsm.Choice` (lean-x86).
  have choice (capacity) : Files.WriteActions.KernelKeeps S (Nsm.Choice.read capacity) := by
    unfold Nsm.Choice.read
    repeat' (try dsimp only) <;> first
      | with_reducible exact answer
      | with_reducible apply ret
      | with_reducible apply stop
      | with_reducible apply branch
      | with_reducible refine seq ?_ (fun _ => ?_)
      | split
  unfold Nsm.ioctl
  repeat' (try dsimp only) <;> first
    | with_reducible exact choice _
    | with_reducible exact read ..
    | with_reducible exact write ..
    | with_reducible exact record _
    | with_reducible exact answer
    | with_reducible apply ret
    | with_reducible apply stop
    | with_reducible apply branch
    | with_reducible refine seq ?_ (fun _ => ?_)
    | split

/-- For a measured ioctl, stack growth, user copies and recording the NSM request
cover every kernel update before driver release. -/
theorem ioctl_body_preserves {S : KernelData → Prop} (args : Ioctl.Arguments) {ctx last : Context} {out}
    (grows : ∀ k id p n perm kind, S k → S (StackGrowth.grow k id p n perm kind))
    (memory : ∀ {k u}, S k → MemoryFrame k u → S u)
    (log : ∀ {k} request, S k → S {k with drivers.nsmRequests := k.drivers.nsmRequests.push request})
    (old : S ctx.kernel) (site : Transfers.IoctlSite args.descriptor.toNat ctx.kernel)
    (ran : (growingStacks (Ioctl.execute args)).run ctx = .ok (out,last)) :
    S last.kernel ∧ ∃ v, out = .returns v := by
  refine Walk.retry_exit (P := fun k => S k ∧ Transfers.IoctlSite args.descriptor.toNat k)
    (Q := fun out k => S k ∧ ∃ v, out = .returns v)
    (fun k id p n perm kind h => ⟨grows k id p n perm kind h.1, h.2.grow id p n perm kind⟩)
    ?_ ⟨old, site⟩ ran
  rintro c final value ⟨h, atFd⟩ action
  obtain ⟨v, rfl, unchanged | ⟨start, eq, inner⟩⟩ := Transfers.ioctl_result args atFd action
  · exact ⟨unchanged ▸ h, v, rfl⟩
  · exact ⟨nsm_preserves_write _ _ (fun _ _ _ => fun h w => memory h (MemoryFrame.write w)) log (eq ▸ h) inner, v, rfl⟩

theorem ioctl_completed {s u : KernelState} {child tid answers r es}
    (mi : MachineInv s) (old : Facts s.external child) (call : KernelData.PendingSyscall s.external tid)
    (number : Engine.syscallNumber call.entry.context = 16)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  let args := Ioctl.Arguments.decode (Engine.syscallArguments call.entry.context)
  have site := ChildCases.ioctlSite mi call number
  rw [number] at ran
  apply HandlerResult.complete _ done_
  apply Handles.dispatchAt (handler := fun a => growingStacks (Ioctl.execute (.decode a))) rfl _ ran
  intro out mid body
  have log {k} (request) (h : HandlerState child k) :
      HandlerState child {k with drivers.nsmRequests := k.drivers.nsmRequests.push request} := by
    have f := h.facts
    exact ⟨⟨f.domain.of_domains (fun _ m => m) (fun _ m => m), f.tasks, f.groups,
      f.fork.of_tables rfl rfl rfl, f.parents.of_processes rfl, f.leaders.of_tables rfl,
      f.noNotification, f.initParent.of_processes rfl, f.waits.of_tasks rfl⟩,
      ⟨h.noKvm.files, h.noKvm.vms⟩, ⟨h.ready.root, h.ready.init, h.ready.actions⟩, h.empty⟩
  obtain ⟨kept, v, rfl⟩ := ioctl_body_preserves (S := HandlerState child)
    (ctx := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩) args
    (fun _ id p n perm kind h => h.grow id p n perm kind) (fun h frame => h.memory frame)
    log (HandlerState.of_machine mi old) site body
  exact .returned v kept

end ProvableZdr.Gate.Proof.Procs
