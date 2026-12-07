import ProvableZdr.Gate.Proof.Machine.Extra.VsockConnectHolder
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorMemory
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Dispatch

namespace ProvableZdr.Gate.Proof.VsockConnect
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame Procs

theorem Kept.memoryFrame {b k u} (old : Kept b k) (frame : Procs.MemoryFrame k u) : Kept b u := by
  cases frame; exact old.trans (Kept.tables rfl)

private theorem grow {b k} (old : Kept b k) (id start n perms kind) :
    Kept b (StackGrowth.grow k id start n perms kind) := by
  unfold StackGrowth.grow
  split <;> exact old.trans (Kept.tables rfl)

private theorem changingTask {k} (f : Task → Task) (heldWait : ∀ t, (f t).heldWait = t.heldWait) :
    Files.WriteActions.KernelKeeps (Kept k) (modifyCurrentTask f) := by
  intro c last v old ran
  obtain ⟨id,t,_,found,eq⟩ := run_modifyCurrentTask ran
  rw [eq]
  apply old.trans (Kept.set _)
  intro file held
  exact ⟨t,found,(heldWait t) ▸ held⟩

theorem Kept.underGrowth {k α} {op : SysM α} (good : Files.WriteActions.KernelKeeps (Kept k) op) :
    Files.WriteActions.KernelKeeps (Kept k) (growingStacks op) :=
  fun old ran => Installs.retry_fields (P := Kept k) (Q := Kept k) (fun _ id a n p t h => grow h id a n p t) (fun h body => good h body) old ran

theorem Kept.dispatchHandler {k nr raw answers cpu result handler}
    (which : catalog.lookup nr = some handler) (good : ∀ {last out},
      (handler raw).run {kernel := k,answers,cpu} = .ok (out,last) → Kept k last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok result) : Kept k result.kernel :=
  (Walk.dispatch_rel (post := fun _ => True) which (fun body => ⟨good body,trivial⟩)
    (fun h quiet => h.trans (Kept.tables quiet.tasks)) ran).1

theorem Kept.returningHandler {k nr raw answers cpu result} {f : RawArguments → SysM (BitVec 64)}
    (which : catalog.lookup nr = some (Handler.returning f)) (good : Files.WriteActions.KernelKeeps (Kept k) (f raw))
    (ran : Syscalls.execute k nr raw answers cpu = .ok result) : Kept k result.kernel := by
  apply Kept.dispatchHandler which _ ran
  intro last out act
  obtain ⟨_,inner,_⟩ := Walk.returning_run act
  exact good (Kept.refl _) inner

theorem Kept.memoryHandlers {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ descriptorMemoryCalls)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Kept s.external r.kernel := by
  have ready := Kept.refl s.external
  simp only [descriptorMemoryCalls, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with n | n | n | n | n | n | n | n | n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 10 from BitVec.eq_of_toNat_eq n] at ran
    exact Kept.returningHandler (f := fun a => Memory.Mprotect.execute (.decode a)) rfl
      (protect_body_preserves Kept.memoryFrame _) ran
  · rw [show Engine.syscallNumber call.entry.context = 11 from BitVec.eq_of_toNat_eq n] at ran
    exact Kept.returningHandler (f := fun a => Memory.Munmap.execute (.decode a)) rfl
      (unmap_body_preserves Kept.memoryFrame _) ran
  · rw [show Engine.syscallNumber call.entry.context = 12 from BitVec.eq_of_toNat_eq n] at ran
    exact Kept.returningHandler (f := fun a => Memory.Brk.execute (.decode a)) rfl
      (break_body_preserves Kept.memoryFrame _) ran
  · have nr : Engine.syscallNumber call.entry.context = 16 := BitVec.eq_of_toNat_eq n
    have site := ioctlSite mi call nr
    rw [nr] at ran
    apply Kept.dispatchHandler (handler := fun a => growingStacks (Ioctl.execute (.decode a))) rfl _ ran
    intro last out body
    exact (ioctl_body_preserves (S := Kept s.external) _ (fun _ id a n p kind h => grow h id a n p kind)
      Kept.memoryFrame (fun _ h => h.trans (Kept.tables rfl)) ready site body).1
  · rw [show Engine.syscallNumber call.entry.context = 34 from BitVec.eq_of_toNat_eq n] at ran
    rw [(pause_kernel call ran).1]
    obtain ⟨_, hit, phase⟩ := pendingSyscall_lookup call
    exact Kept.set (fun _ held => by cases held)
  · rw [show Engine.syscallNumber call.entry.context = 117 from BitVec.eq_of_toNat_eq n] at ran
    exact Kept.returningHandler (f := Setresid.execute .user) rfl
      (setresid_preserves _ _ (fun f => changingTask (fun t => {t with credentials := f t}) (fun _ => rfl))) ran
  · rw [show Engine.syscallNumber call.entry.context = 119 from BitVec.eq_of_toNat_eq n] at ran
    exact Kept.returningHandler (f := Setresid.execute .group) rfl
      (setresid_preserves _ _ (fun f => changingTask (fun t => {t with credentials := f t}) (fun _ => rfl))) ran
  · rw [show Engine.syscallNumber call.entry.context = 218 from BitVec.eq_of_toNat_eq n] at ran
    exact Kept.returningHandler (f := fun a => SetTidAddress.execute a.arg1) rfl
      (tid_address_preserves _ (changingTask (fun t => {t with clearChildTid := (Engine.syscallArguments call.entry.context).arg1}) (fun _ => rfl))) ran
  · rw [show Engine.syscallNumber call.entry.context = 228 from BitVec.eq_of_toNat_eq n] at ran
    apply Kept.returningHandler (f := fun a => growingStacks (Time.ClockGettime.execute (.decode a))) rfl _ ran
    apply Kept.underGrowth
    exact clock_body_preserves (property := Kept s.external) _ Kept.memoryFrame (fun _ _ h _ _ => h.trans (Kept.tables rfl))
      (fun v => changingTask (fun t => {t with processCpuSample := v}) (fun _ => rfl))
  · rw [show Engine.syscallNumber call.entry.context = 302 from BitVec.eq_of_toNat_eq n] at ran
    apply Kept.returningHandler (f := fun a => growingStacks (Prlimit64.execute (.decode a))) rfl _ ran
    exact Kept.underGrowth (prlimit_body (fun copy h => Kept.memoryFrame h (.copy copy))
      (fun _ _ _ _ h => h.trans (Kept.tables rfl)) _)
  · rw [show Engine.syscallNumber call.entry.context = 318 from BitVec.eq_of_toNat_eq n] at ran
    apply Kept.returningHandler (f := fun a => growingStacks (Getrandom.execute (.decode a))) rfl _ ran
    exact Kept.underGrowth (random_body_preserves Kept.memoryFrame (fun h => h.trans (Kept.tables rfl)) _)

end ProvableZdr.Gate.Proof.VsockConnect
