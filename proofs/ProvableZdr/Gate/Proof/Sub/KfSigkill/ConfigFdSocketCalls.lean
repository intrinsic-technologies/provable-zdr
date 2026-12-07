import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeer
import ProvableZdr.Gate.Proof.Sub.KfFields.ParentRawRows
import ProvableZdr.Gate.Proof.Machine.ProcessClock
import ProvableZdr.Gate.Proof.Machine.ProcessRandom
import ProvableZdr.Gate.Proof.Machine.ProcessInstall
import ProvableZdr.Gate.Proof.Machine.ProcessWaitScan
import ProvableZdr.Gate.Proof.Machine.ProcessKill
import ProvableZdr.Gate.Proof.Machine.Extra.ForkReply

/-! Socket-table projections of the handler walks used in `KfFields.ParentRaw.ordinary`
and `KernelStop.Pid1SocketFiles.BootStorage.devices`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.SocketTableFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Procs KernelFrame

def Same (k u : KernelData) : Prop := u.sockets = k.sockets

private theorem memory {k a b} (old : Same k a) (m : MemoryFrame a b) : Same k b := by
  cases m
  exact old

private theorem grow {k a} (old : Same k a) (id lo n pm kind) :
    Same k (StackGrowth.grow a id lo n pm kind) := by
  unfold StackGrowth.grow
  split <;> exact old

private theorem growing {k} {α : Type} {op : SysM α} (body : Files.WriteActions.KernelKeeps (Same k) op) :
    Files.WriteActions.KernelKeeps (Same k) (growingStacks op) :=
  fun old ran => Installs.retry_fields (P := Same k) (Q := Same k) (fun _ _ _ _ _ _ h => grow h ..) body old ran

private theorem fill {k a} (old : Same k a) (file : FileId) (indices : List Nat) :
    Same k (a.fillHoles file indices) := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := Same k) _ _ old
  intro v h i _
  repeat first | exact h | split

private theorem sync {k a} (old : Same k a) (file) : Same k (a.syncFile file) := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact old
  · split <;> exact fill old _ _

private theorem changingTask {k : KernelData} (f : Task → Task) :
    Files.WriteActions.KernelKeeps (Same k) (modifyCurrentTask f) := by
  intro ctx last v old ran
  obtain ⟨_, _, _, _, kernel⟩ := run_modifyCurrentTask ran
  exact kernel ▸ old

private theorem dispatch {k nr raw answers cpu r op} (which : catalog.lookup nr = some op)
    (body : ∀ {mid out}, (op raw).run ⟨k,answers,[],none,cpu⟩ = .ok (out,mid) → Same k mid.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Same k r.kernel := by
  unfold Syscalls.execute at ran
  rw [which] at ran
  obtain ⟨last,wrapped,finished⟩ := Walk.runOutcome_ok ran
  rw [finished]
  unfold withDriverReleaseOnReturn at wrapped
  obtain ⟨out,mid,act,tail⟩ := run_bind_ok wrapped
  have old := body act
  dsimp only at tail
  split at tail
  · obtain ⟨t,c1,lookup,tail⟩ := run_bind_ok tail
    rw [(run_getCurrentTask lookup).1] at tail
    obtain ⟨_,c2,sweep,tail⟩ := run_bind_ok tail
    have finish := (Prod.mk.inj (Except.ok.inj tail)).2
    exact finish ▸ ((Files.driver_frame sweep).1.trans old)
  · exact (Prod.mk.inj (Except.ok.inj tail)).2 ▸ old

private theorem returning {k nr raw answers cpu r f} (which : catalog.lookup nr = some (Handler.returning f))
    (body : Files.WriteActions.KernelKeeps (Same k) (f raw))
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Same k r.kernel := by
  obtain ⟨_,last,_,post,one,_,rel,eq⟩ := Files.dispatch_return which ran
  rw [eq]
  exact (Files.driver_frame rel).1.trans (body (show Same k k from rfl) one)

private theorem block {k} (w : Wait) : Files.WriteActions.KernelKeeps (Same k) (Syscalls.block w) := by
  intro c l v h ran
  obtain ⟨_, _, _, _, _, _, _, change⟩ := Contracts.Attempt.block_run_frame ran
  exact change ▸ h

private theorem waitScan {k} (target status usage nohang) : Files.WriteActions.KernelKeeps (Same k)
    ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target status usage nohang) := by
  intro ctx last out h ran
  cases WaitCall.scan ran with
  | unchanged _ eq => exact eq ▸ h
  | parked act => exact block _ h act
  | reaped _ _ _ _ _ _ _ _ _ writes =>
    apply memory _ writes
    exact h

private theorem wait {k} (raw : RawArguments) : Files.WriteActions.KernelKeeps (Same k) (Wait4.execute raw) := by
  unfold Wait4.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | with_reducible exact waitScan ..
    | with_reducible apply Files.WriteActions.KernelKeeps.ret
    | with_reducible apply Files.WriteActions.KernelKeeps.stop
    | with_reducible refine Files.WriteActions.KernelKeeps.seq (Files.WriteActions.KernelKeeps.stop _) (fun _ => ?_)
    | split

private theorem wake (k : KernelData) (pid : ProcessId) (tid : Tid) :
    Same k (k.wakeForSignal pid tid Signal.SIGKILL).1 := by
  unfold KernelData.wakeForSignal
  dsimp only
  repeat first | rfl | split

private theorem killEffect {k m pid tid} (change : Contracts.Sink.ChildKillEffect k pid tid m) : Same k m := by
  cases change <;> first | rfl | exact wake _ _ _

def numbers : List Nat := [8, 9, 10, 11, 12, 16, 117, 119, 158, 218, 302, 228, 293, 318, 57, 61, 62, 230]

/-- These raw handlers preserve the entire socket table, including when a user-memory access
retries after stack growth and when the return path sweeps driver references. -/
theorem raw {h s w tid answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ numbers)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    r.kernel.sockets = s.external.sockets := by
  let raw := Engine.syscallArguments call.entry.context
  simp only [numbers, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n
  · rw [BitVec.eq_of_toNat_eq (y := 8#64) n] at ran
    exact returning (f := fun a => Syscalls.Files.Lseek.execute (.decode a)) rfl
      (Seek.body_preserves (S := Same s.external) (fun old _ _ => old) _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 9#64) n] at ran
    exact returning (f := fun a => Memory.Mmap.execute (.decode a)) rfl
      (MmapCall.body_preserves (S := Same s.external) memory sync _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 10#64) n] at ran
    exact returning (f := fun a => Memory.Mprotect.execute (.decode a)) rfl (protect_body_preserves memory _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 11#64) n] at ran
    exact returning (f := fun a => Memory.Munmap.execute (.decode a)) rfl (unmap_body_preserves memory _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 12#64) n] at ran
    exact returning (f := fun a => Memory.Brk.execute (.decode a)) rfl (break_body_preserves memory _) ran
  · have nr := BitVec.eq_of_toNat_eq (y := 16#64) n
    apply dispatch (op := fun a => growingStacks (Ioctl.execute (.decode a))) rfl _ (nr ▸ ran)
    intro last out body
    exact (ioctl_body_preserves (S := Same s.external) _ (fun _ _ _ _ _ _ h => grow h ..)
      memory (fun _ h => h) (show Same s.external s.external from rfl) (ChildCases.ioctlSite mi call nr) body).1
  · rw [BitVec.eq_of_toNat_eq (y := 117#64) n] at ran
    exact returning (f := Setresid.execute .user) rfl
      (setresid_preserves _ _ (fun f => changingTask (fun t => {t with credentials := f t}))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 119#64) n] at ran
    exact returning (f := Setresid.execute .group) rfl
      (setresid_preserves _ _ (fun f => changingTask (fun t => {t with credentials := f t}))) ran
  · obtain ⟨_,rfl | rfl⟩ := arch_result mi call (BitVec.eq_of_toNat_eq n) ran
    · rfl
    · rfl
  · rw [BitVec.eq_of_toNat_eq (y := 218#64) n] at ran
    exact returning (f := fun a => SetTidAddress.execute a.arg1) rfl
      (tid_address_preserves raw.arg1 (changingTask (fun t => {t with clearChildTid := raw.arg1}))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 302#64) n] at ran
    exact returning (f := fun a => growingStacks (Prlimit64.execute (.decode a))) rfl
      (growing (prlimit_body (fun copy old => memory old (.copy copy)) (fun _ _ _ _ h => h) _)) ran
  · rw [BitVec.eq_of_toNat_eq (y := 228#64) n] at ran
    apply returning (f := fun raw => growingStacks (Time.ClockGettime.execute (.decode raw))) rfl _ ran
    exact growing (clock_body_preserves _ memory (fun _ _ h _ _ => h) (fun _ => changingTask _))
  · rw [BitVec.eq_of_toNat_eq (y := 293#64) n] at ran
    apply returning (f := fun raw => growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32))) rfl _ ran
    apply growing
    refine pipe_body_preserves (S := Same s.external) (owns := fun _ => True) _ _ (fun _ _ => trivial) ?_ ?_ ?_
    · intro _ _ _ c l v h act
      exact memory h (.write act)
    · rintro _ _ _ _ _ _ _ _ _ h ⟨⟩; exact h
    · rintro _ _ _ _ h ⟨⟩; exact h
  · rw [BitVec.eq_of_toNat_eq (y := 318#64) n] at ran
    exact returning (f := fun raw => growingStacks (Getrandom.execute (.decode raw))) rfl
      (growing (random_body_preserves memory (fun h => h) _)) ran
  · have nr := BitVec.eq_of_toNat_eq (y := 57#64) n
    have parent : tid = pid1 := by
      apply Classical.byContradiction
      intro child
      have census := mi.childCalls.pending_number child call
      rw [nr] at census
      exact absurd census (by decide +kernel)
    subst tid
    obtain ⟨selected, found, phase⟩ := pendingSyscall_lookup call
    have current : s.external.currentTask? = some call.task := by simp [KernelData.currentTask?, selected, found]
    obtain ⟨_, last, _, _, run, _, sweep, eq⟩ := Files.dispatch_return
      (show catalog.lookup (57#64) = some (Handler.returning (fun _ => Fork.execute)) from rfl) (nr ▸ ran)
    rw [eq]
    apply (Files.driver_frame sweep).1.trans
    rcases Extra.KernelStop.ForkReply.raw_cases selected current phase run with same |
      ⟨id, rest, proc, space, ft, fs, rfl, rfl, lo, hi, fresh, process, vm, table, context, spec⟩
    · exact congrArg KernelData.sockets same
    · obtain ⟨_, _, _, _, _, _, sockets, _⟩ := Extra.KernelStop.ForkReply.shape selected current phase
        process vm table context spec id lo hi fresh rest _ run
      exact sockets
  · rw [BitVec.eq_of_toNat_eq (y := 61#64) n] at ran
    exact dispatch (op := fun raw => growingStacks (Wait4.execute raw)) rfl
      (fun act => growing (wait _) (show Same s.external s.external from rfl) act) ran
  · have nr := BitVec.eq_of_toNat_eq (y := 62#64) n
    have parent : tid = pid1 := by
      apply Classical.byContradiction
      intro child
      have census := mi.childCalls.pending_number child call
      rw [nr] at census
      exact absurd census (by decide +kernel)
    subst tid
    apply dispatch (op := Kill.execute) rfl _ (nr ▸ ran)
    intro last out act
    obtain ⟨_, _, change⟩ := KillCall.handlerEffect inv call nr act
    exact killEffect change
  · rw [BitVec.eq_of_toNat_eq (y := 230#64) n] at ran
    apply dispatch (op := fun a => growingStacks (Time.Nanosleep.execute (.decode a))) rfl _ ran
    intro last out act
    apply growing _ (show Same s.external s.external from rfl) act
    apply sleep_outcomes (T := fun _ => Same s.external) _ (fun _ _ h => h)
    · exact changingTask _
    · intro clock ctx l v h tick
      obtain ⟨_, eq⟩ := Contracts.Sink.read_time_kernel tick
      exact eq ▸ h
    · intro _; exact block _

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.SocketTableFrame
