import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.CredentialCompletion
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorMemory
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorWait
import ProvableZdr.Gate.Proof.Machine.ProcessArch
import ProvableZdr.Gate.Proof.Machine.ProcessClock
import ProvableZdr.Gate.Proof.Machine.ProcessInstall
import ProvableZdr.Gate.Proof.Machine.ProcessIoctl
import ProvableZdr.Gate.Proof.Machine.ProcessMmap
import ProvableZdr.Gate.Proof.Machine.ProcessRandom
import ProvableZdr.Gate.Proof.Machine.PrefixCore
import ProvableZdr.Gate.Proof.Files.DupDispatch
import ProvableZdr.Gate.Proof.Files.CloseHistory

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.CredentialLifetime
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame Procs Walk
open Files.WriteActions (KernelKeeps)

variable {tracked : Tid}
local notation "Kept" => TaskCredentials tracked

private theorem tables {k u : KernelData} (eq : u.tasks = k.tasks) : Kept k u := by
  simp only [TaskCredentials,KernelData.task?,eq]

private theorem returning {k nr raw answers cpu r f} (which : catalog.lookup nr = some (Handler.returning f))
    (body : KernelKeeps (Kept k) (f raw)) (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    Kept k r.kernel := by
  obtain ⟨_,_,_,_,inner,_,sweep,eq⟩ := Files.dispatch_return which ran
  rw [eq]
  exact Eq.trans (tables (Files.driver_tasks sweep)) (body (show Kept k k from rfl) inner)

private theorem memory {k a b} (old : Kept k a) (frame : MemoryFrame a b) : Kept k b := by
  cases frame
  exact old

private theorem grow {k a} (h : Kept k a) (id lo n pm kind) : Kept k (StackGrowth.grow a id lo n pm kind) := by
  unfold StackGrowth.grow
  split <;> exact h

private theorem growing {k} {α : Type} {op : SysM α} (body : KernelKeeps (Kept k) op) :
    KernelKeeps (Kept k) (growingStacks op) :=
  fun old ran => Installs.retry_fields (P := Kept k) (Q := Kept k) (fun _ _ _ _ _ _ h => grow h ..) body old ran

private theorem task {k} (f : Task → Task) (same : ∀ t, (f t).credentials = t.credentials) : KernelKeeps (Kept k) (modifyCurrentTask f) := by
  intro c last v h ran
  obtain ⟨_,t,_,row,eq⟩ := run_modifyCurrentTask ran
  rw [eq]
  exact Eq.trans (set row (same t)) h

private theorem sync {k u} (h : Kept k u) (file) : Kept k (u.syncFile file) :=
  Eq.trans (tables (Handlers.syncFile u file).tasks) h

/-- These returning and blocking gate handlers preserve the tracked task’s credentials, following Pid1Credentials.ordinary. -/
theorem ordinary {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [2,3,8,9,10,11,12,16,33,34,41,158,218,228,293,302,318])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Kept s.external r.kernel := by
  let raw := Engine.syscallArguments call.entry.context
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n
  · exact tables (Files.open_dispatch_task_contexts ((BitVec.eq_of_toNat_eq (y := 2#64) n) ▸ ran)).1
  · exact tables (Files.close_dispatch_tables mi.sockets ((BitVec.eq_of_toNat_eq (y := 3#64) n) ▸ ran)).2.1
  · rw [BitVec.eq_of_toNat_eq (y := 8#64) n] at ran
    exact returning (f := fun a => Syscalls.Files.Lseek.execute (.decode a)) rfl
      (Seek.body_preserves (S := Kept s.external) (fun old _ _ => old) _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 9#64) n] at ran
    exact returning (f := fun a => Memory.Mmap.execute (.decode a)) rfl
      (MmapCall.body_preserves (S := Kept s.external) memory sync _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 10#64) n] at ran
    exact returning (f := fun a => Memory.Mprotect.execute (.decode a)) rfl (protect_body_preserves memory _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 11#64) n] at ran
    exact returning (f := fun a => Memory.Munmap.execute (.decode a)) rfl (unmap_body_preserves memory _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 12#64) n] at ran
    exact returning (f := fun a => Memory.Brk.execute (.decode a)) rfl (break_body_preserves memory _) ran
  · have nr := BitVec.eq_of_toNat_eq (y := 16#64) n
    apply (dispatch_rel (R := Kept s.external) (post := fun _ => True)
      (handler := fun a => growingStacks (Ioctl.execute (.decode a))) rfl _ (fun old q => Eq.trans (tables q.tasks) old) (nr ▸ ran)).1
    intro last out body
    exact ⟨(ioctl_body_preserves (S := Kept s.external) _ (fun _ _ _ _ _ _ h => grow h ..)
      memory (fun _ h => h) (show Kept s.external s.external from rfl) (ChildCases.ioctlSite mi call nr) body).1,trivial⟩
  · exact tables (Files.dup2_dispatch mi.sockets ((BitVec.eq_of_toNat_eq (y := 33#64) n) ▸ ran)).1.tasks
  · rw [(pause_kernel call ((BitVec.eq_of_toNat_eq (y := 34#64) n) ▸ ran)).1]
    exact set (pendingSyscall_lookup call).2.1 rfl
  · rw [BitVec.eq_of_toNat_eq (y := 41#64) n] at ran
    exact returning (f := fun a => Socket.Create.execute (.decode a)) rfl
      (Installs.socket_preserves_at (Kept s.external) (fun _ _ _ h _ => h) (fun _ _ _ _ _ _ _ h _ => h) _) ran
  · obtain ⟨_,rfl | rfl⟩ := arch_result mi call (BitVec.eq_of_toNat_eq n) ran
    · rfl
    · exact set (pendingSyscall_lookup call).2.1 rfl
  · rw [BitVec.eq_of_toNat_eq (y := 218#64) n] at ran
    exact returning (f := fun a => SetTidAddress.execute a.arg1) rfl
      (tid_address_preserves raw.arg1 (task (fun t => {t with clearChildTid := raw.arg1}) (fun _ => rfl))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 228#64) n] at ran
    exact returning (f := fun a => growingStacks (Time.ClockGettime.execute (.decode a))) rfl
      (growing (clock_body_preserves _ memory (fun _ _ h _ _ => h) (fun v => task (fun t => {t with processCpuSample := v}) (fun _ => rfl)))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 293#64) n] at ran
    exact returning (f := fun a => growingStacks (Pipe.create a.arg1 (a.arg2.setWidth 32))) rfl
      (growing (Procs.pipe_body_preserves (S := Kept s.external) (owns := fun _ => True) _ _ (fun _ _ => trivial)
        (fun _ _ _ {_ _ _} h body => memory h (MemoryFrame.write body))
        (fun _ _ _ _ _ _ _ _ _ h body => by cases body; exact h)
        (fun _ _ _ _ h body => by cases body; exact h))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 302#64) n] at ran
    exact returning (f := fun a => growingStacks (Prlimit64.execute (.decode a))) rfl
      (growing (prlimit_body (fun copied prior => memory prior (.copy copied)) (fun _ _ _ _ h => h) _)) ran
  · rw [BitVec.eq_of_toNat_eq (y := 318#64) n] at ran
    exact returning (f := fun a => growingStacks (Getrandom.execute (.decode a))) rfl
      (growing (random_body_preserves memory (fun h => h) _)) ran


end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.CredentialLifetime
