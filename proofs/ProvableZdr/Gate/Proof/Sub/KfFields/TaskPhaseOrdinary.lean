import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseBody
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

namespace ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame Procs Walk Sub.ChildExecPath
open Files.WriteActions (KernelKeeps)

private theorem tables {tid k u} (old : Peers tid k) (eq : u.tasks = k.tasks) : Peers tid u :=
  old.phaseFrame (.tables eq)

private theorem returning {tid k nr raw answers cpu r f} (initial : Peers tid k)
    (which : catalog.lookup nr = some (Handler.returning f)) (body : KernelKeeps (Peers tid) (f raw))
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Peers tid r.kernel := by
  obtain ⟨_, _, _, _, inner, _, sweep, eq⟩ := Files.dispatch_return which ran
  rw [eq]
  exact tables (body initial inner) (Files.driver_tasks sweep)

private theorem memory {tid a b} (old : Peers tid a) (frame : MemoryFrame a b) : Peers tid b := by
  cases frame; exact old

private theorem grow {tid a} (h : Peers tid a) (sid lo n pm kind) : Peers tid (StackGrowth.grow a sid lo n pm kind) :=
  tables h (Procs.grow_tables ..).1

private theorem growing {tid} {α : Type} {op : SysM α} (body : KernelKeeps (Peers tid) op) :
    KernelKeeps (Peers tid) (growingStacks op) :=
  fun old ran => Installs.retry_fields (P := Peers tid) (Q := Peers tid) (fun _ sid a n pm kind h => grow h sid a n pm kind) body old ran

private theorem task {tid} (f : Task → Task) (same : ∀ t, (f t).phase = t.phase) :
    KernelKeeps (Peers tid) (modifyCurrentTask f) := by
  intro c last v old ran
  obtain ⟨_, t, _, row, eq⟩ := run_modifyCurrentTask ran
  rw [eq]
  exact old.phaseFrame (.set row (f t) (fun _ => same t))

private theorem sync {tid a} (h : Peers tid a) (file) : Peers tid (a.syncFile file) :=
  tables h (Handlers.syncFile a file).tasks

theorem ordinary {s : KernelState} {tid answers r} (mi : MachineInv s) (old : Peers tid s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [2,3,8,9,10,11,12,16,33,34,41,158,218,228,293,302,318])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Peers tid r.kernel := by
  let raw := Engine.syscallArguments call.entry.context
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n
  · exact tables old (Files.open_dispatch_task_contexts ((BitVec.eq_of_toNat_eq (y := 2#64) n) ▸ ran)).1
  · exact tables old (Files.close_dispatch_tables mi.sockets ((BitVec.eq_of_toNat_eq (y := 3#64) n) ▸ ran)).2.1
  · rw [BitVec.eq_of_toNat_eq (y := 8#64) n] at ran
    exact returning old (f := fun a => Syscalls.Files.Lseek.execute (.decode a)) rfl
      (Seek.body_preserves (S := Peers tid) (fun old _ _ => old) _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 9#64) n] at ran
    exact returning old (f := fun a => Memory.Mmap.execute (.decode a)) rfl
      (MmapCall.body_preserves (S := Peers tid) memory sync _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 10#64) n] at ran
    exact returning old (f := fun a => Memory.Mprotect.execute (.decode a)) rfl (protect_body_preserves memory _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 11#64) n] at ran
    exact returning old (f := fun a => Memory.Munmap.execute (.decode a)) rfl (unmap_body_preserves memory _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 12#64) n] at ran
    exact returning old (f := fun a => Memory.Brk.execute (.decode a)) rfl (break_body_preserves memory _) ran
  · have nr := BitVec.eq_of_toNat_eq (y := 16#64) n
    apply (dispatch_rel (R := Peers tid) (post := fun _ => True)
      (handler := fun a => growingStacks (Ioctl.execute (.decode a))) rfl _ (fun old q => tables old q.tasks) (nr ▸ ran)).1
    intro last out body
    exact ⟨(ioctl_body_preserves (S := Peers tid) _ (fun _ sid a n pm kind h => grow h sid a n pm kind)
      memory (fun _ h => h) (old) (ChildCases.ioctlSite mi call nr) body).1,trivial⟩
  · exact tables old (Files.dup2_dispatch mi.sockets ((BitVec.eq_of_toNat_eq (y := 33#64) n) ▸ ran)).1.tasks
  · rw [(pause_kernel call ((BitVec.eq_of_toNat_eq (y := 34#64) n) ▸ ran)).1]
    exact fun q away t hit => old q away t (by rwa [task?_setTask, ite_eq_right (Ne.symm away)] at hit)
  · rw [BitVec.eq_of_toNat_eq (y := 41#64) n] at ran
    exact returning old (f := fun a => Socket.Create.execute (.decode a)) rfl
      (Installs.socket_preserves_at (Peers tid) (fun _ _ _ h _ => h) (fun _ _ _ _ _ _ _ h _ => h) _) ran
  · obtain ⟨_,rfl | rfl⟩ := arch_result mi call (BitVec.eq_of_toNat_eq n) ran
    · exact old
    · exact fun q away t hit => old q away t (by rwa [task?_setTask, ite_eq_right (Ne.symm away)] at hit)
  · rw [BitVec.eq_of_toNat_eq (y := 218#64) n] at ran
    exact returning old (f := fun a => SetTidAddress.execute a.arg1) rfl
      (tid_address_preserves raw.arg1 (task (fun t => {t with clearChildTid := raw.arg1}) (fun _ => rfl))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 228#64) n] at ran
    exact returning old (f := fun a => growingStacks (Time.ClockGettime.execute (.decode a))) rfl
      (growing (clock_body_preserves _ memory (fun _ _ h _ _ => h) (fun v => task (fun t => {t with processCpuSample := v}) (fun _ => rfl)))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 293#64) n] at ran
    exact returning old (f := fun a => growingStacks (Pipe.create a.arg1 (a.arg2.setWidth 32))) rfl
      (growing (Procs.pipe_body_preserves (S := Peers tid) (owns := fun _ => True) _ _ (fun _ _ => trivial)
        (fun _ _ _ {_ _ _} h body => memory h (MemoryFrame.write body))
        (fun _ _ _ _ _ _ _ _ _ h body => by cases body; exact h)
        (fun _ _ _ _ h body => by cases body; exact h))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 302#64) n] at ran
    exact returning old (f := fun a => growingStacks (Prlimit64.execute (.decode a))) rfl
      (growing (prlimit_body (fun copied prior => memory prior (.copy copied)) (fun _ _ _ _ h => h) _)) ran
  · rw [BitVec.eq_of_toNat_eq (y := 318#64) n] at ran
    exact returning old (f := fun a => growingStacks (Getrandom.execute (.decode a))) rfl
      (growing (random_body_preserves memory (fun h => h) _)) ran

theorem setters {s : KernelState} {tid answers r} (old : Peers tid s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (number : Engine.syscallNumber call.entry.context = 117 ∨ Engine.syscallNumber call.entry.context = 119)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Peers tid r.kernel := by
  have runSetter (kind : Setresid.Kind) {nr} (atNr : catalog.lookup nr = some (Handler.returning (Setresid.execute kind)))
      (done_ : Syscalls.execute s.external nr (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :=
    returning old atNr (setresid_preserves (S := Peers tid) kind _
      (fun f => task (fun t => {t with credentials := f t}) (fun _ => rfl))) done_
  rcases number with uid | gid
  · exact runSetter .user rfl (uid ▸ ran : Syscalls.execute s.external 117 _ _ _ = .ok r)
  · exact runSetter .group rfl (gid ▸ ran : Syscalls.execute s.external 119 _ _ _ = .ok r)

end ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
