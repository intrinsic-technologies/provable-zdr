import ProvableZdr.Gate.Proof.Sub.KfFields.Pid1Credentials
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

namespace ProvableZdr.Gate.Proof.Sub.KfFields.Pid1Credentials
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame Procs Walk
open Files.WriteActions (KernelKeeps)

private theorem tables {q : Tid} {k u : KernelData} (eq : u.tasks = k.tasks) : KeptAt q k u := by
  simp only [KeptAt,KernelData.task?,eq]

private theorem returning {q : Tid} {k nr raw answers cpu r f} (which : catalog.lookup nr = some (Handler.returning f))
    (body : KernelKeeps (KeptAt q k) (f raw)) (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    KeptAt q k r.kernel := by
  obtain ⟨_,_,_,_,inner,_,sweep,eq⟩ := Files.dispatch_return which ran
  rw [eq]
  exact Eq.trans (tables (Files.driver_tasks sweep)) (body (show KeptAt q k k from rfl) inner)

private theorem memory {q : Tid} {k a b} (old : KeptAt q k a) (frame : MemoryFrame a b) : KeptAt q k b := by
  cases frame
  exact old

private theorem grow {q : Tid} {k a} (h : KeptAt q k a) (id lo n pm kind) : KeptAt q k (StackGrowth.grow a id lo n pm kind) := by
  unfold StackGrowth.grow
  split <;> exact h

private theorem growing {q : Tid} {k} {α : Type} {op : SysM α} (body : KernelKeeps (KeptAt q k) op) :
    KernelKeeps (KeptAt q k) (growingStacks op) :=
  fun old ran => Installs.retry_fields (P := KeptAt q k) (Q := KeptAt q k) (fun _ _ _ _ _ _ h => grow h ..) body old ran

private theorem task {q : Tid} {k} (f : Task → Task) (same : ∀ t, (f t).credentials = t.credentials) : KernelKeeps (KeptAt q k) (modifyCurrentTask f) := by
  intro c last v h ran
  obtain ⟨_,t,_,row,eq⟩ := run_modifyCurrentTask ran
  rw [eq]
  exact Eq.trans (setAt q row (same t)) h

private theorem sync {q : Tid} {k u} (h : KeptAt q k u) (file) : KeptAt q k (u.syncFile file) :=
  Eq.trans (tables (Handlers.syncFile u file).tasks) h

/-- These returning and blocking gate handlers preserve the observed task's complete credentials. -/
theorem ordinaryAt (q : Tid) {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [2,3,8,9,10,11,12,16,33,34,41,158,218,228,293,302,318])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    KeptAt q s.external r.kernel := by
  let raw := Engine.syscallArguments call.entry.context
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n
  · exact tables (Files.open_dispatch_task_contexts ((BitVec.eq_of_toNat_eq (y := 2#64) n) ▸ ran)).1
  · exact tables (Files.close_dispatch_tables mi.sockets ((BitVec.eq_of_toNat_eq (y := 3#64) n) ▸ ran)).2.1
  · rw [BitVec.eq_of_toNat_eq (y := 8#64) n] at ran
    exact returning (f := fun a => Syscalls.Files.Lseek.execute (.decode a)) rfl
      (Seek.body_preserves (S := KeptAt q s.external) (fun old _ _ => old) _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 9#64) n] at ran
    exact returning (f := fun a => Memory.Mmap.execute (.decode a)) rfl
      (MmapCall.body_preserves (S := KeptAt q s.external) memory sync _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 10#64) n] at ran
    exact returning (f := fun a => Memory.Mprotect.execute (.decode a)) rfl (protect_body_preserves memory _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 11#64) n] at ran
    exact returning (f := fun a => Memory.Munmap.execute (.decode a)) rfl (unmap_body_preserves memory _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 12#64) n] at ran
    exact returning (f := fun a => Memory.Brk.execute (.decode a)) rfl (break_body_preserves memory _) ran
  · have nr := BitVec.eq_of_toNat_eq (y := 16#64) n
    apply (dispatch_rel (R := KeptAt q s.external) (post := fun _ => True)
      (handler := fun a => growingStacks (Ioctl.execute (.decode a))) rfl _ (fun old q => Eq.trans (tables q.tasks) old) (nr ▸ ran)).1
    intro last out body
    exact ⟨(ioctl_body_preserves (S := KeptAt q s.external) _ (fun _ _ _ _ _ _ h => grow h ..)
      memory (fun _ h => h) (show KeptAt q s.external s.external from rfl) (ChildCases.ioctlSite mi call nr) body).1,trivial⟩
  · exact tables (Files.dup2_dispatch mi.sockets ((BitVec.eq_of_toNat_eq (y := 33#64) n) ▸ ran)).1.tasks
  · rw [(pause_kernel call ((BitVec.eq_of_toNat_eq (y := 34#64) n) ▸ ran)).1]
    exact setAt q (pendingSyscall_lookup call).2.1 rfl
  · rw [BitVec.eq_of_toNat_eq (y := 41#64) n] at ran
    exact returning (f := fun a => Socket.Create.execute (.decode a)) rfl
      (Installs.socket_preserves_at (KeptAt q s.external) (fun _ _ _ h _ => h) (fun _ _ _ _ _ _ _ h _ => h) _) ran
  · obtain ⟨_,rfl | rfl⟩ := arch_result mi call (BitVec.eq_of_toNat_eq n) ran
    · rfl
    · exact setAt q (pendingSyscall_lookup call).2.1 rfl
  · rw [BitVec.eq_of_toNat_eq (y := 218#64) n] at ran
    exact returning (f := fun a => SetTidAddress.execute a.arg1) rfl
      (tid_address_preserves raw.arg1 (task (fun t => {t with clearChildTid := raw.arg1}) (fun _ => rfl))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 228#64) n] at ran
    exact returning (f := fun a => growingStacks (Time.ClockGettime.execute (.decode a))) rfl
      (growing (clock_body_preserves _ memory (fun _ _ h _ _ => h) (fun v => task (fun t => {t with processCpuSample := v}) (fun _ => rfl)))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 293#64) n] at ran
    exact returning (f := fun a => growingStacks (Pipe.create a.arg1 (a.arg2.setWidth 32))) rfl
      (growing (Procs.pipe_body_preserves (S := KeptAt q s.external) (owns := fun _ => True) _ _ (fun _ _ => trivial)
        (fun _ _ _ {_ _ _} h body => memory h (MemoryFrame.write body))
        (fun _ _ _ _ _ _ _ _ _ h body => by cases body; exact h)
        (fun _ _ _ _ h body => by cases body; exact h))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 302#64) n] at ran
    exact returning (f := fun a => growingStacks (Prlimit64.execute (.decode a))) rfl
      (growing (prlimit_body (fun copied prior => memory prior (.copy copied)) (fun _ _ _ _ h => h) _)) ran
  · rw [BitVec.eq_of_toNat_eq (y := 318#64) n] at ran
    exact returning (f := fun a => growingStacks (Getrandom.execute (.decode a))) rfl
      (growing (random_body_preserves memory (fun h => h) _)) ran


theorem ordinary {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [2,3,8,9,10,11,12,16,33,34,41,158,218,228,293,302,318])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Kept s.external r.kernel :=
  ordinaryAt pid1 mi call member ran

/-- Each setres operation updates only the task that issued it. -/
theorem child_setter {s : KernelState} {tid answers r}
    (call : KernelData.PendingSyscall s.external tid) (other : tid ≠ pid1)
    (number : Engine.syscallNumber call.entry.context = 117 ∨ Engine.syscallNumber call.entry.context = 119)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Kept s.external r.kernel := by
  let F := fun k : KernelData => k.current = some tid ∧ Kept s.external k
  have initial : F s.external := ⟨call.selected,rfl⟩
  have update (f : Task → Credentials) : KernelKeeps F
      (modifyCurrentTask (fun t => {t with credentials := f t})) := by
    intro c last v h body
    obtain ⟨id,t,chosen,row,eq⟩ := run_modifyCurrentTask body
    have eqId : id = tid := Option.some.inj (chosen.symm.trans h.1)
    subst id
    rw [eq]
    refine ⟨h.1,?_⟩
    unfold Kept
    rw [task?_setTask,ite_eq_right other]
    exact h.2
  have runSetter (kind : Setresid.Kind) {nr} (catalogAt : catalog.lookup nr = some (Handler.returning (Setresid.execute kind)))
      (done_ : Syscalls.execute s.external nr (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
      Kept s.external r.kernel := by
    obtain ⟨_,_,_,_,body,_,sweep,eq⟩ := Files.dispatch_return catalogAt done_
    have held := setresid_preserves (S := F) kind _ update initial body
    rw [eq]
    exact Eq.trans (tables (q := pid1) (Files.driver_tasks sweep)) held.2
  rcases number with uid | gid
  · exact runSetter .user rfl (uid ▸ ran : Syscalls.execute s.external 117 _ _ _ = .ok r)
  · exact runSetter .group rfl (gid ▸ ran : Syscalls.execute s.external 119 _ _ _ = .ok r)

end ProvableZdr.Gate.Proof.Sub.KfFields.Pid1Credentials
