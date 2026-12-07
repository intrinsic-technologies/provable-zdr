import ProvableZdr.Gate.Proof.Sub.KfFields.LimitFrames
import ProvableZdr.Gate.Proof.Sub.KfFields.ParentRawRows
import ProvableZdr.Gate.Proof.Sub.KfFields.ParentHost

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame Procs Walk
open Files.WriteActions (KernelKeeps)

private def Groups (k u : KernelData) := u.processes = k.processes

private theorem returning {k nr raw answers cpu r f} (which : catalog.lookup nr = some (Handler.returning f))
    (body : KernelKeeps (Groups k) (f raw)) (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    Groups k r.kernel := by
  obtain ⟨_,_,_,_,inner,_,sweep,eq⟩ := Files.dispatch_return which ran
  rw [eq]
  exact (Files.driver_processes sweep).trans (body (show Groups k k from rfl) inner)

private theorem memory {k a b} (old : Groups k a) (frame : MemoryFrame a b) : Groups k b := by
  cases frame
  exact old

private theorem grow {k a} (h : Groups k a) (id lo n pm kind) : Groups k (StackGrowth.grow a id lo n pm kind) := by
  unfold StackGrowth.grow
  split <;> exact h

private theorem growing {k} {α : Type} {op : SysM α} (body : KernelKeeps (Groups k) op) :
    KernelKeeps (Groups k) (growingStacks op) :=
  fun old ran => Installs.retry_fields (P := Groups k) (Q := Groups k) (fun _ _ _ _ _ _ h => grow h ..) body old ran

private theorem task {k} (f : Task → Task) : KernelKeeps (Groups k) (modifyCurrentTask f) := by
  intro c last v h ran
  obtain ⟨_,_,_,_,eq⟩ := run_modifyCurrentTask ran
  rw [eq]
  exact h

private theorem sync {k u} (h : Groups k u) (file) : Groups k (u.syncFile file) :=
  (Handlers.syncFile u file).processes.trans h

/-- These handlers can update memory, files, descriptors, or task-local registers.
They retain the whole Walk.process table through the driver release. -/
theorem ordinary_groups {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [2,3,8,9,10,11,12,16,33,34,41,117,119,158,218,293,318])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    r.kernel.processes = s.external.processes := by
  let raw := Engine.syscallArguments call.entry.context
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n
  · obtain ⟨_,_,_,groups,_⟩ := Files.open_dispatch_process_tables ((BitVec.eq_of_toNat_eq (y := 2#64) n) ▸ ran)
    exact groups
  · rw [BitVec.eq_of_toNat_eq (y := 3#64) n] at ran
    obtain ⟨_,last,_,_,body,_,sweep,eq⟩ := Files.dispatch_return
      (show catalog.lookup 3 = some (Handler.returning fun raw => Syscalls.Files.Close.execute (.decode raw)) from rfl) ran
    rw [eq]
    apply (Files.driver_processes sweep).trans
    rcases Files.close_run_release _ body with eq | ⟨tbl,fd,opened,ev,rel⟩
    · rw [eq]
    · exact (Quiet.releaseChecked (k := s.external.modifyFileTable tbl (·.erase fd)) mi.sockets rel).processes
  · rw [BitVec.eq_of_toNat_eq (y := 8#64) n] at ran
    exact returning (f := fun a => Syscalls.Files.Lseek.execute (.decode a)) rfl
      (Seek.body_preserves (S := Groups s.external) (fun old _ _ => old) _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 9#64) n] at ran
    exact returning (f := fun a => Memory.Mmap.execute (.decode a)) rfl
      (MmapCall.body_preserves (S := Groups s.external) memory sync _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 10#64) n] at ran
    exact returning (f := fun a => Memory.Mprotect.execute (.decode a)) rfl (protect_body_preserves memory _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 11#64) n] at ran
    exact returning (f := fun a => Memory.Munmap.execute (.decode a)) rfl (unmap_body_preserves memory _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 12#64) n] at ran
    exact returning (f := fun a => Memory.Brk.execute (.decode a)) rfl (break_body_preserves memory _) ran
  · have nr := BitVec.eq_of_toNat_eq (y := 16#64) n
    apply (dispatch_rel (R := Groups s.external) (post := fun _ => True)
      (handler := fun a => growingStacks (Ioctl.execute (.decode a))) rfl _ (fun old q => q.processes.trans old) (nr ▸ ran)).1
    intro last out body
    exact ⟨(ioctl_body_preserves (S := Groups s.external) _ (fun _ _ _ _ _ _ h => grow h ..)
      memory (fun _ h => h) (show Groups s.external s.external from rfl) (ChildCases.ioctlSite mi call nr) body).1,trivial⟩
  · rw [BitVec.eq_of_toNat_eq (y := 33#64) n] at ran
    obtain ⟨_,_,_,_,body,_,sweep,eq⟩ := Files.dispatch_return
      (show catalog.lookup 33 = some (Handler.returning fun a => Syscalls.Files.Dup2.execute (.decode a)) from rfl) ran
    rw [eq]
    apply (Files.driver_processes sweep).trans
    rcases Files.Dup.body _ body with eq | ⟨table,fd,entry,eq | ⟨file,events,release⟩⟩
    · rw [eq]
    · rw [eq]; rfl
    · exact (Quiet.releaseChecked (k := s.external.modifyFileTable table (·.insert fd entry)) mi.sockets release).processes
  · rw [(pause_kernel call ((BitVec.eq_of_toNat_eq (y := 34#64) n) ▸ ran)).1]
    rfl
  · rw [BitVec.eq_of_toNat_eq (y := 41#64) n] at ran
    exact returning (f := fun a => Socket.Create.execute (.decode a)) rfl
      (Installs.socket_preserves_at (Groups s.external) (fun _ _ _ h _ => h) (fun _ _ _ _ _ _ _ h _ => h) _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 117#64) n] at ran
    exact returning (f := Setresid.execute .user) rfl
      (setresid_preserves _ _ (fun f => task (fun t => {t with credentials := f t}))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 119#64) n] at ran
    exact returning (f := Setresid.execute .group) rfl
      (setresid_preserves _ _ (fun f => task (fun t => {t with credentials := f t}))) ran
  · obtain ⟨_,rfl | rfl⟩ := arch_result mi call (BitVec.eq_of_toNat_eq n) ran
    · rfl
    · rfl
  · rw [BitVec.eq_of_toNat_eq (y := 218#64) n] at ran
    exact returning (f := fun a => SetTidAddress.execute a.arg1) rfl
      (tid_address_preserves raw.arg1 (task (fun t => {t with clearChildTid := raw.arg1}))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 293#64) n] at ran
    exact returning (f := fun a => growingStacks (Pipe.create a.arg1 (a.arg2.setWidth 32))) rfl
      (growing (Procs.pipe_body_preserves (S := Groups s.external) (owns := fun _ => True) _ _ (fun _ _ => trivial)
        (fun _ _ _ {_ _ _} h body => memory h (MemoryFrame.write body))
        (fun _ _ _ _ _ _ _ _ _ h body => by cases body; exact h)
        (fun _ _ _ _ h body => by cases body; exact h))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 318#64) n] at ran
    exact returning (f := fun a => growingStacks (Getrandom.execute (.decode a))) rfl
      (growing (random_body_preserves memory (fun h => h) _)) ran

end ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
