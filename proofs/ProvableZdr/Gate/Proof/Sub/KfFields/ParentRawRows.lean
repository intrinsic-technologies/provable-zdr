import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorMemory
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorWait
import ProvableZdr.Gate.Proof.Machine.ProcessArch
import ProvableZdr.Gate.Proof.Files.CloseHistory
import ProvableZdr.Gate.Proof.Files.DupDispatch
import ProvableZdr.Gate.Proof.Machine.PrefixCore

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ParentRaw
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame Procs

/-- The complete PID-1 phase, including the saved entry and wait. -/
def PhaseEq (k u : KernelData) := (u.task? pid1).map Task.phase = (k.task? pid1).map Task.phase

namespace PhaseEq
theorem of_tasks {k u : KernelData} (same : u.tasks = k.tasks) : PhaseEq k u := by
  simp only [PhaseEq,KernelData.task?,same]

theorem trans {a b c} (ab : PhaseEq a b) (bc : PhaseEq b c) : PhaseEq a c := Eq.trans bc ab

theorem memory {k a b} (old : PhaseEq k a) (frame : MemoryFrame a b) : PhaseEq k b := by
  cases frame
  exact old

theorem grow {k a} (old : PhaseEq k a) (id lo n pm kind) : PhaseEq k (StackGrowth.grow a id lo n pm kind) := by
  unfold StackGrowth.grow
  split <;> exact old

theorem growing {k} {α : Type} {op : SysM α} (body : Files.WriteActions.KernelKeeps (PhaseEq k) op) :
    Files.WriteActions.KernelKeeps (PhaseEq k) (growingStacks op) :=
  fun old ran => Installs.retry_fields (P := PhaseEq k) (Q := PhaseEq k) (fun _ _ _ _ _ _ h => grow h ..) body old ran

theorem sync {origin k} (old : PhaseEq origin k) (file) : PhaseEq origin (k.syncFile file) := by
  exact old.trans (.of_tasks (BssStep.syncFile_meta k file).1)

theorem changingTask {k} (f : Task → Task) (same : ∀ t, (f t).phase = t.phase) :
    Files.WriteActions.KernelKeeps (PhaseEq k) (modifyCurrentTask f) := by
  intro ctx last v old ran
  obtain ⟨tid,t,_,found,kernel⟩ := run_modifyCurrentTask ran
  rw [kernel]
  apply old.trans
  unfold PhaseEq
  rw [task?_setTask]
  split
  · subst tid
    rw [found,Option.map_some,Option.map_some,same]
  · rfl

theorem other {k : KernelData} {tid} (t : Task) (child : tid ≠ pid1) : PhaseEq k (k.setTask tid t) := by
  unfold PhaseEq
  rw [task?_setTask,ite_eq_right child]

theorem dispatch {k nr raw answers cpu r op} (which : catalog.lookup nr = some op)
    (body : ∀ {mid out}, (op raw).run ⟨k,answers,[],none,cpu⟩ = .ok (out,mid) → PhaseEq k mid.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : PhaseEq k r.kernel := by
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
    exact finish ▸ old.trans (.of_tasks (Files.driver_tasks sweep))
  · exact (Prod.mk.inj (Except.ok.inj tail)).2 ▸ old

theorem returning {k nr raw answers cpu r f} (which : catalog.lookup nr = some (Handler.returning f))
    (body : Files.WriteActions.KernelKeeps (PhaseEq k) (f raw))
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : PhaseEq k r.kernel := by
  obtain ⟨_,last,_,post,one,_,rel,eq⟩ := Files.dispatch_return which ran
  rw [eq]
  exact (body (show PhaseEq k k from rfl) one).trans (.of_tasks (Files.driver_tasks rel))

theorem waiting {k u e w} (phase : PhaseEq k u) (held : Coverage.WaitingAt u pid1 e w) :
    Coverage.WaitingAt k pid1 e w := by
  obtain ⟨t,hit,ph⟩ := held
  have row : (k.task? pid1).map Task.phase = some (.blocked e w) := by
    rw [←phase,hit,Option.map_some,ph]
  exact Option.map_eq_some_iff.mp row
end PhaseEq

/-- The descriptor, memory, identity, pause and resource-limit handlers preserve the exact
phase of a noncalling PID 1 through the raw syscall and the driver sweep. -/
theorem ordinary {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [2,3,8,9,10,11,12,16,33,34,117,119,158,218,302])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : PhaseEq s.external r.kernel := by
  let raw := Engine.syscallArguments call.entry.context
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n | n | n | n | n | n | n | n | n | n | n | n | n | n
  · exact .of_tasks (Files.open_dispatch_task_contexts ((BitVec.eq_of_toNat_eq (y := 2#64) n) ▸ ran)).1
  · exact .of_tasks (Files.close_dispatch_tables mi.sockets ((BitVec.eq_of_toNat_eq (y := 3#64) n) ▸ ran)).2.1
  · rw [BitVec.eq_of_toNat_eq (y := 8#64) n] at ran
    exact PhaseEq.returning (f := fun a => Syscalls.Files.Lseek.execute (.decode a)) rfl
      (Seek.body_preserves (S := PhaseEq s.external) (fun old _ _ => old) _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 9#64) n] at ran
    exact PhaseEq.returning (f := fun a => Memory.Mmap.execute (.decode a)) rfl
      (MmapCall.body_preserves (S := PhaseEq s.external) PhaseEq.memory PhaseEq.sync _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 10#64) n] at ran
    exact PhaseEq.returning (f := fun a => Memory.Mprotect.execute (.decode a)) rfl (protect_body_preserves PhaseEq.memory _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 11#64) n] at ran
    exact PhaseEq.returning (f := fun a => Memory.Munmap.execute (.decode a)) rfl (unmap_body_preserves PhaseEq.memory _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 12#64) n] at ran
    exact PhaseEq.returning (f := fun a => Memory.Brk.execute (.decode a)) rfl (break_body_preserves PhaseEq.memory _) ran
  · have nr := BitVec.eq_of_toNat_eq (y := 16#64) n
    apply PhaseEq.dispatch (op := fun a => growingStacks (Ioctl.execute (.decode a))) rfl _ (nr ▸ ran)
    intro last out body
    exact (ioctl_body_preserves (S := PhaseEq s.external) _ (fun _ _ _ _ _ _ h => PhaseEq.grow h ..)
      PhaseEq.memory (fun _ h => h) (show PhaseEq s.external s.external from rfl) (ChildCases.ioctlSite mi call nr) body).1
  · exact .of_tasks (Files.dup2_dispatch mi.sockets ((BitVec.eq_of_toNat_eq (y := 33#64) n) ▸ ran)).1.tasks
  · rw [(pause_kernel call ((BitVec.eq_of_toNat_eq (y := 34#64) n) ▸ ran)).1]
    exact PhaseEq.other _ child
  · rw [BitVec.eq_of_toNat_eq (y := 117#64) n] at ran
    exact PhaseEq.returning (f := Setresid.execute .user) rfl
      (setresid_preserves _ _ (fun f => PhaseEq.changingTask (fun t => {t with credentials := f t}) (fun _ => rfl))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 119#64) n] at ran
    exact PhaseEq.returning (f := Setresid.execute .group) rfl
      (setresid_preserves _ _ (fun f => PhaseEq.changingTask (fun t => {t with credentials := f t}) (fun _ => rfl))) ran
  · obtain ⟨_,rfl | rfl⟩ := arch_result mi call (BitVec.eq_of_toNat_eq n) ran
    · rfl
    · exact PhaseEq.other _ child
  · rw [BitVec.eq_of_toNat_eq (y := 218#64) n] at ran
    exact PhaseEq.returning (f := fun a => SetTidAddress.execute a.arg1) rfl
      (tid_address_preserves raw.arg1 (PhaseEq.changingTask (fun t => {t with clearChildTid := raw.arg1}) (fun _ => rfl))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 302#64) n] at ran
    exact PhaseEq.returning (f := fun a => growingStacks (Prlimit64.execute (.decode a))) rfl
      (PhaseEq.growing (prlimit_body (fun copy old => PhaseEq.memory old (.copy copy)) (fun _ _ _ _ h => h) _)) ran

end ProvableZdr.Gate.Proof.Sub.KfFields.ParentRaw
