import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRows
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DispatchReturn
import ProvableZdr.Gate.Proof.Machine.KernelFrame.HandlerIoctl
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pause
import ProvableZdr.Gate.Proof.Machine.ProcessArch
import ProvableZdr.Gate.Proof.Machine.ProcessTaskCalls
import ProvableZdr.Gate.Proof.Machine.ProcessSeek

/-! # Page rows: the task rows 8, 16, 34, 117, 119, 158, 218

Each row edits at most the open-description offset or one field of the selected task other than
its space. No new walk: rows 8, 117, 119, 218 instantiate the generic walks
`Procs.Seek.body_preserves`, `Procs.setresid_preserves` and `Procs.tid_address_preserves` with
the predicate `IsoFree` (`Isolated` plus no live KVM object, which the driver sweep of
`Walk.returning_noKvm` needs); rows 16, 34 and 158 use their result lemmas
(`peer_ioctl_kernel`, `pause_kernel`, `Procs.arch_result`). Why the walks and not a catalog
frame: no catalog frame states the spaces, the backing store or the task spaces
(`PageRows.lean`). Adapted from `Machine/KernelFrame/HandlerBytes.lean:11-81` (its `View` replaced
by `IsoFree`). -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame
open Sub.ExecIsolation.IsolationProof

/-- The isolation and the page bounds, with no live KVM object. -/
def IsoFree (k : KernelData) : Prop := Isolated k ∧ VM.NoKvm k

/-- A task replacement that keeps the task's space. -/
theorem IsoFree.setTask {k : KernelData} {id : Tid} {t : Task} (h : IsoFree k)
    (found : k.task? id = some t) (next : Task) (sid : next.space = t.space) :
    IsoFree (k.setTask id next) :=
  ⟨(Keeps.same (PageStep.setTask _ _ _ found sid.symm) rfl).apply h.1, ⟨h.2.files, h.2.vms⟩⟩

/-- A selected-task edit that keeps the task's space. -/
theorem IsoFree.changingTask (f : Task → Task) (sid : ∀ t, (f t).space = t.space) :
    Files.WriteActions.KernelKeeps IsoFree (modifyCurrentTask f) := by
  intro c last val old ran
  obtain ⟨tid, t, _, found, kernel⟩ := run_modifyCurrentTask ran
  rw [kernel]
  exact old.setTask found (f t) (sid t)

/-- An open-description offset update. -/
theorem IsoFree.offset {k : KernelData} {id file} (h : IsoFree k)
    (found : k.openFiles.openFiles.get? id = some file) (n : Nat) :
    IsoFree (k.setOpenFileOffset id file n) :=
  ⟨(Keeps.same (k := k) (u := k.setOpenFileOffset id file n)
    (.of_frame (.of_tables rfl rfl (fun _ t row => ⟨t, row, rfl⟩) (Nat.le_refl _))) rfl).apply h.1, VM.noKvm_setOpenFileOffset h.2 id file n (h.2.files id file found)⟩

/-- **Rows 8, 16, 34, 117, 119, 158, 218.** -/
theorem taskRows : RowIso [8, 16, 34, 117, 119, 158, 218] := by
  intro h s w answers tid r call inv mi pk child pending member ran start
  let raw := Engine.syscallArguments call.entry.context
  have old : IsoFree s.external := ⟨start, mi.pid1.noKvm⟩
  suffices frame : IsoFree r.kernel from frame.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with n | n | n | n | n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 8 from BitVec.eq_of_toNat_eq n] at ran
    apply Walk.returning_noKvm old (fun v => v.2)
      (f := fun a => Syscalls.Files.Lseek.execute (.decode a)) rfl _ ran
    exact Procs.Seek.body_preserves (fun h found n => h.offset found n) _
  · rw [peer_ioctl_kernel mi call child (BitVec.eq_of_toNat_eq n) ran]
    exact old
  · have num : Engine.syscallNumber call.entry.context = 34 := BitVec.eq_of_toNat_eq n
    rw [(pause_kernel call (num ▸ ran)).1]
    exact old.setTask (pendingSyscall_lookup call).2.1 _ rfl
  · rw [show Engine.syscallNumber call.entry.context = 117 from BitVec.eq_of_toNat_eq n] at ran
    exact Walk.returning_noKvm old (fun v => v.2) (f := Setresid.execute .user) rfl
      (Procs.setresid_preserves .user raw
        (fun f => IsoFree.changingTask (fun t => {t with credentials := f t}) (fun _ => rfl))) ran
  · rw [show Engine.syscallNumber call.entry.context = 119 from BitVec.eq_of_toNat_eq n] at ran
    exact Walk.returning_noKvm old (fun v => v.2) (f := Setresid.execute .group) rfl
      (Procs.setresid_preserves .group raw
        (fun f => IsoFree.changingTask (fun t => {t with credentials := f t}) (fun _ => rfl))) ran
  · obtain ⟨_, rfl | rfl⟩ := Procs.arch_result mi call (BitVec.eq_of_toNat_eq n) ran
    · exact old
    · exact old.setTask (pendingSyscall_lookup call).2.1 _ rfl
  · rw [show Engine.syscallNumber call.entry.context = 218 from BitVec.eq_of_toNat_eq n] at ran
    exact Walk.returning_noKvm old (fun v => v.2) (f := fun a => SetTidAddress.execute a.arg1) rfl
      (Procs.tid_address_preserves raw.arg1
        (IsoFree.changingTask (fun t => {t with clearChildTid := raw.arg1}) (fun _ => rfl))) ran

end ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRows
