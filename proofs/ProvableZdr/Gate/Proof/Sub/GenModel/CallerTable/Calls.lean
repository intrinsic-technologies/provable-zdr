import ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable.Kept
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Dispatch
import ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pause
import ProvableZdr.Gate.Proof.Machine.ProcessMmap
import ProvableZdr.Gate.Proof.Machine.ProcessSeek
import ProvableZdr.Gate.Proof.Machine.ProcessMappings
import ProvableZdr.Gate.Proof.Machine.ProcessIoctl
import ProvableZdr.Gate.Proof.Machine.ProcessTaskCalls

/-! # The catalog dispatch, and the calls with a walk in the main proof

`dispatch` carries `Kept T G` from a handler's run to the result of `Syscalls.execute`: the driver
sweep after a returning handler is outside the tasks, the descriptor tables and the selection.

Eleven of the child's calls have a walk in the main proof that is parametric in the kernel property:
`lseek` (8), `mmap` (9), `mprotect` (10), `munmap` (11), `brk` (12), `ioctl` (16), `pause` (34),
`setresuid` (117), `setresgid` (119), `set_tid_address` (218) and `prlimit64` (302). Each is that
walk at `Kept T G origin`. -/

namespace ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Files
open ProvableZdr.Gate.Proof

variable {T : FileTableId} {G : ProcessId}

theorem Same.of_quiet {k u : KernelData} (q : ProvableZdr.Gate.Proof.Quiet k u) : Same k u :=
  ⟨q.tasks, q.tables, q.current⟩

namespace Kept

theorem memory {origin k u : KernelData} (h : Kept T G origin k) (m : Procs.MemoryFrame k u) :
    Kept T G origin u := h.trans (.of_same (.of_memory m))

theorem grow (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    Kept T G k (StackGrowth.grow k id start count perm kind) :=
  .of_same (Same.grow k id start count perm kind)

end Kept

/-! ## Dispatch -/

/-- A catalog dispatch from the handler's run on the starting context. -/
theorem dispatch_at {k : KernelData} {nr : BitVec 64} {raw answers cpu result} {handler : Handler}
    (which : catalog.lookup nr = some handler)
    (body : ∀ {last out},
      (handler raw).run { kernel := k, answers := answers, cpu := cpu } = .ok (out, last) →
      Kept T G k last.kernel)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) : Kept T G k result.kernel :=
  (ProvableZdr.Gate.Proof.Walk.dispatch_rel (R := Kept T G k) (post := fun _ => True) which
    (fun ran => ⟨body ran, trivial⟩)
    (fun held q => held.trans (.of_same (.of_quiet q))) done).1

/-- A catalog dispatch from the handler's walk. -/
theorem dispatch {k : KernelData} {nr : BitVec 64} {raw answers cpu result} {handler : Handler}
    (which : catalog.lookup nr = some handler) (body : Walk.From (Kept T G) k (handler raw))
    (done : Syscalls.execute k nr raw answers cpu = .ok result) : Kept T G k result.kernel :=
  dispatch_at which (fun ran => body (Kept.refl k) ran) done

/-- A walk in the main proof at the property `Kept T G origin`. -/
theorem From.of_keeps {origin : KernelData} {α : Type} {op : SysM α}
    (h : Files.WriteActions.KernelKeeps (Kept T G origin) op) : Walk.From (Kept T G) origin op :=
  fun prior ran => h prior ran

/-- A change of the selected task's row that keeps its table and group. -/
theorem From.modifyCurrent {origin : KernelData} (f : Task → Task)
    (table : ∀ t, (f t).fileTable = t.fileTable) (group : ∀ t, (f t).process = t.process) :
    Walk.From (Kept T G) origin (modifyCurrentTask f) := by
  intro ctx last v prior ran
  obtain ⟨tid, task, cur, found, eq⟩ := run_modifyCurrentTask ran
  rw [eq]
  refine prior.trans fun ap => ?_
  have ne : tid ≠ pid1 := fun h => ap.away (h ▸ cur)
  obtain ⟨a, b⟩ := ap.others tid task ne found
  exact Kept.setTask_other ne _ (by rw [table]; exact a) (by rw [group]; exact b) ap

/-! ## The calls -/

section Calls
variable {k : KernelData} {raw : RawArguments}

/-- `lseek` (8). -/
theorem kept_lseek {answers cpu r} (ran : Syscalls.execute k 8 raw answers cpu = .ok r) :
    Kept T G k r.kernel :=
  dispatch (handler := Handler.returning fun raw => Files.Lseek.execute (Files.Lseek.Arguments.decode raw))
    rfl (Walk.From.returning (From.of_keeps (Procs.Seek.body_preserves (S := Kept T G k)
      (fun h _ _ => h.trans (.of_same .of_fields)) _))) ran

/-- `mmap` (9). -/
theorem kept_mmap {answers cpu r} (ran : Syscalls.execute k 9 raw answers cpu = .ok r) :
    Kept T G k r.kernel :=
  dispatch (handler := Handler.returning fun raw => Memory.Mmap.execute (Memory.Mmap.Arguments.decode raw))
    rfl (Walk.From.returning (From.of_keeps (Procs.MmapCall.body_preserves (S := Kept T G k)
      (fun h m => h.memory m)
      (fun h file => h.trans (.of_same (.of_quiet (Handlers.syncFile _ file)))) _))) ran

/-- `mprotect` (10). -/
theorem kept_mprotect {answers cpu r} (ran : Syscalls.execute k 10 raw answers cpu = .ok r) :
    Kept T G k r.kernel :=
  dispatch (handler := Handler.returning fun raw => Memory.Mprotect.execute
      (Memory.Mprotect.Arguments.decode raw))
    rfl (Walk.From.returning (From.of_keeps (Procs.protect_body_preserves (S := Kept T G k)
      (fun h m => h.memory m) _))) ran

/-- `munmap` (11). -/
theorem kept_munmap {answers cpu r} (ran : Syscalls.execute k 11 raw answers cpu = .ok r) :
    Kept T G k r.kernel :=
  dispatch (handler := Handler.returning fun raw => Memory.Munmap.execute
      (Memory.Munmap.Arguments.decode raw))
    rfl (Walk.From.returning (From.of_keeps (Procs.unmap_body_preserves (S := Kept T G k)
      (fun h m => h.memory m) _))) ran

/-- `brk` (12). -/
theorem kept_brk {answers cpu r} (ran : Syscalls.execute k 12 raw answers cpu = .ok r) :
    Kept T G k r.kernel :=
  dispatch (handler := Handler.returning fun raw => Memory.Brk.execute (Memory.Brk.Arguments.decode raw))
    rfl (Walk.From.returning (From.of_keeps (Procs.break_body_preserves (S := Kept T G k)
      (fun h m => h.memory m) _))) ran

/-- `ioctl` (16), on a descriptor that names an `IoctlTarget`. -/
theorem kept_ioctl {answers cpu r} (site : Transfers.IoctlSite (raw.arg1.setWidth 32).toNat k)
    (ran : Syscalls.execute k 16 raw answers cpu = .ok r) : Kept T G k r.kernel :=
  dispatch_at (handler := fun a => growingStacks (Ioctl.execute (.decode a))) rfl
    (fun body => (Procs.ioctl_body_preserves (S := Kept T G k)
      (ctx := { kernel := k, answers := answers, cpu := cpu }) (Ioctl.Arguments.decode raw)
      (fun k' id p n perm kind h => h.trans (Kept.grow k' id p n perm kind))
      (fun h m => h.memory m) (fun _ h => h.trans (.of_same .of_fields))
      (Kept.refl k) site body).1) ran

/-- `pause` (34): the caller blocks. -/
theorem kept_pause {tid : Tid} {answers cpu r} (ap : Apart T G k)
    (call : KernelData.PendingSyscall k tid) (child : tid ≠ pid1)
    (ran : Syscalls.execute k 34 raw answers cpu = .ok r) : Kept T G k r.kernel := by
  obtain ⟨_, found, _⟩ := pendingSyscall_lookup call
  obtain ⟨tab, grp⟩ := ap.others tid call.task child found
  rw [(KernelFrame.pause_kernel call ran).1]
  exact Kept.setTask_other child _ tab grp

/-- `setresuid` (117). -/
theorem kept_setresuid {answers cpu r} (ran : Syscalls.execute k 117 raw answers cpu = .ok r) :
    Kept T G k r.kernel :=
  dispatch (handler := Handler.returning (Setresid.execute .user)) rfl
    (Walk.From.returning (From.of_keeps (Procs.setresid_preserves (S := Kept T G k) .user _
      fun f => From.modifyCurrent (fun t => {t with credentials := f t}) (fun _ => rfl)
        (fun _ => rfl)))) ran

/-- `setresgid` (119). -/
theorem kept_setresgid {answers cpu r} (ran : Syscalls.execute k 119 raw answers cpu = .ok r) :
    Kept T G k r.kernel :=
  dispatch (handler := Handler.returning (Setresid.execute .group)) rfl
    (Walk.From.returning (From.of_keeps (Procs.setresid_preserves (S := Kept T G k) .group _
      fun f => From.modifyCurrent (fun t => {t with credentials := f t}) (fun _ => rfl)
        (fun _ => rfl)))) ran

/-- `set_tid_address` (218). -/
theorem kept_setTidAddress {answers cpu r} (ran : Syscalls.execute k 218 raw answers cpu = .ok r) :
    Kept T G k r.kernel :=
  dispatch (handler := Handler.returning fun x => SetTidAddress.execute x.arg1) rfl
    (Walk.From.returning (From.of_keeps (Procs.tid_address_preserves (S := Kept T G k) raw.arg1
      (From.modifyCurrent (fun t => {t with clearChildTid := raw.arg1}) (fun _ => rfl)
        (fun _ => rfl))))) ran

/-- `prlimit64` (302). -/
theorem kept_prlimit {answers cpu r} (ran : Syscalls.execute k 302 raw answers cpu = .ok r) :
    Kept T G k r.kernel :=
  dispatch (handler := Handler.returning fun raw => growingStacks
      (Prlimit64.execute (Prlimit64.Arguments.decode raw)))
    rfl (Walk.From.returning (Walk.From.growing Kept.grow (From.of_keeps
      (KernelFrame.prlimit_body (Φ := Kept T G k)
        (fun ok h => h.trans (.of_same (Same.copyToUser ok)))
        (fun _ _ _ _ h => h.trans (.of_same .of_fields)) _)))) ran

end Calls

end ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable
