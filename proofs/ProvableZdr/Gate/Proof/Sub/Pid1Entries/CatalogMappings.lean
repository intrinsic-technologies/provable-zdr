import ProvableZdr.Gate.Proof.Sub.Pid1Entries.CatalogTables
import ProvableZdr.Gate.Proof.Machine.ProcessMmap
import ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange

namespace ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.Catalog
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Procs

variable (q : FsContext → Prop)

private theorem fill {base k} (held : Same base k) (file : FileId) (indices : List Nat) :
    Same base (k.fillHoles file indices) := by
  induction indices generalizing k with
  | nil => exact held
  | cons i tail ih =>
    unfold KernelData.fillHoles
    rw [List.foldl_cons]
    apply ih
    repeat' first | exact held | split

theorem sync {base k} (held : Same base k) (file : FileId) : Same base (k.syncFile file) := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact held
  · split <;> exact fill held _ _

theorem mmap : RawRows q [9] :=
  returning (f := fun a => Memory.Mmap.execute (.decode a)) rfl
    (fun _ _ => MmapCall.body_preserves memory sync _)

theorem mprotect : RawRows q [10] :=
  returning (f := fun a => Memory.Mprotect.execute (.decode a)) rfl
    (fun _ _ => protect_body_preserves memory _)

theorem munmap : RawRows q [11] :=
  returning (f := fun a => Memory.Munmap.execute (.decode a)) rfl
    (fun _ _ => unmap_body_preserves memory _)

theorem brk : RawRows q [12] :=
  returning (f := fun a => Memory.Brk.execute (.decode a)) rfl
    (fun _ _ => break_body_preserves memory _)

theorem prlimit : RawRows q [302] :=
  returning (f := fun a => growingStacks (Prlimit64.execute (.decode a))) rfl
    (fun _ _ => growing (KernelFrame.prlimit_body
      (fun copied h => memory h (.copy copied)) (fun _ _ _ _ h => h) _))

end ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.Catalog
