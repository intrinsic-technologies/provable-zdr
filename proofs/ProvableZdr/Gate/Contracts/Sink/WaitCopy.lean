import LinuxUser.Syscalls.Wait4
import LinuxUser.Memory.UserCopy

namespace ProvableZdr.Gate.Contracts.Sink
open LinuxUser

/-- The two kernel tables observed by the sink proof. wait4 can store its status
through a COW page or grow the stack before the store succeeds. -/
def pipeTables (k : KernelData) := (k.pipes, k.openFiles)

/-- The other two kernel tables needed on syscall return are the task map and
the virtualization state. Copy-on-write may update backing and mappings. -/
def copyTables (k : KernelData) := (pipeTables k, k.tasks, k.drivers.kvm.vms)

private theorem cow_page (k : KernelData) (id : AddressSpaceId) (page : Nat) :
    copyTables ((k.copyFilePage id page).getD k) = copyTables k := by
  cases h : k.copyFilePage id page with
  | none => rfl
  | some copied =>
    unfold KernelData.copyFilePage at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨space, _, ⟨mapping, backing⟩, _, same⟩ := h
    cases same
    rfl

private theorem cow_pages (k : KernelData) (id : AddressSpaceId) (address count : Nat) :
    copyTables (k.copyFilePages id address count) = copyTables k := by
  have go (page pages : Nat) (base : KernelData) :
      copyTables (KernelData.copyFilePages.go id base page pages) = copyTables base := by
    induction pages generalizing page base with
    | zero => rfl
    | succ n ih =>
      rw [KernelData.copyFilePages.go]
      split
      · rfl
      split
      · rfl
      split
      · rfl
      · exact (ih _ _).trans (cow_page _ _ _)
  unfold KernelData.copyFilePages
  split
  · rfl
  · apply go

theorem copy_tables {k after : KernelData} {addr : Nat} {bytes : List UInt8}
    (copy : k.copyToUser addr bytes = some after) : copyTables after = copyTables k := by
  unfold KernelData.copyToUser at copy
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copy
  obtain ⟨task, _, space, _, backing, _, rfl⟩ := copy
  exact cow_pages k task.space addr bytes.length

theorem failed_store_tables (k : KernelData) (addr n : Nat) :
    copyTables (k.failedStore addr n) = copyTables k := by
  unfold KernelData.failedStore
  split
  · rfl
  split
  · rfl
  dsimp only
  split
  · rfl
  have all (pages : List Nat) (state : KernelData) (id : AddressSpaceId) :
      copyTables (pages.foldl (fun s page => (s.copyFilePage id page).getD s) state) = copyTables state := by
    induction pages generalizing state with
    | nil => rfl
    | cons p ps ih => exact (ih _).trans (cow_page _ _ _)
  apply all

theorem wait_copy_tables {k after : KernelData} {addr : Nat} {bytes : List UInt8}
    (copy : k.copyToUser addr bytes = some after) : pipeTables after = pipeTables k :=
  congrArg Prod.fst (copy_tables copy)

end ProvableZdr.Gate.Contracts.Sink
