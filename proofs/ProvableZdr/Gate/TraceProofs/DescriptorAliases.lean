import LinuxUser.Syscalls.Files.Effects
import LinuxUserProofs.Process.DescriptorPair
import LinuxUserProofs.VM.OpenFresh

namespace ProvableZdr.Gate.FrameProofs
open LinuxUser
open scoped LinuxUserProofs.VM.FileTableOrder

/-- The launch duplicates only standard output. Opening a new description and
closing a descriptor preserve this condition, even when an fd number is reused. -/
def EngineFdAliases (table : FileTable) : Prop :=
  ∀ {a b : Nat} {x y : DescriptorEntry}, table.descriptors[a]? = some x →
    table.descriptors[b]? = some y → x.openFileId = y.openFileId →
    a = b ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)

theorem EngineFdAliases.stdio {table : FileTable} {r w : OpenFileId} (different : r ≠ w)
    (rows : table.descriptors.toList = [(0,⟨r,false⟩),(1,⟨w,false⟩),(2,⟨w,false⟩)]) :
    EngineFdAliases table := by
  intro a b x y ax byy same
  have h := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr ax
  have k := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr byy
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h k
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all

theorem EngineFdAliases.erase {table : FileTable} (keep : EngineFdAliases table) (fd : Nat) :
    EngineFdAliases (table.erase fd) := by
  intro a b x y ax byy same
  simp [FileTable.erase, Std.TreeMap.getElem?_erase] at ax byy
  exact keep ax.2 byy.2 same

theorem EngineFdAliases.insertFresh {table : FileTable} (keep : EngineFdAliases table)
    (fd : Nat) (entry : DescriptorEntry)
    (fresh : ∀ {n : Nat} {e : DescriptorEntry}, table.descriptors[n]? = some e →
      e.openFileId ≠ entry.openFileId) : EngineFdAliases (table.insert fd entry) := by
  intro a b x y ax byy same
  simp only [FileTable.insert, Std.TreeMap.getElem?_insert] at ax byy
  split at ax
  · rename_i ha
    split at byy
    · rename_i hb
      have left : fd = a := by simpa using ha
      have right : fd = b := by simpa using hb
      exact Or.inl (left.symm.trans right)
    · cases Option.some.inj ax
      exact (fresh byy same.symm).elim
  · split at byy
    · cases Option.some.inj byy
      exact (fresh ax same).elim
    · exact keep ax byy same

/-- The allocator's actual selected ID is fresh for every descriptor, including
an entry whose open description was missing. -/
theorem EngineFdAliases.insertAllocated {k : KernelData} {id table}
    (found : k.fileTables.get? id = some table) (keep : EngineFdAliases table)
    (fd : Nat) (closeOnExec : Bool) :
    EngineFdAliases (table.insert fd ⟨k.freshOpenFile,closeOnExec⟩) :=
  keep.insertFresh fd _ fun hit => LinuxUserProofs.VM.descriptor_ne_freshOpenFile found hit

/-- The open syscall installs this table in the actual kernel. Both the selected
table and its alias guarantee are available at the successor. -/
theorem EngineFdAliases.installOpenFile {k : KernelData} {id table}
    (found : k.fileTable? id = some table) (keep : EngineFdAliases table)
    (fd : Nat) (opened : OpenFile) (cloexec : Bool) :
    ∃ next, (k.installOpenFile id fd opened cloexec).fileTable? id = some next ∧ EngineFdAliases next := by
  refine ⟨_, ?_, EngineFdAliases.insertAllocated found keep fd cloexec⟩
  change (k.fileTables.modify id (·.insert fd ⟨k.freshOpenFile,cloexec⟩))[id]? = _
  rw [Std.TreeMap.getElem?_modify_self]
  change k.fileTables[id]? = some table at found
  rw [found]; rfl

end ProvableZdr.Gate.FrameProofs
