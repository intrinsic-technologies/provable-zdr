import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketBootStorage
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeAllocKernel

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUserProofs HandlerWalks
open Extra.KernelStop.Pid1SocketFiles.BootStorage

private abbrev Tables := Std.TreeMap FileTableId FileTable compare
private abbrev Slot (tables : Tables) (id : OpenFileId) (tb : FileTableId) (n : Nat) :=
  ∃ tbl e, tables.get? tb = some tbl ∧ tbl.descriptors.get? n = some e ∧ e.openFileId = id

private def UniqueSlot (tables : Tables) (id : OpenFileId) : Prop :=
  ∀ tb n tb' n', Slot tables id tb n → Slot tables id tb' n' → tb = tb' ∧ n = n'

private theorem unique_of_back {k u : KernelData} {id} (before : UniqueSlot k.fileTables id)
    (back : ∀ tb n, SlotOf u id tb n → SlotOf k id tb n) : UniqueSlot u.fileTables id :=
  fun tb n tb' n' sl sl' => before tb n tb' n' (back tb n sl) (back tb' n' sl')

private theorem modify_slot_back {k : KernelData} {id tb} (f : FileTable → FileTable)
    (entries : ∀ t n e, (f t).descriptors.get? n = some e → t.descriptors.get? n = some e)
    {key n} (slot : SlotOf (k.modifyFileTable tb f) id key n) : SlotOf k id key n := by
  obtain ⟨t,e,atTable,atFd,eq⟩ := slot
  change (k.modifyFileTable tb f).fileTable? key = some t at atTable
  rw [fileTable?_modifyFileTable] at atTable
  split at atTable
  · rename_i same
    subst key
    obtain ⟨old,found,rfl⟩ := Option.map_eq_some_iff.mp atTable
    exact ⟨old,e,found,entries old n e atFd,eq⟩
  · exact ⟨t,e,atTable,atFd,eq⟩

/-- One description has at most one descriptor slot. -/
def descriptionStorage (id : OpenFileId) : DescriptorStorage where
  test tabs := UniqueSlot tabs id
  reserve k tb fd h := unique_of_back (k := k) (u := k.modifyFileTable tb (·.retainCapacity fd)) h
    (fun _ _ => modify_slot_back (·.retainCapacity fd) (fun _ _ _ hit => hit))
  erase k tb fd h := by
    refine unique_of_back (k := k) (u := k.modifyFileTable tb (·.erase fd)) h
      (fun _ _ => modify_slot_back (·.erase fd) ?_)
    intro t n e hit
    simp only [FileTable.erase,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase] at hit
    split at hit
    · contradiction
    · exact hit
  install k tb n f c h := by
    by_cases eq : id = k.freshOpenFile
    · subst id
      intro tb1 n1 tb2 n2 sl1 sl2
      obtain ⟨rfl,rfl⟩ := install_fresh_slot (k := k) (tb := tb) (n := n) (f := f) (c := c) _ _ sl1
      exact (install_fresh_slot (k := k) (tb := tb1) (n := n1) (f := f) (c := c) _ _ sl2).imp Eq.symm Eq.symm
    · exact unique_of_back (k := k) (u := k.installOpenFile tb n f c) h (fun _ _ sl => install_slot_back sl eq)

theorem storage_of_writer {k : KernelData} {p id} (sole : SoleWriter k p) (w : WriterOn k p id) :
    (descriptionStorage id).Holds k := sole.slot id w

theorem sole_of_storage {k : KernelData} {p}
    (one : ∀ a b, WriterOn k p a → WriterOn k p b → a = b)
    (held : ∀ id, WriterOn k p id → (descriptionStorage id).Holds k) : SoleWriter k p :=
  ⟨one,fun id w => held id w⟩

end ProvableZdr.Gate.Proof.Sub.KfProvenance
