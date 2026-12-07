import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.FilePair
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.LiveSiteExtra
import ProvableZdr.Gate.LinuxLemmas.FileTable

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser

/-! On lean-x86 nothing is reserved (`LinuxLemmas.FileTable`), so a slot is occupied exactly
when a descriptor is installed in it, and `OpenSlotBits` compares installed slots only. -/

theorem OpenSlotBits.occupied {a b : FileTable} (h : OpenSlotBits a b) {n} (bound : n < Llama2c.nofileLimit) :
    a.occupied n = b.occupied n := by
  simp only [FileTable.occupied,h n bound]

theorem OpenSlotBits.install {a b : FileTable} (h : OpenSlotBits a b) (fd : Nat) (x y : DescriptorEntry) :
    OpenSlotBits (a.insert fd x) (b.insert fd y) := by
  intro n bound
  have slot := h n bound
  by_cases eq : fd = n
  · subst n; simp [FileTable.insert]
  · simpa only [FileTable.insert,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,
      Nat.compare_eq_eq,eq,ite_false] using slot

theorem OpenSlotBits.close {a b : FileTable} (h : OpenSlotBits a b) (fd : Nat) :
    OpenSlotBits (a.erase fd) (b.erase fd) := by
  intro n bound
  have slot := h n bound
  by_cases eq : n = fd
  · subst n; simp [FileTable.erase]
  · simpa only [FileTable.erase,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase,
      Nat.compare_eq_eq,eq,Ne.symm eq,ite_false] using slot

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
