import ProvableZdr.Gate.CryptoBridge.Save
import ProvableZdr.Gate.CryptoBridge.Entries

namespace ProvableZdr.Gate.CryptoBridge

open X86 X86Proofs LinuxUser

private def rbp : Save := .short 0x55 (by decide)
private def rbx : Save := .short 0x53 (by decide)
private def high (op : UInt8) (h : PushOpcode op) : Save :=
  .rex 0x41 op (by unfold RexPrefix; decide) h

/-- Byte offsets and saved operands before the first non-PUSH at each linked wrapper. -/
def Wrapper.saves : Wrapper → List (Nat × Save)
  | .sec1 => [(0, high 0x57 (by decide)), (2, high 0x56 (by decide)), (4, rbx)]
  | _ => [(0, rbp), (1, high 0x57 (by decide)), (3, high 0x56 (by decide)),
          (5, high 0x55 (by decide)), (7, high 0x54 (by decide)), (9, rbx)]

private theorem Wrapper.savesChecked (w : Wrapper) :
    ∀ i : Fin w.saves.length,
      let (d, save) := w.saves[i]
      let a := w.offset + d
      a < w.text.lengths.size ∧ (w.text.lengths.getD a).toNat ≠ 0 ∧
        save.bytes = w.text.bytes a (w.text.lengths.getD a).toNat := by
  cases w <;> decide +kernel

/-- The checked release bytes at the entry-relative RIP select this save's two-machine rule. -/
theorem Wrapper.saveSite (w : Wrapper) (i : Fin w.saves.length) :
    let (d, save) := w.saves[i]
    w.text.Site (w.text.base + (w.offset + d)) save.bytes := by
  obtain ⟨bound, marked, bytes⟩ := w.savesChecked i
  exact ⟨_, bound, rfl, marked, bytes⟩

end ProvableZdr.Gate.CryptoBridge
