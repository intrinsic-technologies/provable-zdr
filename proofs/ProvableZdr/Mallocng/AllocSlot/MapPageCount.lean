import ProvableZdr.Mallocng.AllocSlot.MapSizeChoice
import ProvableZdr.Mallocng.Malloc.ClassShape

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs StepsLe word)


/-- Size and count as consumed by the call and recorded in a successful
group's packed metadata word. -/
def ChosenMapPages (sc planned n : Nat) (w : Regs) : Prop :=
  ∃ count pages, word w 10 = BitVec.ofNat 64 (4096 * pages) ∧ word w 3 = BitVec.ofNat 64 count ∧
    0 < pages ∧ pages ≤ 256 ∧ 0 < count ∧ count ≤ 32 ∧
    ∀ g : Meta, g.lastIdx + 1 = count → g.maplen = pages → Malloc.MappedSizing g sc planned n

private theorem pages_of_registers {w : Regs} {sc usage planned n : Nat}
    (cls : sc < 48) (small : n < 131052)
    (counts : planned = groupCount sc usage ∨ planned = 2 ∨ planned = 3 ∨ planned = 5)
    (choice : (word w 10 = mapRound (BitVec.ofNat 64 (16 * (sizeClass sc * planned))) 16 ∧
        word w 3 = BitVec.ofNat 64 planned) ∨
      (word w 10 = mapRound (BitVec.ofNat 64 n) 20 ∧ word w 3 = 1 ∧
        ((mapRound (BitVec.ofNat 64 n) 20).toNat < 16 * sizeClass sc + 16 ∨
          16384 ≤ (mapRound (BitVec.ofNat 64 n) 20).toNat))) : ChosenMapPages sc planned n w := by
  obtain ⟨groupPos, groupBound, singlePos, singleBound⟩ := groupMmap_pageBounds sc usage planned n cls counts small
  have pCount : 0 < planned ∧ planned ≤ 32 := by
    rcases counts with h | rfl | rfl | rfl
    · exact h ▸ ⟨(groupCount_facts sc usage cls).1, (groupCount_facts sc usage cls).2.1⟩
    all_goals decide
  have sz := GetMeta.sizeClass_le sc
  have bytesBound : 16 * (sizeClass sc * planned) + 16 < 2^64 := by omega
  have gr := mapRound_eq (16 * (sizeClass sc * planned)) 16 (by decide) bytesBound
  have sr := mapRound_eq n 20 (by decide) (by omega)
  rcases choice with ⟨len, count⟩ | ⟨len, count, individual⟩
  · exact ⟨planned, _, len.trans gr, count,
      groupPos, groupBound, pCount.1, pCount.2, fun _ last pages => .inl ⟨last, pages⟩⟩
  · rw [sr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at individual
    refine ⟨1, _, len.trans sr, count, singlePos, by omega, by decide, by decide, ?_⟩
    intro g last pages
    exact .inr ⟨by omega, pages, pages ▸ (by omega)⟩

/-- The actual count and mapped length in the two mmap argument registers.
These describe the zero-based final index and mapping length that are
published in the metadata after a successful reply. -/
theorem group_map_pages (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (sc usage planned n : Nat)
    (cls : sc < 48) (small : n < 131052)
    (counts : planned = groupCount sc usage ∨ planned = 2 ∨ planned = 3 ∨ planned = 5)
    (rdx : word v 2 = BitVec.ofNat 64 planned) (rbx : word v 3 = BitVec.ofNat 64 planned)
    (stride : word v 13 = BitVec.ofNat 64 (16 * sizeClass sc)) (req : word v 7 = BitVec.ofNat 64 n) :
    ∃ w, StepsLe image 64 (blk 59 Fn.alloc_slot.b59 v m s) (blk 65 Fn.alloc_slot.b65 w m s) ∧
      MapPlanKeeps v w ∧ ChosenMapPages sc planned n w := by
  have sz := GetMeta.sizeClass_le sc
  have strideBound : 16 * sizeClass sc + 16 < 2^64 := by omega
  have mul : word v 2 * word v 13 = BitVec.ofNat 64 (16 * (sizeClass sc * planned)) := by
    rw [rdx, stride, ← BitVec.ofNat_mul]
    ac_rfl
  have add : (word v 13 + 16).toNat = 16 * sizeClass sc + 16 := by
    rw [stride, BitVec.toNat_add, BitVec.toNat_ofNat]
    change ((16 * sizeClass sc) % 2^64 + 16) % 2^64 = _
    omega
  obtain ⟨w, path, keep, choice⟩ := group_map_choice v m s
  exact ⟨w, path, keep, pages_of_registers cls small counts (by rwa [mul, rbx, req, add] at choice)⟩

/-- The direct two-slot reduction has the same publication and accounting
guarantees as the common rounded-size path. -/
theorem two_map_pages (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (sc n : Nat)
    (cls : sc < 48) (small : n < 131052) (stride : word v 13 = BitVec.ofNat 64 (16 * sizeClass sc))
    (req : word v 7 = BitVec.ofNat 64 n) :
    ∃ w, StepsLe image 56 (blk 91 Fn.alloc_slot.b91 v m s) (blk 65 Fn.alloc_slot.b65 w m s) ∧
      MapPlanKeeps v w ∧ ChosenMapPages sc 2 n w := by
  have sz := GetMeta.sizeClass_le sc
  have twice : word v 13 + word v 13 = BitVec.ofNat 64 (16 * (sizeClass sc * 2)) := by
    rw [stride, ← BitVec.ofNat_add]
    congr 1; omega
  have add : (word v 13 + 16).toNat = 16 * sizeClass sc + 16 := by
    rw [stride, BitVec.toNat_add, BitVec.toNat_ofNat]
    change ((16 * sizeClass sc) % 2^64 + 16) % 2^64 = _
    omega
  obtain ⟨w, path, keep, choice⟩ := two_map_choice v m s
  exact ⟨w, path, keep, pages_of_registers (usage:=0) cls small (.inr (.inl rfl))
    (by rwa [twice, req, add] at choice)⟩

end ProvableZdr.Mallocng.AllocSlot
