import ProvableZdr.Mallocng.AllocSlot.Expansion
import ProvableZdr.Mallocng.AllocSlot.Tables
import ProvableZdr.Mallocng.GetMeta

/-! Reading the group's class and constructing the initial page-boundary loop state. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs StepsLe word)

private theorem tablePC : place_alloc_slot.pc Fn.alloc_slot.code 101 + 7 +
    BitVec.signExtend 64 (place_alloc_slot.rel32 Fn.alloc_slot.code 1) = sizeClassesAddr := by
  decide +kernel

private theorem classWord (g : Meta) :
    ((mergeGPR 16 ((g.word.setWidth 16) >>> 6) ((g.word.setWidth 16).setWidth 64)).setWidth 32
      &&& 63).setWidth 64 = BitVec.ofNat 64 g.sc := by
  simpa [Meta.sc] using GetMeta.sc_bits g.word

private theorem tableIndex : ∀ sc, sc < 48 →
    BitVec.ofNat 64 sc <<< 1 = BitVec.ofNat 64 (2 * sc) := by decide +kernel

private theorem setupWords : ∀ sc, sc < 48 → ∀ a, a < 32 →
    let count := (BitVec.ofNat 64 a + 2).setWidth 32
    let stride := (BitVec.ofNat 16 (sizeClass sc)).setWidth 32 <<< 4
    count = BitVec.ofNat 32 (a + 2) ∧ stride = expansionStride sc ∧
      count * stride + 16 = expansionSpan sc (a + 2) := by decide +kernel

private theorem readLow32 {x y : BitVec 32} (eq : x = y) :
    (Value.get 64 ⟨64, x.setWidth 64⟩).setWidth 32 = y := by
  change ((x.setWidth 64).setWidth 32) = y
  simpa using eq

/-- Block 25 reads the meta word and the frozen size-class table. The active index in R9 is
live from the singleton test. The loop takes its initial span, count and stride from EDX,
ESI and R9D respectively. -/
theorem b25_expand {E H g} (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (mem : HeapMem E m H) (member : g ∈ H.metas) (cls : g.sc < 48)
    (owner : word v 10 = g.addr) (index : word v 9 = BitVec.ofNat 64 g.activeIdx) :
    ∃ w, (blk 25 Fn.alloc_slot.b25 v m s).blockStep image = .next (blk 27 Fn.alloc_slot.b27 w m s) ∧
      low32 w 2 = expansionSpan g.sc (g.activeIdx + 2) ∧ low32 w 6 = BitVec.ofNat 32 (g.activeIdx + 2) ∧
      low32 w 9 = expansionStride g.sc ∧
      ∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 2 → i ≠ 6 → i ≠ 9 → w[i] = v[i] := by
  have wf := mem.fields ⟨g.addr + 0x20, 2, g.word⟩ (HeapState.mem_fields_meta member (by
    simp [HeapState.metaFieldsOf]))
  obtain ⟨read, val⟩ : Readable m (g.addr + 32) 2 ∧ memLoad m (g.addr + 32) 16 = g.word.setWidth 16 := wf
  obtain ⟨rTable, lTable⟩ := class_load mem g.sc cls
  obtain ⟨count, stride, span⟩ := setupWords g.sc cls g.activeIdx (Nat.mod_lt _ (by decide))
  change Value.get 64 v[10] = _ at owner
  change Value.get 64 v[9] = _ at index
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b25_eval]
  simp only [owner, read, val, tablePC, classWord, tableIndex g.sc cls, rTable, lTable, index, ↓reduceIte]
  refine ⟨?_, ?step, ?span, ?count, ?stride, ?keep⟩
  case step => alloc_slot_jump
  case span => exact readLow32 span
  case count => exact readLow32 count
  case stride => exact readLow32 stride
  case keep => alloc_slot_regs

end ProvableZdr.Mallocng.AllocSlot
