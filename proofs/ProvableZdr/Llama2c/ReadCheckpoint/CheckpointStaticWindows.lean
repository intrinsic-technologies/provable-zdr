import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSlot
import ProvableZdr.Llama2c.Musl.Stdio.ExitFileWindows

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86Proofs LinuxUser LinuxUserProofs Musl.Stdio Composition Concrete Mallocng

structure ReaderStaticWindows (m : KernelData) : Prop where
  input : ExitFile.consumed m stdin
  output : ExitFile.drained m stdout

theorem CheckpointSlot.staticWindows {l ds H s} (slot : CheckpointSlot l ds H s)
    (stdio : Concrete.StdioInv l s H) : ReaderStaticWindows s.external := by
  refine ⟨slot.locals.beforeChat.empty,?_⟩
  have empty := slot.noOutput.stdout
  change (field s.external stdout 40 64).toNat - (field s.external stdout 56 64).toNat = 0 at empty
  rcases stdio.staticOut.writeBounds with ⟨base,pos,_⟩ | ⟨_,le,_,_⟩
  · exact pos.trans base.symm
  · exact BitVec.eq_of_toNat_eq (Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp empty) le)

theorem ReaderStaticWindows.ofFields {m n} (h : ReaderStaticWindows m)
    (fields : ∀ p ∈ ([stdin,stdout] : List Ptr), ∀ off ∈ ([8,16,40,56] : List Nat),
      field n p off 64 = field m p off 64) : ReaderStaticWindows n :=
  ⟨(fields _ (by simp) _ (by simp)).trans (h.input.trans (fields _ (by simp) _ (by simp)).symm),
   (fields _ (by simp) _ (by simp)).trans (h.output.trans (fields _ (by simp) _ (by simp)).symm)⟩

theorem ReaderStaticWindows.heapKeep {m n ranges} (h : ReaderStaticWindows m)
    (keep : BytesKept m n ranges) (input : (stdin,fileBytes) ∈ ranges)
    (output : (stdout,fileBytes) ∈ ranges) : ReaderStaticWindows n := by
  apply h.ofFields
  intro p hp off ho
  have bound : off+64/8 ≤ fileBytes := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl|rfl|rfl|rfl <;> decide
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · exact FileHeap.fieldKept keep input bound
  · exact FileHeap.fieldKept keep output bound

end ProvableZdr.Llama2c.ReadCheckpoint
