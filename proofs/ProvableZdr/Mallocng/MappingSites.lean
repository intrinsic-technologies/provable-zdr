import ProvableZdr.Mallocng.WrapperReply
import ProvableZdr.Mallocng.AllocSlot.Common
import ProvableZdr.Llama2c.Img.Evals181
import ProvableZdr.Llama2c.Img.Evals197
import ProvableZdr.Llama2c.Img.Evals198

/-! The raw mapping sites outside alloc_meta. The group and large-allocation paths
pass anonymous private RW arguments to __mmap. Block 38 releases a large mapping
if the subsequent metadata allocation fails. -/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word)

namespace AllocSlot

theorem b65_mmap (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (save : Writable image.code m (word v 4 + 16) 8)
    (push : Writable image.code m (word v 4 - 8) 8) :
    let pc := place_alloc_slot.pc Fn.alloc_slot.code 272
    let m' := memStore (memStore m (word v 4 + 16) (word v 10)) (word v 4 - 8) pc
    ∃ u, (blk 65 Fn.alloc_slot.b65 v m s).blockStep image =
      .ofOption (Thread.enterFn image "__mmap" u m' (.call "alloc_slot" 66 (some ⟨64, pc⟩) :: s)) ∧
      ProvableZdr.Llama2c.Musl.Mman.mmapArgs u = ⟨0, word v 10, 3, 0x22, -1, 0⟩ := by
  dsimp only
  have push' := push.memStore (word v 4 + 16) (word v 10)
  simp only [word] at save push'
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b65_eval]
  simp only [save, push', ↓reduceIte]
  exact ⟨_, rfl, rfl⟩

end AllocSlot

namespace MallocImpl

set_option maxRecDepth 8192 in
theorem lookup : image.func "__libc_malloc_impl" = some (Fn.__libc_malloc_impl.ir place___libc_malloc_impl) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__libc_malloc_impl.fn, place___libc_malloc_impl⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__libc_malloc_impl")) rfl

noncomputable abbrev blk (b : Nat) (body : Placement → Body KernelData) (v : Regs)
    (m : KernelData) (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"__libc_malloc_impl", b, 0, ⟨v, body place___libc_malloc_impl, m⟩, s⟩

theorem b24_mmap (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (push : Writable image.code m (word v 4 - 8) 8) :
    let pc := place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 108
    ∃ u, (blk 24 Fn.__libc_malloc_impl.b24 v m s).blockStep image =
      .ofOption (Thread.enterFn image "__mmap" u (memStore m (word v 4 - 8) pc)
        (.call "__libc_malloc_impl" 25 (some ⟨64, pc⟩) :: s)) ∧
      ProvableZdr.Llama2c.Musl.Mman.mmapArgs u = ⟨0, word v 7 + 20, 3, 0x22, -1, 0⟩ := by
  dsimp only
  simp only [word] at push
  rw [Thread.blockStep_enter lookup, Fn.__libc_malloc_impl.b24_eval]
  simp only [push, ↓reduceIte]
  exact ⟨_, rfl, rfl⟩

theorem b38_munmap (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (push : Writable image.code m (word v 4 - 8) 8) :
    let pc := place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 156
    ∃ u, (blk 38 Fn.__libc_malloc_impl.b38 v m s).blockStep image =
      .ofOption (Thread.enterFn image "__munmap" u (memStore m (word v 4 - 8) pc)
        (.call "__libc_malloc_impl" 39 (some ⟨64, pc⟩) :: s)) ∧
      word u 7 = word v 3 ∧ word u 6 = word v 12 := by
  dsimp only
  simp only [word] at push
  rw [Thread.blockStep_enter lookup, Fn.__libc_malloc_impl.b38_eval]
  simp only [push, ↓reduceIte]
  exact ⟨_, rfl, rfl, rfl⟩

end MallocImpl
end ProvableZdr.Mallocng
