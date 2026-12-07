import ProvableZdr.Mallocng.Free.Entry
import ProvableZdr.Mallocng.Contracts
import ProvableZdr.Mallocng.WrapperReply
import ProvableZdr.Llama2c.Musl.Mman.Munmap.Contract

/-! The external call sites and return of the release path. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs savedControls)
open ProvableZdr.Llama2c.Musl.Mman.Unmap (munmapSpec)

set_option maxRecDepth 8192

/-- Registers the epilogue passes through without reloading them from the stack. -/
def ReturnRegs (v : Regs) := (word v 14, word v 15, savedControls v, v[22])

theorem b29_unlocked (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (rd : Readable m needLocksAddr 1) (zero : memLoad m needLocksAddr 8 = 0) :
    ∃ w, (blk 29 Fn.__libc_free.b29 v m s).blockStep image = .next (blk 30 Fn.__libc_free.b30 w m s) ∧
      word w 12 = mallocLockAddr ∧ w[3] = v[3] ∧ w[5] = v[5] ∧ w[4] = v[4] ∧ ReturnRegs w = ReturnRegs v := by
  have need : place___libc_free.pc Fn.__libc_free.code 98 + 7 +
      BitVec.signExtend 64 (place___libc_free.rel32 Fn.__libc_free.code 3) = needLocksAddr := by decide +kernel
  have lock : place___libc_free.pc Fn.__libc_free.code 99 + 7 +
      BitVec.signExtend 64 (place___libc_free.rel32 Fn.__libc_free.code 4) = mallocLockAddr := by decide +kernel
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b29_eval]
  simp only [need, lock, rd, zero, X86Proofs.Refine.testFlags_ZF, BitVec.and_self, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step => free_jump
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem b30_call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (push : Writable image.code m (word v 4 - 8) 8) :
    let pc := place___libc_free.pc Fn.__libc_free.code 105
    ∃ w, (blk 30 Fn.__libc_free.b30 v m s).blockStep image =
      .ofOption (Thread.enterFn image "nontrivial_free" w (memStore m (word v 4 - 8) pc)
        (.call "__libc_free" 31 (some ⟨64, pc⟩) :: s)) ∧
      word w 7 = word v 3 ∧ word w 6 = ((word v 5).setWidth 32).setWidth 64 ∧ w[12] = v[12] ∧
      word w 4 = word v 4 - 8 ∧ ReturnRegs w = ReturnRegs v := by
  dsimp only
  simp only [word] at push
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b30_eval]
  simp only [push, ↓reduceIte]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b31_call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (push : Writable image.code m (word v 4 - 8) 8) :
    let pc := place___libc_free.pc Fn.__libc_free.code 109
    ∃ w, (blk 31 Fn.__libc_free.b31 v m s).blockStep image =
      .ofOption (Thread.enterFn image "__unlock" w (memStore m (word v 4 - 8) pc)
        (.call "__libc_free" 32 (some ⟨64, pc⟩) :: s)) ∧
      word w 7 = word v 12 ∧ word w 3 = word v 2 ∧ word w 5 = word v 0 ∧
      word w 4 = word v 4 - 8 ∧ ReturnRegs w = ReturnRegs v := by
  dsimp only
  simp only [word] at push
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b31_eval]
  simp only [push, ↓reduceIte]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b33_call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (push : Writable image.code m (word v 4 - 8) 8) :
    let pc := place___libc_free.pc Fn.__libc_free.code 112
    ∃ w, (blk 33 Fn.__libc_free.b33 v m s).blockStep image =
      .ofOption (Thread.enterFn image "__errno_location" w (memStore m (word v 4 - 8) pc)
        (.call "__libc_free" 34 (some ⟨64, pc⟩) :: s)) ∧
      w[3] = v[3] ∧ w[5] = v[5] ∧
      word w 4 = word v 4 - 8 ∧ ReturnRegs w = ReturnRegs v := by
  dsimp only
  simp only [word] at push
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b33_eval]
  simp only [push, ↓reduceIte]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem b34_call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (rd : Readable m (word v 0) 4) (push : Writable image.code m (word v 4 - 8) 8) :
    let pc := place___libc_free.pc Fn.__libc_free.code 117
    ∃ w, (blk 34 Fn.__libc_free.b34 v m s).blockStep image =
      .ofOption (Thread.enterFn image "__munmap" w (memStore m (word v 4 - 8) pc)
        (.call "__libc_free" 35 (some ⟨64, pc⟩) :: s)) ∧
      word w 7 = word v 5 ∧ word w 6 = word v 3 ∧ word w 12 = word v 0 ∧
        word w 13 = (memLoad m (word v 0) 32).setWidth 64 ∧
      word w 4 = word v 4 - 8 ∧ ReturnRegs w = ReturnRegs v := by
  dsimp only
  simp only [word] at push rd
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b34_eval]
  simp only [rd, push, ↓reduceIte]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b32_step (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (blk 32 Fn.__libc_free.b32 v m s).blockStep image = .next
      (if word v 3 = 0 then blk 21 Fn.__libc_free.b21 w m s else blk 33 Fn.__libc_free.b33 w m s) ∧
      w[3] = v[3] ∧ w[4] = v[4] ∧ w[5] = v[5] ∧ ReturnRegs w = ReturnRegs v := by
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b32_eval]
  simp only [word, X86Proofs.Refine.testFlags_ZF, BitVec.and_self]
  by_cases z : Value.get 64 v[3] = 0
  · simp only [z, beq_self_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?_⟩
    case step => free_jump
    exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [beq_eq_false_iff_ne.mpr z, Bool.false_eq_true, z, ↓reduceIte]
    refine ⟨?_, ?step, ?_⟩
    case step => free_jump
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem b35_restore (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (wr : Writable image.code m (word v 12) 4) :
    ∃ w, (blk 35 Fn.__libc_free.b35 v m s).blockStep image = .next
      (blk 21 Fn.__libc_free.b21 w (memStore m (word v 12) ((word v 13).setWidth 32)) s) ∧
      w[4] = v[4] ∧ ReturnRegs w = ReturnRegs v := by
  simp only [word] at wr
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b35_eval]
  simp only [wr, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step => free_jump
  exact ⟨rfl, rfl⟩

/-- The release call's concrete reply and the rule supplied at public entry. -/
theorem munmap_trace {Rule : KernelState × Decision → Prop} {c : ProvableZdr.Llama2c.Call} {o rs}
    (cover : HeapRuleAt c.mem.current Rule) (post : munmapSpec.post c o rs) :
    HeapTrace c.mem.current Rule rs := by
  obtain ⟨t, s, d, value, k, _, rfl, kept, _, call, _⟩ := post
  apply HeapTrace.of_replies cover
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact HeapReply.of_munmap kept call

end ProvableZdr.Mallocng.Free
