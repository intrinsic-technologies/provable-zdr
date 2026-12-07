import ProvableZdr.Llama2c.Img.Evals516
import ProvableZdr.Llama2c.Img.Evals517
import ProvableZdr.Llama2c.Musl.Libm.Scratch

namespace ProvableZdr.Llama2c.Musl.Libm.Floor
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.floor
open Prelude.Execution.CallingConvention (mxcsrControlBits)

set_option maxRecDepth 8000

/-- Readability and alignment of the RIP-relative constants used by the lifted instructions. -/
structure Reads (π : Placement) (m : KernelData) : Prop where
  at0 : Readable m (π.pc code 13 + 8 + (π.rel32 code 0).signExtend 64) 8
  at1 : Readable m (π.pc code 32 + 8 + (π.rel32 code 1).signExtend 64) 8
  at2 : Readable m (π.pc code 38 + 8 + (π.rel32 code 2).signExtend 64) 8

variable {img : Image KernelData} {π : Placement} (lookup : img.func "floor" = some (ir π))

private abbrev FrameAt (b : Nat) (body : Body KernelData) (n : Nat) :=
  ∀ c v, Scratch.Ready img.code (Reads π) 8 c v →
    Blocks.Run img (Scratch.post 8 c) n ⟨"floor", b, 0, ⟨v, body, c.mem⟩, []⟩

include lookup

private theorem at5 : FrameAt (π := π) (img := img) 5 (b5 π) 1 := by
  intro c v h
  apply Blocks.block lookup (b := 5) (k := 1) (n := 0) (by decide : max 1 (counts 5).length ≤ 1)
  rw [Thread.blockStep_enter lookup, b5_eval]
  try extract_lets
  simp only [h.returnable.1, h.returnable.2, and_self, ↓reduceIte]
  rw [Thread.transfer_returned, Thread.ret_nil]
  apply Scratch.finish h
  · exact KeptBytes.refl ..
  all_goals first | rfl | scalar_controls v

private theorem at9 : FrameAt (π := π) (img := img) 9 (b9 π) 2 := by
  intro c v h
  apply Blocks.block lookup (b := 9) (k := 2) (n := 0) (by decide : max 1 (counts 9).length ≤ 2)
  rw [Thread.blockStep_enter lookup, b9_eval]
  try extract_lets
  simp only [h.coeffs.at2, h.mask, h.returnable.1, h.returnable.2, and_self, ↓reduceIte]
  rw [Thread.transfer_returned, Thread.ret_nil]
  apply Scratch.finish h
  · exact KeptBytes.refl ..
  all_goals first | rfl | scalar_controls v

private theorem at4 : FrameAt (π := π) (img := img) 4 (b4 π) 6 := by
  intro c v h
  apply Blocks.block lookup (b := 4) (k := 4) (n := 2) (by decide : max 1 (counts 4).length ≤ 4)
  rw [Thread.blockStep_enter lookup, b4_eval]
  try extract_lets
  simp only [h.mask, ↓reduceIte]
  apply Blocks.branch
  · apply Blocks.go lookup (body := b9 π) rfl
    refine at9 lookup c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go lookup (body := b5 π) rfl
    apply Blocks.Run.mono (n := 1) (bound := by decide)
    refine at5 lookup c _ (h.next ?_)
    scalar_keep_regs v

private theorem at7 : FrameAt (π := π) (img := img) 7 (b7 π) 3 := by
  intro c v h
  apply Blocks.block lookup (b := 7) (k := 3) (n := 0) (by decide : max 1 (counts 7).length ≤ 3)
  rw [Thread.blockStep_enter lookup, b7_eval]
  have write := h.write
  have slot : Value.get 64 v[4] - 8 = Scratch.address c 8 := by
    rw [h.keep.2.1]
    rfl
  simp only [h.coeffs.at1, slot, write, readable_memStore_iff, h.load (w := 64) _ rfl, h.returnable.1, h.returnable.2, and_self, ↓reduceIte]
  rw [Thread.transfer_returned, Thread.ret_nil]
  apply Scratch.finish h
  · exact KeptBytes.store ..
  all_goals first | rfl | scalar_controls v

private theorem at6 : FrameAt (π := π) (img := img) 6 (b6 π) 11 := by
  intro c v h
  apply Blocks.block lookup (b := 6) (k := 5) (n := 6) (by decide : max 1 (counts 6).length ≤ 5)
  rw [Thread.blockStep_enter lookup, b6_eval]
  try extract_lets
  simp only [h.mask, ↓reduceIte]
  apply Blocks.branch
  · apply Blocks.go lookup (body := b4 π) rfl
    refine at4 lookup c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go lookup (body := b7 π) rfl
    apply Blocks.Run.mono (n := 3) (bound := by decide)
    refine at7 lookup c _ (h.next ?_)
    scalar_keep_regs v

private theorem at8 : FrameAt (π := π) (img := img) 8 (b8 π) 3 := by
  intro c v h
  apply Blocks.block lookup (b := 8) (k := 3) (n := 0) (by decide : max 1 (counts 8).length ≤ 3)
  rw [Thread.blockStep_enter lookup, b8_eval]
  have write := h.write
  have slot : Value.get 64 v[4] - 8 = Scratch.address c 8 := by
    rw [h.keep.2.1]
    rfl
  simp only [slot, write, readable_memStore_iff, h.load (w := 64) _ rfl, h.returnable.1, h.returnable.2, and_self, ↓reduceIte]
  rw [Thread.transfer_returned, Thread.ret_nil]
  apply Scratch.finish h
  · exact KeptBytes.store ..
  all_goals first | rfl | scalar_controls v

private theorem at3 : FrameAt (π := π) (img := img) 3 (b3 π) 11 := by
  intro c v h
  apply Blocks.block lookup (b := 3) (k := 5) (n := 6) (by decide : max 1 (counts 3).length ≤ 5)
  rw [Thread.blockStep_enter lookup, b3_eval]
  try extract_lets
  simp only [h.mask, ↓reduceIte]
  apply Blocks.branch
  · apply Blocks.go lookup (body := b8 π) rfl
    apply Blocks.Run.mono (n := 3) (bound := by decide)
    refine at8 lookup c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go lookup (body := b4 π) rfl
    refine at4 lookup c _ (h.next ?_)
    scalar_keep_regs v

private theorem at2 : FrameAt (π := π) (img := img) 2 (b2 π) 15 := by
  intro c v h
  apply Blocks.block lookup (b := 2) (k := 4) (n := 11) (by decide : max 1 (counts 2).length ≤ 4)
  rw [Thread.blockStep_enter lookup, b2_eval]
  try extract_lets
  simp only [h.coeffs.at0, ↓reduceIte]
  apply Blocks.branch
  · apply Blocks.go lookup (body := b6 π) rfl
    refine at6 lookup c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go lookup (body := b3 π) rfl
    refine at3 lookup c _ (h.next ?_)
    scalar_keep_regs v

private theorem at1 : FrameAt (π := π) (img := img) 1 (b1 π) 21 := by
  intro c v h
  apply Blocks.block lookup (b := 1) (k := 6) (n := 15) (by decide : max 1 (counts 1).length ≤ 6)
  rw [Thread.blockStep_enter lookup, b1_eval]
  try extract_lets
  simp only [h.mask, ↓reduceIte]
  apply Blocks.branch
  · apply Blocks.go lookup (body := b5 π) rfl
    apply Blocks.Run.mono (n := 1) (bound := by decide)
    refine at5 lookup c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go lookup (body := b2 π) rfl
    refine at2 lookup c _ (h.next ?_)
    scalar_keep_regs v

private theorem at0 : FrameAt (π := π) (img := img) 0 (b0 π) 28 := by
  intro c v h
  apply Blocks.block lookup (b := 0) (k := 7) (n := 21) (by decide : max 1 (counts 0).length ≤ 7)
  rw [Thread.blockStep_enter lookup, b0_eval]
  try extract_lets
  apply Blocks.branch
  · apply Blocks.go lookup (body := b5 π) rfl
    apply Blocks.Run.mono (n := 1) (bound := by decide)
    refine at5 lookup c _ (h.next ?_)
    scalar_keep_regs v
  · apply Blocks.go lookup (body := b1 π) rfl
    refine at1 lookup c _ (h.next ?_)
    scalar_keep_regs v

theorem within : SatisfiesWithin img "floor" (Scratch.spec img.code (Reads π) 8) (fun _ => 28) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, pre⟩
  obtain ⟨o, run, post⟩ := at0 lookup c c.args ⟨pre, Keep.refl _⟩
  refine ⟨_, o, ?_, run, post⟩
  rw [Thread.enterFn_of_func lookup, Thread.enter_of_func lookup]
  rfl

end ProvableZdr.Llama2c.Musl.Libm.Floor
