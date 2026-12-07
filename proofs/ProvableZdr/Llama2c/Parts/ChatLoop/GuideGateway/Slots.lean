import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Guides

namespace ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat.NativePrompt

/-- Stack words outside the destination and the first user's pointer store. -/
def FrameKept (entry : KernelState) (site : Guide.Site) (a b : KernelData) : Prop :=
  ∀ off bits, off + bits / 8 ≤ 2384 →
    (off + bits / 8 ≤ guideDestFrameOff site ∨ guideDestFrameOff site + 512 ≤ off) →
    (site ≠ .first ∨ off + bits / 8 ≤ 16 ∨ 24 ≤ off) →
    memLoad b (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits =
      memLoad a (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits

theorem slotsOfFrame {entry t a b} (old : Slots entry t a) (small : t.sys.length < 512)
    (space : b.currentSpace? = a.currentSpace?) (keep : FrameKept entry t.site a b) :
    Slots entry t b := by
  have lo : 144 ≤ guideDestFrameOff t.site := by cases t.site <;> decide
  have hi : guideDestFrameOff t.site + 512 ≤ 2328 := by cases t.site <;> decide
  have rsp : (chatCaller entry).rsp = Alloc.sp (chatCaller entry) + BitVec.ofNat 64 2376 := by
    unfold Alloc.sp Alloc.bottom
    bv_omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have bound := i.isLt
    exact (keep (2328 + 8*i.val) 64 (by omega) (.inr (by omega)) (.inr (.inr (by omega)))).trans
      (old.saves.bank i)
  · rw [rsp]
    exact (keep 2376 64 (by decide) (.inr (by omega)) (.inr (.inr (by decide)))).trans
      (rsp ▸ old.saves.ret)
  · exact (keep 8 64 (by decide) (.inl (by omega)) (.inr (.inl (by decide)))).trans old.tokens
  · exact (keep 24 64 (by decide) (.inl (by omega)) (.inr (.inr (by decide)))).trans old.transformer
  · exact (keep 32 64 (by decide) (.inl (by omega)) (.inr (.inr (by decide)))).trans old.tokenizer
  · exact (keep 44 32 (by decide) (.inl (by omega)) (.inr (.inr (by decide)))).trans old.steps
  · intro again
    exact (keep 16 64 (by decide) (.inl (by omega)) (.inl (by simp [again]))).trans (old.previous again)
  · intro again
    exact (keep 48 64 (by decide) (.inl (by omega)) (.inr (.inr (by decide)))).trans (old.repeatDst again)
  · intro again
    exact (keep 56 64 (by decide) (.inl (by omega)) (.inr (.inr (by decide)))).trans (old.repeatFmt again)
  · intro first
    have str := old.system first
    have view : Memory.space b = Memory.space a := by simp [Memory.space, space]
    refine ⟨str.1, ⟨str.2.1.1, Accessible.of_space' view str.2.1.2⟩, ?_⟩
    intro i inside
    have fit : i < t.sys.length + 1 := by simpa using inside
    have addr : Alloc.sp (chatCaller entry) + 144 + BitVec.ofNat 64 i =
        Alloc.sp (chatCaller entry) + BitVec.ofNat 64 (144 + i) := by rw [BitVec.ofNat_add]; bv_omega
    rw [addr]
    exact (keep (144+i) 8 (by omega) (.inl (by simp [first, guideDestFrameOff]; omega))
      (.inr (.inr (by omega)))).trans (addr ▸ str.2.2 i inside)

end ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway
