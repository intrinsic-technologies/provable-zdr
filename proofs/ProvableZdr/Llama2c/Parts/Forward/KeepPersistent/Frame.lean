import ProvableZdr.Llama2c.ChatLoop.EncodeHeap
import ProvableZdr.Llama2c.Parts.Forward

namespace ProvableZdr.Llama2c.Parts.Forward.KeepPersistent

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete Mallocng Llama2c.ChatLoop Musl.Stdio
open Llama2c.Main.Cleanup (transformerField)

noncomputable abbrev runPtr (entry : KernelState) (m : KernelData) (f : ProvableZdr.Llama2c.RunState.Field) :=
  memLoad m ((mainBase entry + 80 + 136) + BitVec.ofNat 64 f.offset) 64

theorem field_eq (entry : KernelState) (m : KernelData) (f : ProvableZdr.Llama2c.RunState.Field) :
    transformerField m (mainBase entry + 80) (10 + f.ctorIdx) = runPtr entry m f := by
  unfold transformerField runPtr
  simp only [show ¬(10 + f.ctorIdx < 2) by omega, show ¬(10 + f.ctorIdx < 9) by omega,
    show 10 + f.ctorIdx ≠ 9 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have addr : (mainBase entry + 80) + BitVec.ofNat 64 (136 + 8 * f.ctorIdx) =
      (mainBase entry + 80 + 136) + BitVec.ofNat 64 f.offset := by
    unfold ProvableZdr.Llama2c.RunState.Field.offset
    rw [BitVec.ofNat_add]; bv_omega
  rw [addr]

theorem writeFacts {l entry regs m H} (p : ChatPersistent l entry m)
    (stack : word regs 4 = Alloc.sp (chatCaller entry))
    (owned : Parts.Forward.RunBuffersOwned entry m H) (inv : HeapInv (heapEnv l) m H)
    {w : Range} (hw : w ∈ [(word regs 4 - 8, 8)] ++ Parts.Forward.positionWrites entry regs m) :
    (w.1.toNat + w.2 ≤ Memory.userLimit ∧
      ((0x419000 ≤ w.1.toNat ∧ ∀ r ∈ H.regions, NumDisjoint r.range w) ∨
        ∃ a ∈ H.allocs, Within w a)) ∧
    (∀ u : Range, (Within u (0x416fa0, 0x1220) ∨ Within u (0x413000, 0x2de8)) → NumDisjoint u w) ∧
    (∀ u : Range,
      ((mainBase entry + 968).toNat - 3352 ≤ u.1.toNat ∧ u.1.toNat + u.2 ≤ (mainBase entry + 968).toNat + 56) →
      NumDisjoint u w) ∧
    (∀ a ∈ H.allocs, (∀ f, a ≠ (runPtr entry m f, f.bytes)) → NumDisjoint a w) := by
  have sp := stack.trans (chatCaller_sp_eq entry)
  have low := p.window.low
  have bandOrRun :
      ((mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧
       w.1.toNat + w.2 ≤ (mainBase entry + 968).toNat - 3352) ∨
      ∃ f, w = (runPtr entry m f, f.bytes) := by
    simp only [List.singleton_append, Parts.Forward.positionWrites, List.mem_cons, List.mem_map] at hw
    rcases hw with rfl | rfl | ⟨f, _, rfl⟩
    · have addr : word regs 4 - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by rw [sp]; bv_omega
      left
      dsimp only
      rw [addr, p.window.at_ (by decide : 3360 ≤ 32712)]
      omega
    · have addr : word regs 4 - 496 = (mainBase entry + 968) - BitVec.ofNat 64 3848 := by rw [sp]; bv_omega
      left
      dsimp only
      rw [addr, p.window.at_ (by decide : 3848 ≤ 32712)]
      omega
    · exact .inr ⟨f, rfl⟩
  rcases bandOrRun with band | ⟨f, rfl⟩
  · have facts := encodePureWrite_facts (tokens := 0) (scratch := 0) p inv
        (fun h => (h rfl).elim) (fun h => (h rfl).elim) (w := w) (.inl band)
    exact ⟨facts.1, facts.2.1, fun u hu => .inr (Nat.le_trans band.2 hu.1),
      fun a ha _ => facts.2.2.2 a ha (by simp) (by simp)⟩
  · have ha := (owned f).2
    refine ⟨⟨allocLow_enc inv ha, .inr ⟨_, ha, Nat.le_refl _, Nat.le_refl _⟩⟩, ?_, ?_,
      fun a mem ne => allocNumDisjoint_enc inv mem ha (ne f)⟩
    · intro u hu
      apply NumDisjoint.symm
      apply allocApartStatic_enc p inv ha _ hu
      rcases hu with hd | hr
      · exact Nat.le_trans hd.2 (by decide)
      · exact Nat.le_trans hr.2 (by decide)
    · intro u hu
      exact (allocApartStack_enc p inv ha (by omega) hu.2).symm

end ProvableZdr.Llama2c.Parts.Forward.KeepPersistent
