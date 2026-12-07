import ProvableZdr.Gate.CryptoBridge.BodyRule
import ProvableZdr.Gate.CryptoBridge.AesGcm.CutEffects
import ProvableZdr.Gate.CryptoBridge.Mapping
import LinuxUserProofs.Lift.Engine

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
attribute [local instance] bodyBindings

private theorem normalized {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] (c : MemoryCut) (p : BitVec 64) :
    (c.ruleAt (σ := σ) p).effect = c.op.eval p c.encoding.bytes.length c.mode := by
  funext s
  rw [c.evaluated, MemoryCut.ruleAt, CutEncoding.rule_bytes]

/-- Both backends use the same frozen encoding, addressing mode and normalized
effect. The process guard quantifies over all platform inputs. -/
noncomputable def MemoryCut.linked (c : MemoryCut) : LinkedRule aesText := by
  let p := BitVec.ofNat 64 (aesText.base + c.offset)
  let ram := c.ruleAt (σ := Ram) p
  let normalizedEffect := c.op.eval (σ := KernelData) p c.encoding.bytes.length c.mode
  refine ⟨⟨p, c.encoding.bytes, ForAllInputs (c.ruleAt (σ := KernelData) p).guard,
    normalizedEffect, ram.guard, ram.effect, .ordinary ?_ ?_ ?_ ?_⟩, ?_, ?_, ?_⟩
  · intro t pf
    apply StepEffectAt.of_models
    intro _ _ _ _ _ _ _ _ _
    have rule := (c.ruleAt (σ := KernelData) p).step
    rw [normalized c p] at rule
    simpa only [normalizedEffect, MemoryCut.ruleAt, CutEncoding.rule_bytes] using rule
  · intro t pf
    apply StepExactAt.of_models
    intro _ _ _ _ _ _ _ _ _
    have rule := (c.ruleAt (σ := KernelData) p).exactWrites
    rw [normalized c p] at rule
    simpa only [normalizedEffect, MemoryCut.ruleAt, CutEncoding.rule_bytes] using rule
  · simpa only [ram, MemoryCut.ruleAt, CutEncoding.rule_bytes] using ram.step
  · simpa only [ram, MemoryCut.ruleAt, CutEncoding.rule_bytes] using ram.exactWrites
  · have site := c.site (σ := Ram)
    have low : aesText.base + c.offset < 2^64 := by cases c <;> decide +kernel
    rw [show p.toNat = aesText.base + c.offset from Nat.mod_eq_of_lt low]
    simpa only [MemoryCut.ruleAt, CutEncoding.rule_bytes] using site.instruction
  all_goals
    have noRet : c.encoding.bytes ≠ [0xc3] := by cases c <;> decide +kernel
    have noPush : (Save.decode? c.encoding.bytes).isNone = true := by cases c <;> decide +kernel
    change StackAgreement _ c.encoding.bytes _
    simp [StackAgreement, noRet, Option.isNone_iff_eq_none.mp noPush]

end ProvableZdr.Gate.CryptoBridge.AesGcm
