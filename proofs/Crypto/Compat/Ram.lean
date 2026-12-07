import X86Proofs.Step.Memory
import X86Proofs.Instructions.Add.Generated.Imm32.Triple

/-! RAM specializations for older machine proofs. The new memory model also supports
other address spaces, so a register-only instruction can require an explicit state type. -/
namespace Crypto.Compat

open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

/-- Preserve the RAM interface for proofs that bind this rule before supplying a state. -/
abbrev add_r64_imm32_effect_step [Bindings] :=
  X86Proofs.add_r64_imm32_effect_step (σ := Ram)

/-- The target model covers stores crossing a page under the same RAM allocation premise. -/
abbrev logicalMemWrite_run_align_any [Bindings] (s : RamState) (h : DataReady s)
    (isStack : Bool) (addr : BitVec 64) (n : Nat)
    (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 ∨ n = 128) (v : BitVec n)
    (align : Memory_Alignment_Type) (halign : AlignmentOk align addr (n / 8))
    (hlow : addr.toNat + n / 8 ≤ 2^32)
    (hmem : ∀ i, i < n / 8 → (s.external[addr + BitVec.ofNat 64 i]?).isSome) :=
  X86Proofs.logicalMemWrite_run_align s h isStack addr n hn v align halign hlow hmem false

/-- Discharge a closed RAM bound after eliminating the typeclass-dependent limit. -/
macro "crypto_decide_ram" : tactic =>
  `(tactic| (rw [X86Proofs.memoryLimit_ram] <;> decide +kernel))

end Crypto.Compat
