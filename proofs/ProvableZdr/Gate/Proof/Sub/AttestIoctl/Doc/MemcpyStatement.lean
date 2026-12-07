import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Contracts

/-! # The document memcpy contract, statement

The ATTEST arm copies the document with `memcpy` (`0x4067f0`, RET `0x40681e`) at `0x40309a`:
`rdi = 0x5510e9`, `rsi` in the reply buffer, `rdx = n < 0x363a`. The main proof only has memcpy facts for
fixed counts (`Memcpy.checked` by `decide`). This one is for a dynamic count. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser

/-- At memcpy's RET under the CALL `0x40309a`, the source being readable at the CALL (`rep movs`
accepts the top user page, `gateByte` does not): the destination holds the source bytes, and
nothing else changed except the return slot `[rsp-8, rsp)` of the CALL; `r14` and `rbx` are kept. -/
def MemcpyDocLeg : Prop :=
  Leg [0x40309a] [0x40681e] fun s u =>
    ∀ src dst n, s.regValue .rsi = BitVec.ofNat 64 src → s.regValue .rdi = BitVec.ofNat 64 dst →
      s.regValue .rdx = BitVec.ofNat 64 n → n < 0x363a → src + n < 2^64 → dst + n < 2^64 →
      (src + n ≤ dst ∨ dst + n ≤ src) →
      (src + n + 8 ≤ (s.regValue .rsp).toNat ∨ (s.regValue .rsp).toNat ≤ src) →
      (∀ j < n, (Control.gateByte s (src + j)).isSome) →
      u.regValue .r14 = s.regValue .r14 ∧ u.regValue .rbx = s.regValue .rbx ∧
      (∀ j < n, Control.gateByte u (dst + j) = Control.gateByte s (src + j)) ∧
      ∀ a, ¬ (dst ≤ a ∧ a < dst + n) →
        ¬ ((s.regValue .rsp).toNat - 8 ≤ a ∧ a < (s.regValue .rsp).toNat) →
        Control.gateByte u a = Control.gateByte s a

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
