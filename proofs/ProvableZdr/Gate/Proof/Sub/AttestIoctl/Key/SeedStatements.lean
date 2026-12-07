import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.Record

/-! # `KeyPairAtStart`, the seed half: statements

At the encoder start `0x402d7e` the joint fact is: a drawn seed is at `0x451040` and its public
key at `0x447ac8`. The two halves meet at three states of one history:
* the reload CALL `0x402d35` (`PairFromReload`), whose source is the record's `[0x447b30, 0x447b91)`;
* the record CALL `0x401c08` (`record_at_reload`, proved: all 97 bytes), whose source is
  `[0x447bb0, 0x447c11)`;
* the intoRecord CALL `0x401bed` (`PairAtRecord`), where `[0x447bb0, 0x447bd0)` is the seed copy
  (`SeedCopied`) and `[0x447ac8, 0x447b09)` the saved public key (pk half).

The seed half proves `PairFromReload`, `PairAtRecord`, `SeedCopied` and `SeedDrawn`. The pk half
proves that at the intoRecord CALL the key slot holds `Hpke.publicKey` of the seed at `0x447a50` of
the public-key CALL `0x40191a`, which `SeedDrawn` shows is drawn. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CallSetup

/-- `key_from_reload` with the seed: at `0x402d7e`, the 32 bytes at `0x451040` are what
`[0x447b30, 0x447b50)` held at the same reload CALL (the tail `0x402d3b..0x402d77` copies them to
`rbx+0x3000`; the reload memcpy writes only `[0x447ac8, 0x447b09)`). -/
def PairFromReload : Prop :=
  ∀ {h x w}, Invariant installed h x w → Control.selected x → x.RIP = 0x402d7e →
    ∃ pre r tail c, h = pre ++ r :: tail ∧ Invariant installed pre r.before c ∧
      Control.selected r.before ∧ r.before.RIP = 0x402d35 ∧
      (∀ j : Fin 65, ∀ v, Control.gateByte r.before (0x447b50+j.val) = some v →
        Control.gateByte x (0x447ac8+j.val) = some v) ∧
      ∀ j : Fin 32, ∀ v, Control.gateByte r.before (0x447b30+j.val) = some v →
        Control.gateByte x (0x451040+j.val) = some v

/-- At the record CALL `0x401c08`: the intoRecord CALL `0x401bed` before it, whose key slot
`[0x447ac8, 0x447b09)` became `[0x447bd0, 0x447c11)` (the copy) and whose seed copy
`[0x447bb0, 0x447bd0)` is kept (memcpy writes only its destination). -/
def PairAtRecord : Prop :=
  ∀ {h c w}, Invariant installed h c w → Control.selected c → c.RIP = 0x401c08 →
    ∃ pre q tail w', h = pre ++ q :: tail ∧ Invariant installed pre q.before w' ∧
      Control.selected q.before ∧ q.before.RIP = 0x401bed ∧
      (∀ j : Fin 65, ∀ v, Control.gateByte q.before (0x447ac8+j.val) = some v →
        Control.gateByte c (0x447bd0+j.val) = some v) ∧
      ∀ j : Fin 32, ∀ v, Control.gateByte q.before (0x447bb0+j.val) = some v →
        Control.gateByte c (0x447bb0+j.val) = some v

/-- At the intoRecord CALL `0x401bed` the seed copy `[0x447bb0, 0x447bd0)` holds the observed
seed `[0x447a50, 0x447a70)` (the qword copy `0x401b9d..0x401bd5`). -/
def SeedCopied : Prop :=
  ∀ {h q w}, Invariant installed h q w → Control.selected q → q.RIP = 0x401bed →
    ∀ j : Fin 32, ∀ v, Control.gateByte q (0x447a50+j.val) = some v →
      Control.gateByte q (0x447bb0+j.val) = some v

/-- At the public-key CALL `0x40191a` the observed seed `[0x447a50, 0x447a70)` is a drawn seed
with a public key (the scalar output, copied at `0x401561..0x401589`). -/
def SeedDrawn : Prop :=
  ∀ {h p w}, Invariant installed h p w → Control.selected p → p.RIP = 0x40191a →
    ∃ seed pk, seed.size = 32 ∧ seed ∈ (rxAt installed h).draws ∧
      Hpke.publicKey seed = some pk ∧ bytesAt p 0x447a50 seed

/-- `%r12` holds the key slot `0x447ac8` (set by `lea r12,[rsp+0xf8]` at `0x40143f`) where the
save and intoRecord CALLs take it as an argument. The pk half proves it; the seed half
takes it as a parameter. -/
def R12AtCopies : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s →
    (s.RIP = 0x40193f ∨ s.RIP = 0x401bea) → s.regValue .r12 = 0x447ac8

set_option maxRecDepth 65536 in
/-- The two memcpy origins the seed half uses: the intoRecord and reload copies keep the seed
bytes, and the intoRecord copy moves the key slot. -/
theorem seed_origins :
    (∀ j : Fin 32, moveOrigin .intoRecord (0x447bb0+j.val) = 0x447bb0+j.val) ∧
    (∀ j : Fin 32, moveOrigin .reload (0x447b30+j.val) = 0x447b30+j.val) ∧
    (∀ j : Fin 65, moveOrigin .intoRecord (0x447bd0+j.val) = 0x447ac8+j.val) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
