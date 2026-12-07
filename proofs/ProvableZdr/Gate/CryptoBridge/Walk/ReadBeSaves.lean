import ProvableZdr.Gate.CryptoBridge.Walk.PushSequence

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

def readBeSaves : List StackPush.Site :=
  [⟨0x119090, 0x119091, .reg 5⟩, ⟨0x119091, 0x119093, .reg 15⟩,
   ⟨0x119093, 0x119095, .reg 14⟩, ⟨0x119095, 0x119097, .reg 13⟩,
   ⟨0x119097, 0x119099, .reg 12⟩, ⟨0x119099, 0x11909a, .reg 3⟩]

/-- Both scalar-decoder callers execute this same six-register prologue. -/
theorem readBeSaveRows : StackPush.Sequence table readBeSaves 0x119090 0x11909a := by
  unfold readBeSaves
  repeat' apply StackPush.Sequence.cons (StackPush.register rfl rfl rfl)
  exact .stop

end ProvableZdr.Gate.CryptoBridge.P256Body
