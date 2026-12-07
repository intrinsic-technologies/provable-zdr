/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Musl.UnderscoreExit.Generated.Fn._Exit
import X86Proofs.VM.Func

namespace ProvableZdr.Llama2c.Img.Fn._Exit

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable abbrev code := LinuxUserProofs.Musl.UnderscoreExit.Generated.Fn._Exit.code
noncomputable abbrev sig := LinuxUserProofs.Musl.UnderscoreExit.Generated.Fn._Exit.sig
noncomputable abbrev counts := LinuxUserProofs.Musl.UnderscoreExit.Generated.Fn._Exit.counts
noncomputable abbrev live := LinuxUserProofs.Musl.UnderscoreExit.Generated.Fn._Exit.live
noncomputable abbrev b0 := LinuxUserProofs.Musl.UnderscoreExit.Generated.Fn._Exit.b0
noncomputable abbrev b1 := LinuxUserProofs.Musl.UnderscoreExit.Generated.Fn._Exit.b1
noncomputable abbrev b2 := LinuxUserProofs.Musl.UnderscoreExit.Generated.Fn._Exit.b2
noncomputable abbrev b3 := LinuxUserProofs.Musl.UnderscoreExit.Generated.Fn._Exit.b3
noncomputable abbrev b4 := LinuxUserProofs.Musl.UnderscoreExit.Generated.Fn._Exit.b4
noncomputable abbrev b5 := LinuxUserProofs.Musl.UnderscoreExit.Generated.Fn._Exit.b5
noncomputable abbrev blockTable := LinuxUserProofs.Musl.UnderscoreExit.Generated.Fn._Exit.blockTable
noncomputable abbrev ir := LinuxUserProofs.Musl.UnderscoreExit.Generated.Fn._Exit.ir
noncomputable abbrev fn := LinuxUserProofs.Musl.UnderscoreExit.Generated.Fn._Exit.fn

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40cb20 : Nat := 0
noncomputable abbrev block_0x40cb28 : Nat := 1
noncomputable abbrev block_0x40cb2a : Nat := 2
noncomputable abbrev block_0x40cb2f : Nat := 3
noncomputable abbrev block_0x40cb32 : Nat := 4
noncomputable abbrev block_0x40cb34 : Nat := 5

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 6 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 6 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn._Exit
