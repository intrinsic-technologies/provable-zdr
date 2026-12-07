/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close
import X86Proofs.VM.Func

namespace ProvableZdr.Llama2c.Img.Fn.__aio_close

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable abbrev code := LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.code
noncomputable abbrev sig := LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.sig
noncomputable abbrev counts := LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.counts
noncomputable abbrev live := LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.live
noncomputable abbrev b0 := LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.b0
noncomputable abbrev blockTable := LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.blockTable
noncomputable abbrev ir := LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.ir
noncomputable abbrev fn := LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.fn

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40c78b : Nat := 0

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 1 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 1 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__aio_close
