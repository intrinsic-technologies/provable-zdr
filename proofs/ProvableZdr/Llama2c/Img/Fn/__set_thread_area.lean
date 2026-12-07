/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Musl.SetThreadArea.Generated.Fn.__set_thread_area
import X86Proofs.VM.Func

namespace ProvableZdr.Llama2c.Img.Fn.__set_thread_area

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable abbrev code := LinuxUserProofs.Musl.SetThreadArea.Generated.Fn.__set_thread_area.code
noncomputable abbrev sig := LinuxUserProofs.Musl.SetThreadArea.Generated.Fn.__set_thread_area.sig
noncomputable abbrev counts := LinuxUserProofs.Musl.SetThreadArea.Generated.Fn.__set_thread_area.counts
noncomputable abbrev live := LinuxUserProofs.Musl.SetThreadArea.Generated.Fn.__set_thread_area.live
noncomputable abbrev b0 := LinuxUserProofs.Musl.SetThreadArea.Generated.Fn.__set_thread_area.b0
noncomputable abbrev b1 := LinuxUserProofs.Musl.SetThreadArea.Generated.Fn.__set_thread_area.b1
noncomputable abbrev b2 := LinuxUserProofs.Musl.SetThreadArea.Generated.Fn.__set_thread_area.b2
noncomputable abbrev blockTable := LinuxUserProofs.Musl.SetThreadArea.Generated.Fn.__set_thread_area.blockTable
noncomputable abbrev ir := LinuxUserProofs.Musl.SetThreadArea.Generated.Fn.__set_thread_area.ir
noncomputable abbrev fn := LinuxUserProofs.Musl.SetThreadArea.Generated.Fn.__set_thread_area.fn

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x410a52 : Nat := 0
noncomputable abbrev block_0x410a5f : Nat := 1
noncomputable abbrev block_0x410a61 : Nat := 2

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 3 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 3 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__set_thread_area
