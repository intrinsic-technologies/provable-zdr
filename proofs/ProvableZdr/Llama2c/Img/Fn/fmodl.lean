/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.fmodl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0xDB, 0x6C, 0x24, 0x18, 0xDB, 0x6C, 0x24, 0x08, 0xD9, 0xF8, 0xDF, 0xE0, 0xF6, 0xC4, 0x04, 0x75,
    0xF7, 0xDD, 0xD9]
  instrs := [(0x0, 4), (0x8, 2), (0x11, 2)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x8 .nil .nil) (.node 0x11 .nil .nil))
  firsts := (.node 0x0 (.node 0x1 .nil .nil) (.node 0x2 .nil .nil))

noncomputable def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [1] (.node [1] .nil .nil) (.node [1] .nil .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x0 (.node 0x0 .nil .nil) (.node 0x0 .nil .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 2)

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 1)

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 0)

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) .nil .nil) (.node (b2 π) .nil .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"fmodl", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40eb75 : Nat := 0
noncomputable abbrev block_0x40eb7d : Nat := 1
noncomputable abbrev block_0x40eb86 : Nat := 2

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 3 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 3 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.fmodl
