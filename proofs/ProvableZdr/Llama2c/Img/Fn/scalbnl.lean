/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.scalbnl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0xDB, 0x6C, 0x24, 0x08, 0x81, 0xFF, 0xFF, 0x3F, 0x00, 0x00, 0x7E, 0x45, 0x8D, 0x87, 0x01, 0xC0,
    0xFF, 0xFF, 0xDB, 0x2D, 0x00, 0x00, 0x00, 0x00, 0xDC, 0xC9, 0x3D, 0xFF, 0x3F, 0x00, 0x00, 0x7E,
    0x14, 0x8D, 0x87, 0x02, 0x80, 0xFF, 0xFF, 0xDE, 0xC9, 0xBA, 0xFF, 0x3F, 0x00, 0x00, 0x39, 0xD0,
    0x0F, 0x4F, 0xC2, 0xEB, 0x06, 0xDD, 0xD8, 0xEB, 0x02, 0xDD, 0xD8, 0xD9, 0xE8, 0x66, 0x05, 0xFF,
    0x3F, 0xDB, 0x7C, 0x24, 0xE8, 0x66, 0x89, 0x44, 0x24, 0xF0, 0xDB, 0x6C, 0x24, 0xE8, 0xDE, 0xC9,
    0xC3, 0x89, 0xF8, 0x81, 0xFF, 0x02, 0xC0, 0xFF, 0xFF, 0x7D, 0xE0, 0xDB, 0x2D, 0x00, 0x00, 0x00,
    0x00, 0x05, 0x8D, 0x3F, 0x00, 0x00, 0xDC, 0xC9, 0x3D, 0x02, 0xC0, 0xFF, 0xFF, 0x7D, 0xCA, 0x8D,
    0x87, 0x1A, 0x7F, 0x00, 0x00, 0xDE, 0xC9]
  instrs := [(0x0, 4), (0xc, 6), (0x12, 6), (0x21, 6), (0x27, 2), (0x35, 2), (0x39, 2), (0x3b, 2),
    (0x51, 2), (0x53, 6), (0x59, 2), (0x5b, 6), (0x6f, 6), (0x75, 2)]
  relocs := [⟨0x14, .pc32, ".rodata", 1820⟩, ⟨0x5d, .pc32, ".rodata", 1836⟩]
  links := []
  offsets := (.node 0x0 (.node 0xc (.node 0x21 (.node 0x3b .nil .nil) (.node 0x5b .nil .nil))
    (.node 0x35 (.node 0x53 .nil .nil) (.node 0x75 .nil .nil))) (.node 0x12 (.node 0x27
    (.node 0x51 .nil .nil) (.node 0x6f .nil .nil)) (.node 0x39 (.node 0x59 .nil .nil) .nil)))
  firsts := (.node 0x0 (.node 0x1 (.node 0x5 (.node 0xb .nil .nil) .nil) (.node 0x7 .nil .nil))
    (.node 0x3 (.node 0x6 (.node 0xc .nil .nil) .nil) (.node 0x8 .nil .nil)))

noncomputable def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [1] (.node [1, 1] (.node [1] (.node [1] .nil .nil) .nil) (.node [1] .nil .nil))
    (.node [1, 1] (.node [1] (.node [1, 1] .nil .nil) .nil) (.node [1, 3, 1] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x0 (.node 0x80 (.node 0x0 (.node 0x0 .nil .nil) .nil) (.node 0x0 .nil .nil)) (.node 0x80
    (.node 0x0 (.node 0x80 .nil .nil) .nil) (.node 0x80 .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (leaR32Effect (π.pc code 12) 6 0 (.base 7 (.d32 0x7f1a))) (Reg.operands [.gpr 7] [])) #v[7]
    (cutBlock (π.pc code 13))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 11)

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR32R32Effect (π.pc code 8) 2 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 56) (.out (π.pc code 9) (cmpR32Imm32Effect (π.pc code 9) 6 7 0xffffc002) (EffectPart.reads (.flag .SF) [.gpr 7] []) (.flag .SF)) #v[7]
    (.letOp (n := 57) (.out (π.pc code 9) (cmpR32Imm32Effect (π.pc code 9) 6 7 0xffffc002) (EffectPart.reads (.flag .OF) [.gpr 7] []) (.flag .OF)) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (cmpR32Imm32Effect (π.pc code 9) 6 7 0xffffc002) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.pure (condOp 13)) #v[56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 5, RegMap.args [(7, 7), (20, 56), (21, 57)] 60⟩ ⟨.local 7, RegMap.args [(7, 7), (20, 56), (21, 57)] 60⟩))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 7)

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 6)

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 5)

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (leaR32Effect (π.pc code 3) 6 0 (.base 7 (.d32 0xffff8002))) (Reg.operands [.gpr 7] [])) #v[7]
    (cutBlock (π.pc code 4))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (leaR32Effect (π.pc code 1) 6 0 (.base 7 (.d32 0xffffc001))) (Reg.operands [.gpr 7] [])) #v[7]
    (cutBlock (π.pc code 2))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 0)

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node
    (b5 π) .nil .nil)) (.node (b2 π) (.node (b4 π) (.node (b8 π) .nil .nil) .nil) (.node
    (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"scalbnl", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40eaeb : Nat := 0
noncomputable abbrev block_0x40eaf7 : Nat := 1
noncomputable abbrev block_0x40eb0c : Nat := 2
noncomputable abbrev block_0x40eb20 : Nat := 3
noncomputable abbrev block_0x40eb24 : Nat := 4
noncomputable abbrev block_0x40eb26 : Nat := 5
noncomputable abbrev block_0x40eb3c : Nat := 6
noncomputable abbrev block_0x40eb46 : Nat := 7
noncomputable abbrev block_0x40eb5a : Nat := 8

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 9 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 9 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.scalbnl
