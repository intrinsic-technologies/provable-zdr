/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.copysignl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x8B, 0x54, 0x24, 0x10, 0x48, 0x8B, 0x44, 0x24, 0x08, 0x89, 0x54, 0x24, 0xF0, 0x48, 0x89, 0x44,
    0x24, 0xE8, 0x48, 0x89, 0xD0, 0x0F, 0xB7, 0x54, 0x24, 0x20, 0x66, 0x25, 0xFF, 0x7F, 0x66, 0x81,
    0xE2, 0x00, 0x80, 0x09, 0xD0, 0x66, 0x89, 0x44, 0x24, 0xF0, 0xDB, 0x6C, 0x24, 0xE8]
  instrs := [(0x0, 4), (0x4, 5), (0x9, 4), (0xd, 5), (0x12, 3), (0x15, 5), (0x1a, 4), (0x1e, 5),
    (0x23, 2), (0x25, 5), (0x2a, 4)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x4 (.node 0xd (.node 0x1e .nil .nil) .nil) (.node 0x15
    (.node 0x25 .nil .nil) .nil)) (.node 0x9 (.node 0x12 (.node 0x23 .nil .nil) .nil) (.node 0x1a
    (.node 0x2a .nil .nil) .nil)))
  firsts := (.node 0x0 .nil .nil)

noncomputable def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 1, 1, 2, 2, 2, 2, 2, 1, 1] .nil .nil)

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x10 .nil .nil)

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movR32M32LowEffect (π.pc code 0) 2 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataLoadPre (π.pc code 0) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 0) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 0) 2 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64M64Effect (π.pc code 1) 0 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataLoadPre (π.pc code 1) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 1) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 1) 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 2) (ForAllInputs (DataStorePre (π.pc code 2) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xf0)) s ((π.pc code 2) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 2) 2 (.sib 4 none 0 (.d8 0xf0))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 60) (.exec (π.pc code 3) (ForAllInputs (DataStorePre (π.pc code 3) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xe8)) s ((π.pc code 3) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 3) 0 (.sib 4 none 0 (.d8 0xe8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[57, 4]
    (.letOp (n := 61) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 0 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 5) (movzxR32M16Effect (π.pc code 5) 5 2 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 5) (ForAllInputs (DataLoadPre (π.pc code 5) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 5) + BitVec.ofNat 64 5)) 2)) (movzxR32M16Effect (π.pc code 5) 5 2 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.out (π.pc code 6) (andAxImm16Effect (π.pc code 6) 0x7fff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (andAxImm16Effect (π.pc code 6) 0x7fff) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 7) (andR16Imm16Effect (π.pc code 7) 5 2 0x8000) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (andR16Imm16Effect (π.pc code 7) 5 2 0x8000) (Reg.operands [.gpr 2] [])) #v[63]
    (.letOp (n := 69) (.out (π.pc code 8) (orR32R32Effect (π.pc code 8) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[65, 67]
    (.letOp (n := 70) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (orR32R32Effect (π.pc code 8) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[65, 67]
    (.letOp (n := 71) (.exec (π.pc code 9) (ForAllInputs (DataStorePre (π.pc code 9) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xf0)) s ((π.pc code 9) + BitVec.ofNat 64 5)) 2)) (movM16R16Effect (π.pc code 9) 5 0 (.sib 4 none 0 (.d8 0xf0))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[69, 4]
    (cutBlock (π.pc code 10))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) .nil .nil)

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"copysignl", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40e9ac : Nat := 0

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 1 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 1 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.copysignl
