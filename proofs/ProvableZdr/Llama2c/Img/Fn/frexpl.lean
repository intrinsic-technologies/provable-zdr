/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.frexpl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x48, 0x83, 0xEC, 0x28, 0xDB, 0x6C, 0x24, 0x30, 0x48, 0x8B, 0x44, 0x24, 0x38, 0x89, 0xC2, 0xD9,
    0xC0, 0xDB, 0x7C, 0x24, 0x10, 0x66, 0x81, 0xE2, 0xFF, 0x7F, 0x74, 0x2A, 0xDD, 0xD8, 0x66, 0x81,
    0xFA, 0xFF, 0x7F, 0x74, 0x33, 0x0F, 0xB7, 0xD2, 0x66, 0x25, 0x00, 0x80, 0x81, 0xEA, 0xFE, 0x3F,
    0x00, 0x00, 0x66, 0x0D, 0xFE, 0x3F, 0x66, 0x89, 0x44, 0x24, 0x18, 0xDB, 0x6C, 0x24, 0x10, 0x89,
    0x17, 0x48, 0x83, 0xC4, 0x28, 0xC3, 0xD9, 0xEE, 0xD9, 0xC9, 0xDF, 0xE9, 0xDD, 0xD8, 0x7A, 0x0E,
    0x75, 0x0C, 0xC7, 0x07, 0x00, 0x00, 0x00, 0x00, 0xDB, 0x6C, 0x24, 0x30, 0xEB, 0xE3, 0xDB, 0x6C,
    0x24, 0x30, 0xD8, 0x0D, 0x2D, 0x4D, 0x00, 0x00, 0x48, 0x83, 0xEC, 0x10, 0x48, 0x89, 0x7C, 0x24,
    0x18, 0xDB, 0x3C, 0x24, 0xE8, 0x87, 0xFF, 0xFF, 0xFF, 0x48, 0x8B, 0x7C, 0x24, 0x18, 0x83, 0x2F,
    0x78, 0x58, 0x5A, 0xEB, 0xBC]
  instrs := [(0x0, 4), (0x4, 4), (0x1c, 2), (0x25, 3), (0x28, 4), (0x2c, 6), (0x32, 4), (0x36, 5),
    (0x3b, 4), (0x41, 4), (0x45, 1), (0x46, 2), (0x50, 2), (0x52, 6), (0x58, 4), (0x5e, 4),
    (0x79, 5), (0x7e, 3), (0x81, 1), (0x82, 1), (0x83, 2)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x4 (.node 0x25 (.node 0x36 (.node 0x5e .nil .nil) .nil)
    (.node 0x46 (.node 0x82 .nil .nil) .nil)) (.node 0x2c (.node 0x41 (.node 0x7e .nil .nil) .nil)
    (.node 0x52 .nil .nil))) (.node 0x1c (.node 0x28 (.node 0x3b (.node 0x79 .nil .nil) .nil)
    (.node 0x50 (.node 0x83 .nil .nil) .nil)) (.node 0x32 (.node 0x45 (.node 0x81 .nil .nil) .nil)
    (.node 0x58 .nil .nil))))
  firsts := (.node 0x0 (.node 0x2 (.node 0x9 (.node 0xe .nil .nil) .nil) (.node 0xc
    (.node 0x10 .nil .nil) .nil)) (.node 0x3 (.node 0xb (.node 0xf .nil .nil) .nil)
    (.node 0xd .nil .nil)))

noncomputable def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [1, 1] (.node [1] (.node [2, 3] (.node [1] .nil .nil) .nil) (.node [1]
    (.node [2, 1, 3, 3, 0] .nil .nil) .nil)) (.node [2, 2, 1, 2, 1, 1] (.node [1]
    (.node [1] .nil .nil) .nil) (.node [1] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x10 (.node 0x0 (.node 0x6c00807fc0f3ff (.node 0x0 .nil .nil) .nil) (.node 0x80080
    (.node 0x6c00807fc0f37a .nil .nil) .nil)) (.node 0x15 (.node 0x0 (.node 0x0 .nil .nil) .nil)
    (.node 0x80 .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 16) (movR64M64Effect (π.pc code 16) 7 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 16) (ForAllInputs (DataLoadPre (π.pc code 16) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 16) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 16) 7 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 17) (ForAllInputs (DataRmwPre (π.pc code 17) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 17) + BitVec.ofNat 64 3)) 4)) (subMImm8Effect (π.pc code 17) 3 32 (.base 7 .none) 0x78) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 58) (.out (π.pc code 18) (popR64Effect (π.pc code 18) 1 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 59) (.out (π.pc code 18) (popR64Effect (π.pc code 18) 1 0) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 18) (ForAllInputs (DataPopPre (π.pc code 18))) (popR64Effect (π.pc code 18) 1 0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 19) (popR64Effect (π.pc code 19) 1 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[59]
    (.letOp (n := 62) (.out (π.pc code 19) (popR64Effect (π.pc code 19) 1 2) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 19) (ForAllInputs (DataPopPre (π.pc code 19))) (popR64Effect (π.pc code 19) 1 2) (Reg.operands [.gpr 4] [])) #v[59]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 58), (1, 1), (2, 61), (3, 3), (4, 62), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 15)

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 14)

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 13) (ForAllInputs (DataStorePre (π.pc code 13) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 13) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 13) 6 (.base 7 .none) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.terminate (.br ⟨.local 7, RegMap.args [(7, 7)] 56⟩))

@[cfg_block] noncomputable def b5 (_π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.pure (condOp 5)) #v[19]
    (.terminate (.condBr (Fin.last 55) ⟨.local 8, RegMap.args (entryMap (live 5)) 56⟩ ⟨.local 6, RegMap.args (entryMap (live 5)) 56⟩))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 11)

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (addR64Imm8Effect (π.pc code 9) 4 0x28) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (addR64Imm8Effect (π.pc code 9) 4 0x28) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 10) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 10) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 10) (ForAllInputs (DataRetPre (π.pc code 10))) (retEffect) (Reg.operands [.gpr 4] [])) #v[55]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 3) (movzxR32R16Effect (π.pc code 3) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movzxR32R16Effect (π.pc code 3) 3 2 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 4) (andAxImm16Effect (π.pc code 4) 0x8000) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (andAxImm16Effect (π.pc code 4) 0x8000) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (subR32Imm32Effect (π.pc code 5) 6 2 0x3ffe) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 6) (orAxImm16Effect (π.pc code 6) 0x3ffe) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (orAxImm16Effect (π.pc code 6) 0x3ffe) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 7) (ForAllInputs (DataStorePre (π.pc code 7) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 7) + BitVec.ofNat 64 5)) 2)) (movM16R16Effect (π.pc code 7) 5 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[60, 4]
    (cutBlock (π.pc code 8)))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 2)

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (subR64Imm8Effect (π.pc code 0) 4 0x28) (Reg.operands [.gpr 4] [])) #v[4]
    (cutBlock (π.pc code 1))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node (b5 π) (.node
    (b9 π) .nil .nil) .nil)) (.node (b2 π) (.node (b4 π) (.node (b8 π) .nil .nil) .nil) (.node
    (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"frexpl", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40e9db : Nat := 0
noncomputable abbrev block_0x40e9f7 : Nat := 1
noncomputable abbrev block_0x40ea00 : Nat := 2
noncomputable abbrev block_0x40ea1c : Nat := 3
noncomputable abbrev block_0x40ea21 : Nat := 4
noncomputable abbrev block_0x40ea2b : Nat := 5
noncomputable abbrev block_0x40ea2d : Nat := 6
noncomputable abbrev block_0x40ea33 : Nat := 7
noncomputable abbrev block_0x40ea39 : Nat := 8
noncomputable abbrev block_0x40ea54 : Nat := 9

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 10 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 10 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.frexpl
