/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Instructions.MovSeg.Triple
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsx
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Sar
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.Lift.Seg
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.mbrtowc

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x48, 0x83, 0xEC, 0x18, 0x49, 0x89, 0xF9, 0x48, 0x89, 0xD0, 0x48, 0x89, 0xCF, 0x48, 0x8D, 0x15,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xC9, 0x48, 0x0F, 0x44, 0xFA, 0x8B, 0x17, 0x48, 0x85, 0xF6,
    0x74, 0x5F, 0x48, 0x8D, 0x4C, 0x24, 0x0C, 0x4D, 0x85, 0xC9, 0x4C, 0x0F, 0x44, 0xC9, 0x48, 0x85,
    0xC0, 0x74, 0x45, 0x85, 0xD2, 0x0F, 0x85, 0x8E, 0x00, 0x00, 0x00, 0x0F, 0xB6, 0x16, 0x84, 0xD2,
    0x79, 0x62, 0x64, 0x48, 0x8B, 0x0C, 0x25, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x89, 0xA8, 0x00,
    0x00, 0x00, 0x48, 0x83, 0x39, 0x00, 0x74, 0x58, 0x81, 0xEA, 0xC2, 0x00, 0x00, 0x00, 0x83, 0xFA,
    0x32, 0x77, 0x24, 0x48, 0x8D, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x49, 0x89, 0xC0, 0x8B, 0x14, 0x91,
    0x49, 0x83, 0xE8, 0x01, 0x75, 0x4D, 0x89, 0x17, 0x48, 0xC7, 0xC0, 0xFE, 0xFF, 0xFF, 0xFF, 0xEB,
    0x1E, 0x31, 0xC0, 0x85, 0xD2, 0x74, 0x18, 0xC7, 0x07, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0xC7, 0x00, 0x54, 0x00, 0x00, 0x00, 0x48, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF, 0x48,
    0x83, 0xC4, 0x18, 0xC3, 0x31, 0xC0, 0x85, 0xD2, 0x41, 0x89, 0x11, 0x0F, 0x95, 0xC0, 0xEB, 0xEF,
    0x0F, 0xBE, 0xD2, 0xB8, 0x01, 0x00, 0x00, 0x00, 0x81, 0xE2, 0xFF, 0xDF, 0x00, 0x00, 0x41, 0x89,
    0x11, 0xEB, 0xDC, 0x48, 0x83, 0xC6, 0x01, 0xEB, 0x03, 0x49, 0x89, 0xC0, 0x0F, 0xB6, 0x0E, 0x41,
    0x89, 0xD2, 0x41, 0xC1, 0xFA, 0x1A, 0xC0, 0xE9, 0x03, 0x0F, 0xB6, 0xC9, 0x41, 0x01, 0xCA, 0x83,
    0xE9, 0x10, 0x44, 0x09, 0xD1, 0x83, 0xF9, 0x07, 0x77, 0x9D, 0x0F, 0xB6, 0x0E, 0xC1, 0xE2, 0x06,
    0x48, 0x83, 0xC6, 0x01, 0x49, 0x83, 0xE8, 0x01, 0x83, 0xC1, 0x80, 0x09, 0xCA, 0x79, 0x19, 0x4D,
    0x85, 0xC0, 0x0F, 0x84, 0x6E, 0xFF, 0xFF, 0xFF, 0x0F, 0xB6, 0x0E, 0x83, 0xC1, 0x80, 0x83, 0xF9,
    0x3F, 0x76, 0xD7, 0xE9, 0x6F, 0xFF, 0xFF, 0xFF, 0xC7, 0x07, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x29,
    0xC0, 0x41, 0x89, 0x11, 0xE9, 0x76, 0xFF, 0xFF, 0xFF]
  instrs := [(0x0, 4), (0x4, 3), (0x7, 3), (0xa, 3), (0xd, 7), (0x14, 3), (0x17, 4), (0x1b, 2),
    (0x1d, 3), (0x20, 2), (0x22, 5), (0x27, 3), (0x2a, 4), (0x2e, 3), (0x31, 2), (0x33, 2),
    (0x35, 6), (0x3b, 3), (0x3e, 2), (0x40, 2), (0x42, 9), (0x4b, 7), (0x52, 4), (0x56, 2),
    (0x58, 6), (0x5e, 3), (0x61, 2), (0x63, 7), (0x6a, 3), (0x6d, 3), (0x70, 4), (0x74, 2),
    (0x76, 2), (0x78, 7), (0x7f, 2), (0x81, 2), (0x83, 2), (0x85, 2), (0x87, 6), (0x8d, 5),
    (0x92, 6), (0x98, 7), (0x9f, 4), (0xa3, 1), (0xa4, 2), (0xa6, 2), (0xa8, 3), (0xab, 3),
    (0xae, 2), (0xb0, 3), (0xb3, 5), (0xb8, 6), (0xbe, 3), (0xc1, 2), (0xc3, 4), (0xc7, 2),
    (0xc9, 3), (0xcc, 3), (0xcf, 3), (0xd2, 4), (0xd6, 3), (0xd9, 3), (0xdc, 3), (0xdf, 3),
    (0xe2, 3), (0xe5, 3), (0xe8, 2), (0xea, 3), (0xed, 3), (0xf0, 4), (0xf4, 4), (0xf8, 3),
    (0xfb, 2), (0xfd, 2), (0xff, 3), (0x102, 6), (0x108, 3), (0x10b, 3), (0x10e, 3), (0x111, 2),
    (0x113, 5), (0x118, 6), (0x11e, 3), (0x121, 3), (0x124, 5)]
  relocs := [⟨0x10, .pc32, "internal_state.0", (-4)⟩, ⟨0x66, .pc32, "__fsmu8", (-4)⟩,
    ⟨0x8e, .plt32, "__errno_location", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x4 (.node 0xa (.node 0x1b (.node 0x33 (.node 0x74
    (.node 0xdf .nil .nil) .nil) (.node 0xab (.node 0x111 .nil .nil) .nil)) (.node 0x56
    (.node 0x8d (.node 0xf8 .nil .nil) .nil) (.node 0xc7 .nil .nil))) (.node 0x27 (.node 0x40
    (.node 0x81 (.node 0xea .nil .nil) .nil) (.node 0xb8 (.node 0x121 .nil .nil) .nil))
    (.node 0x63 (.node 0xa3 (.node 0x102 .nil .nil) .nil) (.node 0xd2 .nil .nil)))) (.node 0x14
    (.node 0x20 (.node 0x3b (.node 0x78 (.node 0xe5 .nil .nil) .nil) (.node 0xb0
    (.node 0x118 .nil .nil) .nil)) (.node 0x5e (.node 0x98 (.node 0xfd .nil .nil) .nil)
    (.node 0xcc .nil .nil))) (.node 0x2e (.node 0x4b (.node 0x85 (.node 0xf0 .nil .nil) .nil)
    (.node 0xc1 .nil .nil)) (.node 0x6d (.node 0xa6 (.node 0x10b .nil .nil) .nil)
    (.node 0xd9 .nil .nil))))) (.node 0x7 (.node 0xd (.node 0x1d (.node 0x35 (.node 0x76
    (.node 0xe2 .nil .nil) .nil) (.node 0xae (.node 0x113 .nil .nil) .nil)) (.node 0x58
    (.node 0x92 (.node 0xfb .nil .nil) .nil) (.node 0xc9 .nil .nil))) (.node 0x2a (.node 0x42
    (.node 0x83 (.node 0xed .nil .nil) .nil) (.node 0xbe (.node 0x124 .nil .nil) .nil))
    (.node 0x6a (.node 0xa4 (.node 0x108 .nil .nil) .nil) (.node 0xd6 .nil .nil)))) (.node 0x17
    (.node 0x22 (.node 0x3e (.node 0x7f (.node 0xe8 .nil .nil) .nil) (.node 0xb3
    (.node 0x11e .nil .nil) .nil)) (.node 0x61 (.node 0x9f (.node 0xff .nil .nil) .nil)
    (.node 0xcf .nil .nil))) (.node 0x31 (.node 0x52 (.node 0x87 (.node 0xf4 .nil .nil) .nil)
    (.node 0xc3 .nil .nil)) (.node 0x70 (.node 0xa8 (.node 0x10e .nil .nil) .nil)
    (.node 0xdc .nil .nil))))))
  firsts := (.node 0x0 (.node 0xa (.node 0x11 (.node 0x20 (.node 0x36 .nil .nil) .nil) (.node 0x28
    (.node 0x4a .nil .nil) .nil)) (.node 0x18 (.node 0x23 (.node 0x39 .nil .nil) .nil) (.node 0x2c
    (.node 0x50 .nil .nil) .nil))) (.node 0xf (.node 0x14 (.node 0x21 (.node 0x38 .nil .nil) .nil)
    (.node 0x2a (.node 0x4c .nil .nil) .nil)) (.node 0x1b (.node 0x26 (.node 0x43 .nil .nil) .nil)
    (.node 0x31 (.node 0x51 .nil .nil) .nil))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0fbff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (.node [2, 2, 2, 2, 1] (.node [2, 2, 1] (.node [1]
    (.node [2, 0] .nil .nil) .nil) (.node [1, 2] (.node [2, 1] .nil .nil) .nil)) (.node [2, 3, 1]
    (.node [2, 2, 1] (.node [2, 2, 2, 2, 2, 2, 2, 2, 3, 1] .nil .nil) .nil) (.node [2, 2, 1, 2, 0]
    (.node [0] .nil .nil) .nil))) (.node [2, 1] (.node [2, 2, 2, 1] (.node [2, 0]
    (.node [2] .nil .nil) .nil) (.node [2, 3] (.node [2, 2, 3, 1] .nil .nil) .nil))
    (.node [2, 2, 2, 3, 1] (.node [1, 3] (.node [2, 2, 2, 2, 2, 3, 1] .nil .nil) .nil)
    (.node [2, 2, 2, 1, 0] (.node [1, 2, 1, 0] .nil .nil) .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fdfe (.node 0x6dff81ffc0fffd (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc0fbfe
    (.node 0x6dff81ffc0fbfd .nil .nil) .nil) (.node 0x6dff81ffc0fbff
    (.node 0x6dff81ffc0ffff .nil .nil) .nil)) (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fffe
    (.node 0x6dff81ffc0fbfd .nil .nil) .nil) (.node 0x6dff81ffc0fbfe
    (.node 0x6dff81ffc0ffff .nil .nil) .nil))) (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fffd
    (.node 0x6dff81ffc0fbfe (.node 0x6dff81ffc0fafd .nil .nil) .nil) (.node 0x6dff81ffc0fbff
    (.node 0x6dff81ffc0fffd .nil .nil) .nil)) (.node 0x6dff81ffc0fafd (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0fffd .nil .nil) .nil) (.node 0x6dff81ffc0fbfe
    (.node 0x6dff81ffc0fbff .nil .nil) .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 81) (ForAllInputs (DataStorePre (π.pc code 81) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 81) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 81) 6 (.base 7 .none) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 56) (.out (π.pc code 82) (subR64R64Effect (π.pc code 82) 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 8] []) (.reg (.gpr 0))) #v[0, 8]
    (.letOp (n := 57) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (subR64R64Effect (π.pc code 82) 0 8) (Reg.operands [.gpr 0, .gpr 8] [])) #v[0, 8]
    (.letOp (n := 58) (.exec (π.pc code 83) (ForAllInputs (DataStorePre (π.pc code 83) (fun s => AddrMode.addr (.base 9 .none) s ((π.pc code 83) + BitVec.ofNat 64 3)) 4)) (movM32R32Effect (π.pc code 83) 2 (.base 9 .none)) (Reg.operands [.gpr 2, .gpr 9] [])) #v[2, 9]
    (.terminate (.br ⟨.local 12, RegMap.args [(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b21 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 10, RegMap.args (entryMap (live 21)) 55⟩)

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 76) (movzxR32M8Effect (π.pc code 76) 3 1 (.base 6 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 76) (ForAllInputs (DataLoadPre (π.pc code 76) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 76) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 76) 3 1 (.base 6 .none)) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 77) (addR32Imm8Effect (π.pc code 77) 3 1 0x80) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (addR32Imm8Effect (π.pc code 77) 3 1 0x80) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 78) (cmpR32Imm8Effect (π.pc code 78) 3 1 0x3f) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[57]
    (.letOp (n := 60) (.out (π.pc code 78) (cmpR32Imm8Effect (π.pc code 78) 3 1 0x3f) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (cmpR32Imm8Effect (π.pc code 78) 3 1 0x3f) (Reg.operands [.gpr 1] [])) #v[57]
    (.letOp (n := 62) (.pure (condOp 6)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 18, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 21, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 74) (testR64R64Effect (π.pc code 74) 8 8) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 8] []) (.flag .ZF)) #v[8, 8]
    (.letOp (n := 56) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (testR64R64Effect (π.pc code 74) 8 8) (Reg.operands [.gpr 8, .gpr 8] [])) #v[8, 8]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 67) (movzxR32M8Effect (π.pc code 67) 3 1 (.base 6 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 67) (ForAllInputs (DataLoadPre (π.pc code 67) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 67) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 67) 3 1 (.base 6 .none)) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 68) (shlR32Effect (π.pc code 68) 3 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 68) (fun s => s.RIP = (π.pc code 68)) (shlR32Effect (π.pc code 68) 3 2 6) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 69) (addR64Imm8Effect (π.pc code 69) 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (addR64Imm8Effect (π.pc code 69) 6 0x1) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 61) (.out (π.pc code 70) (subR64Imm8Effect (π.pc code 70) 8 0x1) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[8]
    (.letOp (n := 62) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (subR64Imm8Effect (π.pc code 70) 8 0x1) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 63) (.out (π.pc code 71) (addR32Imm8Effect (π.pc code 71) 3 1 0x80) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 71) (fun s => s.RIP = (π.pc code 71)) (addR32Imm8Effect (π.pc code 71) 3 1 0x80) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 72) (orR32R32Effect (π.pc code 72) 2 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1] []) (.reg (.gpr 2))) #v[57, 63]
    (.letOp (n := 66) (.out (π.pc code 72) (orR32R32Effect (π.pc code 72) 2 2 1) (EffectPart.reads (.flag .SF) [.gpr 2, .gpr 1] []) (.flag .SF)) #v[57, 63]
    (.letOp (n := 67) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (orR32R32Effect (π.pc code 72) 2 2 1) (Reg.operands [.gpr 2, .gpr 1] [])) #v[57, 63]
    (.letOp (n := 68) (.pure (condOp 9)) #v[66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 22, RegMap.args [(0, 0), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 19, RegMap.args [(0, 0), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 57) (movzxR32M8Effect (π.pc code 57) 3 1 (.base 6 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 57) (ForAllInputs (DataLoadPre (π.pc code 57) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 57) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 57) 3 1 (.base 6 .none)) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 58) (movR32R32Effect (π.pc code 58) 3 10 2) (EffectPart.reads (.reg (.gpr 10)) [.gpr 2] []) (.reg (.gpr 10))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 58) (fun s => s.RIP = (π.pc code 58)) (movR32R32Effect (π.pc code 58) 3 10 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 59) (sarR32Effect (π.pc code 59) 4 10 26) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 10))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (sarR32Effect (π.pc code 59) 4 10 26) (Reg.operands [.gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 60) (shrR8Effect (π.pc code 60) 3 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (shrR8Effect (π.pc code 60) 3 1 3) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 61) (movzxR32R8Effect (π.pc code 61) 3 1 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (movzxR32R8Effect (π.pc code 61) 3 1 1) (Reg.operands [.gpr 1] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 62) (addR32R32Effect (π.pc code 62) 3 10 1) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10, .gpr 1] []) (.reg (.gpr 10))) #v[59, 63]
    (.letOp (n := 66) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (addR32R32Effect (π.pc code 62) 3 10 1) (Reg.operands [.gpr 10, .gpr 1] [])) #v[59, 63]
    (.letOp (n := 67) (.out (π.pc code 63) (subR32Imm8Effect (π.pc code 63) 3 1 0x10) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (subR32Imm8Effect (π.pc code 63) 3 1 0x10) (Reg.operands [.gpr 1] [])) #v[63]
    (.letOp (n := 69) (.out (π.pc code 64) (orR32R32Effect (π.pc code 64) 3 1 10) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 10] []) (.reg (.gpr 1))) #v[67, 65]
    (.letOp (n := 70) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (orR32R32Effect (π.pc code 64) 3 1 10) (Reg.operands [.gpr 1, .gpr 10] [])) #v[67, 65]
    (.letOp (n := 71) (.out (π.pc code 65) (cmpR32Imm8Effect (π.pc code 65) 3 1 0x7) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[69]
    (.letOp (n := 72) (.out (π.pc code 65) (cmpR32Imm8Effect (π.pc code 65) 3 1 0x7) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[69]
    (.letOp (n := 73) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (cmpR32Imm8Effect (π.pc code 65) 3 1 0x7) (Reg.operands [.gpr 1] [])) #v[69]
    (.letOp (n := 74) (.pure (condOp 7)) #v[71, 72]
    (.terminate (.condBr (Fin.last 74) ⟨.local 10, RegMap.args [(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 71), (19, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩ ⟨.local 18, RegMap.args [(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 71), (19, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩)))))))))))))))))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 56) (movR64R64Effect (π.pc code 56) 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (movR64R64Effect (π.pc code 56) 8 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 17, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 54) (addR64Imm8Effect (π.pc code 54) 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (addR64Imm8Effect (π.pc code 54) 6 0x1) (Reg.operands [.gpr 6] [])) #v[6]
    (.terminate (.br ⟨.local 17, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 49) (movsxR32R8Effect (π.pc code 49) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (movsxR32R8Effect (π.pc code 49) 3 2 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 50) (movR32Imm32Effect (π.pc code 50) 5 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (movR32Imm32Effect (π.pc code 50) 5 0 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 51) (andR32Imm32Effect (π.pc code 51) 6 2 0xdfff) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (andR32Imm32Effect (π.pc code 51) 6 2 0xdfff) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 52) (ForAllInputs (DataStorePre (π.pc code 52) (fun s => AddrMode.addr (.base 9 .none) s ((π.pc code 52) + BitVec.ofNat 64 3)) 4)) (movM32R32Effect (π.pc code 52) 2 (.base 9 .none)) (Reg.operands [.gpr 2, .gpr 9] [])) #v[59, 9]
    (.terminate (.br ⟨.local 12, RegMap.args [(0, 57), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 44) (xorR32R32Effect (π.pc code 44) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (xorR32R32Effect (π.pc code 44) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 45) (testR32R32Effect (π.pc code 45) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 58) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (testR32R32Effect (π.pc code 45) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 59) (.exec (π.pc code 46) (ForAllInputs (DataStorePre (π.pc code 46) (fun s => AddrMode.addr (.base 9 .none) s ((π.pc code 46) + BitVec.ofNat 64 3)) 4)) (movM32R32Effect (π.pc code 46) 2 (.base 9 .none)) (Reg.operands [.gpr 2, .gpr 9] [])) #v[2, 9]
    (.letOp (n := 60) (.out (π.pc code 47) (atFlags (condHolds 5) (setccR8Effect (π.pc code 47) 3 0)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 0))) #v[55, 57]
    (.letOp (n := 61) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (atFlags (condHolds 5) (setccR8Effect (π.pc code 47) 3 0)) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[55, 57]
    (.terminate (.br ⟨.local 12, RegMap.args [(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 42) (addR64Imm8Effect (π.pc code 42) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (addR64Imm8Effect (π.pc code 42) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 43) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 43) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 43) (ForAllInputs (DataRetPre (π.pc code 43))) (retEffect) (Reg.operands [.gpr 4] [])) #v[55]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 40) (ForAllInputs (DataStorePre (π.pc code 40) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 40) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 40) 6 (.base 0 .none) 0x54) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 56) (.out (π.pc code 41) (movR64Imm32Effect (π.pc code 41) 0 0xffffffff) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (movR64Imm32Effect (π.pc code 41) 0 0xffffffff) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 12, RegMap.args [(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 38) (ForAllInputs (DataStorePre (π.pc code 38) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 38) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 38) 6 (.base 7 .none) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 56) (.out (π.pc code 39) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 40)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 39) (ForAllInputs (DataPushPre (π.pc code 39))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 40)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.const ⟨64, π.pc code 40⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ { target := .local 11, kept := #v[], arity := rfl, guard := some (Fin.last 58) })))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 35) (xorR32R32Effect (π.pc code 35) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (xorR32R32Effect (π.pc code 35) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 36) (testR32R32Effect (π.pc code 36) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 58) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (testR32R32Effect (π.pc code 36) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 12, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 10, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 33) (movR64Imm32Effect (π.pc code 33) 0 0xfffffffe) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movR64Imm32Effect (π.pc code 33) 0 0xfffffffe) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 12, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 32) (ForAllInputs (DataStorePre (π.pc code 32) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 32) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 32) 2 (.base 7 .none)) (Reg.operands [.gpr 2, .gpr 7] [])) #v[2, 7]
    (.terminate (.br ⟨.local 8, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (leaR64Effect (π.pc code 27) 1 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (leaR64Effect (π.pc code 27) 1 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 28) (movR64R64Effect (π.pc code 28) 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (movR64R64Effect (π.pc code 28) 8 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 29) (movR32M32LowEffect (π.pc code 29) 2 (.sib 1 (some 2) 2 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1, .gpr 2] []) (.reg (.gpr 2))) #v[55, 2]
    (.letOp (n := 60) (.exec (π.pc code 29) (ForAllInputs (DataLoadPre (π.pc code 29) (fun s => AddrMode.addr (.sib 1 (some 2) 2 .none) s ((π.pc code 29) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 29) 2 (.sib 1 (some 2) 2 .none)) (Reg.operands [.gpr 1, .gpr 2] [])) #v[55, 2]
    (.letOp (n := 61) (.out (π.pc code 30) (subR64Imm8Effect (π.pc code 30) 8 0x1) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[57]
    (.letOp (n := 62) (.out (π.pc code 30) (subR64Imm8Effect (π.pc code 30) 8 0x1) (EffectPart.reads (.flag .ZF) [.gpr 8] []) (.flag .ZF)) #v[57]
    (.letOp (n := 63) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (subR64Imm8Effect (π.pc code 30) 8 0x1) (Reg.operands [.gpr 8] [])) #v[57]
    (.letOp (n := 64) (.pure (condOp 5)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 15, RegMap.args [(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 24) (subR32Imm32Effect (π.pc code 24) 6 2 0xc2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (subR32Imm32Effect (π.pc code 24) 6 2 0xc2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 25) (cmpR32Imm8Effect (π.pc code 25) 3 2 0x32) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 25) (cmpR32Imm8Effect (π.pc code 25) 3 2 0x32) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (cmpR32Imm8Effect (π.pc code 25) 3 2 0x32) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (movR64SegM64Effect (π.pc code 20) 9 .fs 1 (.abs none 0 0x0)) (EffectPart.reads (.reg (.gpr 1)) [.fsBase] []) (.reg (.gpr 1))) #v[53]
    (.letOp (n := 56) (.exec (π.pc code 20) (ForAllInputs (DataLoadPre (π.pc code 20) (fun s => segBase (SegReg.read .fs s) + AddrMode.addr (.abs none 0 0x0) s ((π.pc code 20) + BitVec.ofNat 64 9)) 8)) (movR64SegM64Effect (π.pc code 20) 9 .fs 1 (.abs none 0 0x0)) (Reg.operands [.fsBase] [])) #v[53]
    (.letOp (n := 57) (.out (π.pc code 21) (movR64M64Effect (π.pc code 21) 1 (.base 1 (.d32 0xa8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 21) (ForAllInputs (DataLoadPre (π.pc code 21) (fun s => AddrMode.addr (.base 1 (.d32 0xa8)) s ((π.pc code 21) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 21) 1 (.base 1 (.d32 0xa8))) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 22) (cmpMImm8Effect (π.pc code 22) 4 64 (.base 1 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 22) (ForAllInputs (DataLoadPre (π.pc code 22) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 22) + BitVec.ofNat 64 4)) 8)) (cmpMImm8Effect (π.pc code 22) 4 64 (.base 1 .none) 0x0) (Reg.operands [.gpr 1] [])) #v[57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 14, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (movzxR32M8Effect (π.pc code 17) 3 2 (.base 6 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 17) (ForAllInputs (DataLoadPre (π.pc code 17) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 17) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 17) 3 2 (.base 6 .none)) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 18) (testR8R8Effect (π.pc code 18) 2 2 2) (EffectPart.reads (.flag .SF) [.gpr 2, .gpr 2] []) (.flag .SF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (testR8R8Effect (π.pc code 18) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 9)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 15) (testR32R32Effect (π.pc code 15) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 56) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (testR32R32Effect (π.pc code 15) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (leaR64Effect (π.pc code 10) 1 (.sib 4 none 0 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (leaR64Effect (π.pc code 10) 1 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 11) (testR64R64Effect (π.pc code 11) 9 9) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 9] []) (.flag .ZF)) #v[9, 9]
    (.letOp (n := 58) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (testR64R64Effect (π.pc code 11) 9 9) (Reg.operands [.gpr 9, .gpr 9] [])) #v[9, 9]
    (.letOp (n := 59) (.out (π.pc code 12) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 12) 4 9 1)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 9))) #v[9, 55, 57]
    (.letOp (n := 60) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 12) 4 9 1)) (Reg.operands [.gpr 9, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[9, 55, 57]
    (.letOp (n := 61) (.out (π.pc code 13) (testR64R64Effect (π.pc code 13) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 62) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (testR64R64Effect (π.pc code 13) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 8, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (subR64Imm8Effect (π.pc code 0) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (subR64Imm8Effect (π.pc code 0) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 9 7) (EffectPart.reads (.reg (.gpr 9)) [.gpr 7] []) (.reg (.gpr 9))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 9 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 61) (.out (π.pc code 3) (movR64R64Effect (π.pc code 3) 7 1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 1] []) (.reg (.gpr 7))) #v[1]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR64R64Effect (π.pc code 3) 7 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 63) (.out (π.pc code 4) (leaR64Effect (π.pc code 4) 2 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (leaR64Effect (π.pc code 4) 2 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 5) (testR64R64Effect (π.pc code 5) 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[1, 1]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (testR64R64Effect (π.pc code 5) 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.letOp (n := 67) (.out (π.pc code 6) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 6) 4 7 2)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 7))) #v[61, 63, 65]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 6) 4 7 2)) (Reg.operands [.gpr 7, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[61, 63, 65]
    (.letOp (n := 69) (.out (π.pc code 7) (movR32M32LowEffect (π.pc code 7) 2 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataLoadPre (π.pc code 7) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 7) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 7) 2 (.base 7 .none)) (Reg.operands [.gpr 7] [])) #v[67]
    (.letOp (n := 71) (.out (π.pc code 8) (testR64R64Effect (π.pc code 8) 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (testR64R64Effect (π.pc code 8) 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.letOp (n := 73) (.pure (condOp 4)) #v[71]
    (.terminate (.condBr (Fin.last 73) ⟨.local 9, RegMap.args [(0, 59), (1, 1), (2, 69), (3, 3), (4, 55), (5, 5), (6, 6), (7, 67), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ ⟨.local 1, RegMap.args [(0, 59), (1, 1), (2, 69), (3, 3), (4, 55), (5, 5), (6, 6), (7, 67), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) .nil .nil) .nil) (.node
    (b11 π) (.node (b19 π) .nil .nil) .nil)) (.node (b5 π) (.node (b9 π) (.node
    (b17 π) .nil .nil) .nil) (.node (b13 π) (.node (b21 π) .nil .nil) .nil))) (.node (b2 π) (.node
    (b4 π) (.node (b8 π) (.node (b16 π) .nil .nil) .nil) (.node (b12 π) (.node
    (b20 π) .nil .nil) .nil)) (.node (b6 π) (.node (b10 π) (.node (b18 π) .nil .nil) .nil) (.node
    (b14 π) (.node (b22 π) .nil .nil) .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"mbrtowc", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x41187d : Nat := 0
noncomputable abbrev block_0x41189f : Nat := 1
noncomputable abbrev block_0x4118b0 : Nat := 2
noncomputable abbrev block_0x4118b8 : Nat := 3
noncomputable abbrev block_0x4118bf : Nat := 4
noncomputable abbrev block_0x4118d5 : Nat := 5
noncomputable abbrev block_0x4118e0 : Nat := 6
noncomputable abbrev block_0x4118f3 : Nat := 7
noncomputable abbrev block_0x4118f5 : Nat := 8
noncomputable abbrev block_0x4118fe : Nat := 9
noncomputable abbrev block_0x411904 : Nat := 10
noncomputable abbrev block_0x41190f : Nat := 11
noncomputable abbrev block_0x41191c : Nat := 12
noncomputable abbrev block_0x411921 : Nat := 13
noncomputable abbrev block_0x41192d : Nat := 14
noncomputable abbrev block_0x411940 : Nat := 15
noncomputable abbrev block_0x411946 : Nat := 16
noncomputable abbrev block_0x411949 : Nat := 17
noncomputable abbrev block_0x411967 : Nat := 18
noncomputable abbrev block_0x41197c : Nat := 19
noncomputable abbrev block_0x411985 : Nat := 20
noncomputable abbrev block_0x411990 : Nat := 21
noncomputable abbrev block_0x411995 : Nat := 22

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 23 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 23 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.mbrtowc
