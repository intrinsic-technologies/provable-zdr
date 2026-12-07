/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Andps
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cvttss2si
import X86Proofs.Lift.Generated.Footprints.Cwd
import X86Proofs.Lift.Generated.Footprints.Divss
import X86Proofs.Lift.Generated.Footprints.Idiv
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Maxss
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movaps
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.quantize

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x57, 0x89, 0xD0, 0x41, 0x56, 0x99, 0x41, 0x55, 0x49, 0x89, 0xF5, 0x41, 0x54, 0x55, 0x53,
    0x48, 0x83, 0xEC, 0x18, 0x8B, 0x0D, 0x00, 0x00, 0x00, 0x00, 0xF7, 0xF9, 0x8D, 0x70, 0xFF, 0x89,
    0x44, 0x24, 0x0C, 0x48, 0x89, 0x34, 0x24, 0x85, 0xC0, 0x0F, 0x8E, 0x0C, 0x01, 0x00, 0x00, 0x45,
    0x31, 0xE4, 0x49, 0x89, 0xFE, 0x44, 0x89, 0xE5, 0x4E, 0x8D, 0x0C, 0xA5, 0x00, 0x00, 0x00, 0x00,
    0x85, 0xC9, 0x0F, 0x8E, 0xBD, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x89, 0xCA, 0x4C, 0x63, 0xC1, 0x66, 0x0F, 0xEF, 0xC9, 0x41, 0x0F, 0xAF, 0xD4, 0x48, 0x63, 0xD2,
    0x49, 0x8D, 0x44, 0x95, 0x00, 0x4C, 0x01, 0xC2, 0x49, 0x8D, 0x54, 0x95, 0x00, 0x0F, 0x1F, 0x00,
    0xF3, 0x0F, 0x10, 0x00, 0x0F, 0x54, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xC0, 0x04, 0xF3,
    0x0F, 0x5F, 0xC1, 0x0F, 0x28, 0xC8, 0x48, 0x39, 0xC2, 0x75, 0xE5, 0x49, 0x8B, 0x46, 0x08, 0xF3,
    0x0F, 0x5E, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x45, 0x31, 0xFF, 0xF3, 0x0F, 0x11, 0x4C, 0x24, 0x08,
    0xF3, 0x42, 0x0F, 0x11, 0x0C, 0x08, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x0F, 0xAF, 0xCD, 0x42, 0x8D, 0x1C, 0x39, 0x41, 0x83, 0xC7, 0x01, 0x48, 0x63, 0xDB, 0xF3, 0x41,
    0x0F, 0x10, 0x44, 0x9D, 0x00, 0xF3, 0x0F, 0x5E, 0x44, 0x24, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x49, 0x8B, 0x06, 0xF3, 0x0F, 0x2C, 0xD0, 0x88, 0x14, 0x18, 0x8B, 0x0D, 0x00, 0x00, 0x00, 0x00,
    0x44, 0x39, 0xF9, 0x7F, 0xCB, 0x48, 0x8B, 0x04, 0x24, 0x49, 0x39, 0xC4, 0x74, 0x4D, 0x49, 0x83,
    0xC4, 0x01, 0x44, 0x89, 0xE5, 0x4E, 0x8D, 0x0C, 0xA5, 0x00, 0x00, 0x00, 0x00, 0x85, 0xC9, 0x0F,
    0x8F, 0x4B, 0xFF, 0xFF, 0xFF, 0x49, 0x8B, 0x4E, 0x08, 0x48, 0x8B, 0x04, 0x24, 0x41, 0x8D, 0x54,
    0x24, 0x01, 0x42, 0xC7, 0x04, 0xA1, 0x00, 0x00, 0x00, 0x00, 0x49, 0x39, 0xC4, 0x74, 0x1C, 0x89,
    0xD0, 0x48, 0xC1, 0xE0, 0x02, 0x8B, 0x7C, 0x24, 0x0C, 0x83, 0xC2, 0x01, 0xC7, 0x04, 0x01, 0x00,
    0x00, 0x00, 0x00, 0x48, 0x83, 0xC0, 0x04, 0x39, 0xFA, 0x7C, 0xEA, 0x48, 0x83, 0xC4, 0x18, 0x5B,
    0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F, 0xC3]
  instrs := [(0x0, 2), (0x2, 2), (0x4, 2), (0x6, 1), (0x7, 2), (0x9, 3), (0xc, 2), (0xe, 1),
    (0xf, 1), (0x10, 4), (0x14, 6), (0x1a, 2), (0x1c, 3), (0x1f, 4), (0x23, 4), (0x27, 2),
    (0x29, 6), (0x2f, 3), (0x32, 3), (0x35, 3), (0x38, 8), (0x40, 2), (0x42, 6), (0x48, 8),
    (0x50, 2), (0x52, 3), (0x55, 4), (0x59, 4), (0x5d, 3), (0x60, 5), (0x65, 3), (0x68, 5),
    (0x6d, 3), (0x70, 4), (0x74, 7), (0x7b, 4), (0x7f, 4), (0x83, 3), (0x86, 3), (0x89, 2),
    (0x8b, 4), (0x8f, 8), (0x97, 3), (0x9a, 6), (0xa0, 6), (0xa6, 10), (0xb0, 3), (0xb3, 4),
    (0xb7, 4), (0xbb, 3), (0xbe, 7), (0xc5, 6), (0xcb, 5), (0xd0, 3), (0xd3, 4), (0xd7, 3),
    (0xda, 6), (0xe0, 3), (0xe3, 2), (0xe5, 4), (0xe9, 3), (0xec, 2), (0xee, 4), (0xf2, 3),
    (0xf5, 8), (0xfd, 2), (0xff, 6), (0x105, 4), (0x109, 4), (0x10d, 5), (0x112, 8), (0x11a, 3),
    (0x11d, 2), (0x11f, 2), (0x121, 4), (0x125, 4), (0x129, 3), (0x12c, 7), (0x133, 4), (0x137, 2),
    (0x139, 2), (0x13b, 4), (0x13f, 1), (0x140, 1), (0x141, 2), (0x143, 2), (0x145, 2), (0x147, 2),
    (0x149, 1)]
  relocs := [⟨0x16, .pc32, "GS", (-4)⟩, ⟨0x77, .pc32, ".rodata", 1164⟩,
    ⟨0x93, .pc32, ".rodata", 1852⟩, ⟨0xcc, .plt32, "roundf", (-4)⟩, ⟨0xdc, .pc32, "GS", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x6 (.node 0xe (.node 0x27 (.node 0x68
    (.node 0xf2 .nil .nil) .nil) (.node 0xb3 (.node 0x137 .nil .nil) .nil)) (.node 0x48
    (.node 0x89 (.node 0x11a .nil .nil) .nil) (.node 0xd7 (.node 0x147 .nil .nil) .nil)))
    (.node 0x1a (.node 0x35 (.node 0x7b (.node 0x105 .nil .nil) .nil) (.node 0xc5
    (.node 0x140 .nil .nil) .nil)) (.node 0x59 (.node 0x9a (.node 0x125 .nil .nil) .nil)
    (.node 0xe5 .nil .nil)))) (.node 0x9 (.node 0x10 (.node 0x2f (.node 0x70
    (.node 0xfd .nil .nil) .nil) (.node 0xbb (.node 0x13b .nil .nil) .nil)) (.node 0x52
    (.node 0x8f (.node 0x11f .nil .nil) .nil) (.node 0xe0 .nil .nil))) (.node 0x1f (.node 0x40
    (.node 0x83 (.node 0x10d .nil .nil) .nil) (.node 0xd0 (.node 0x143 .nil .nil) .nil))
    (.node 0x60 (.node 0xa6 (.node 0x12c .nil .nil) .nil) (.node 0xec .nil .nil))))) (.node 0x4
    (.node 0x7 (.node 0xf (.node 0x29 (.node 0x6d (.node 0xf5 .nil .nil) .nil) (.node 0xb7
    (.node 0x139 .nil .nil) .nil)) (.node 0x50 (.node 0x8b (.node 0x11d .nil .nil) .nil)
    (.node 0xda (.node 0x149 .nil .nil) .nil))) (.node 0x1c (.node 0x38 (.node 0x7f
    (.node 0x109 .nil .nil) .nil) (.node 0xcb (.node 0x141 .nil .nil) .nil)) (.node 0x5d
    (.node 0xa0 (.node 0x129 .nil .nil) .nil) (.node 0xe9 .nil .nil)))) (.node 0xc (.node 0x14
    (.node 0x32 (.node 0x74 (.node 0xff .nil .nil) .nil) (.node 0xbe
    (.node 0x13f .nil .nil) .nil)) (.node 0x55 (.node 0x97 (.node 0x121 .nil .nil) .nil)
    (.node 0xe3 .nil .nil))) (.node 0x23 (.node 0x42 (.node 0x86 (.node 0x112 .nil .nil) .nil)
    (.node 0xd3 (.node 0x145 .nil .nil) .nil)) (.node 0x65 (.node 0xb0
    (.node 0x133 .nil .nil) .nil) (.node 0xee .nil .nil))))))
  firsts := (.node 0x0 (.node 0x9 (.node 0x17 (.node 0x2e .nil .nil) (.node 0x43 .nil .nil))
    (.node 0x21 (.node 0x3b .nil .nil) (.node 0x4b .nil .nil))) (.node 0x11 (.node 0x18
    (.node 0x35 .nil .nil) (.node 0x49 .nil .nil)) (.node 0x28 (.node 0x3e .nil .nil)
    (.node 0x51 .nil .nil))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2] (.node [2, 2, 3, 2, 1, 1, 4, 1] (.node [1]
    (.node [2, 2, 2, 2, 2, 3, 3] .nil .nil) (.node [2, 2, 2, 1, 2, 1] .nil .nil))
    (.node [2, 2, 2, 3, 2, 2, 1] (.node [2, 2, 1] .nil .nil)
    (.node [2, 2, 1, 2, 3, 1] .nil .nil))) (.node [2, 2, 2, 2, 4, 1]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 1] (.node [2, 3, 1, 2, 4, 1] .nil .nil)
    (.node [2, 2] .nil .nil)) (.node [2, 3, 2, 1, 1, 1] (.node [2, 2, 2, 4, 1] .nil .nil)
    (.node [2, 3, 3, 3, 3, 3, 3, 3] .nil .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffc (.node 0x6dff81ffc02f95 (.node 0x6dff81ff407ef2
    (.node 0x6dff81ff40fff7 .nil .nil) (.node 0x6dff81ffc05fd0 .nil .nil)) (.node 0x6dff81ff407ff7
    (.node 0x6dff81ffc07fd6 .nil .nil) (.node 0x6dff81ffc00f57 .nil .nil)))
    (.node 0x6dff81ffc02dd2 (.node 0x6dff81ff407ef2 (.node 0x6dff81ffc0fff8 .nil .nil)
    (.node 0x6dff81ffc00f56 .nil .nil)) (.node 0x6dff81ff407ff6 (.node 0x6dff81ffc07dd2 .nil .nil)
    (.node 0x6dff81ffc00fd7 .nil .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 81) (addR64Imm8Effect (π.pc code 81) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (addR64Imm8Effect (π.pc code 81) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 82) (popR64Effect (π.pc code 82) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 82) (popR64Effect (π.pc code 82) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 82) (ForAllInputs (DataPopPre (π.pc code 82))) (popR64Effect (π.pc code 82) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 83) (popR64Effect (π.pc code 83) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 83) (popR64Effect (π.pc code 83) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 83) (ForAllInputs (DataPopPre (π.pc code 83))) (popR64Effect (π.pc code 83) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 84) (popR64Effect (π.pc code 84) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 84) (popR64Effect (π.pc code 84) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 84) (ForAllInputs (DataPopPre (π.pc code 84))) (popR64Effect (π.pc code 84) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 85) (popR64Effect (π.pc code 85) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 85) (popR64Effect (π.pc code 85) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 85) (ForAllInputs (DataPopPre (π.pc code 85))) (popR64Effect (π.pc code 85) 2 13) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 86) (popR64Effect (π.pc code 86) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 86) (popR64Effect (π.pc code 86) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 86) (ForAllInputs (DataPopPre (π.pc code 86))) (popR64Effect (π.pc code 86) 2 14) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 87) (popR64Effect (π.pc code 87) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 87) (popR64Effect (π.pc code 87) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 87) (ForAllInputs (DataPopPre (π.pc code 87))) (popR64Effect (π.pc code 87) 2 15) (Reg.operands [.gpr 4] [])) #v[70]
    (.letOp (n := 75) (.out (π.pc code 88) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[73]
    (.letOp (n := 76) (.out (π.pc code 88) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 88) (ForAllInputs (DataRetPre (π.pc code 88))) (retEffect) (Reg.operands [.gpr 4] [])) #v[73]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 76), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78) (some ⟨75, by decide⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 75) (movR32M32LowEffect (π.pc code 75) 7 (.sib 4 none 0 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 75) (ForAllInputs (DataLoadPre (π.pc code 75) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 75) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 75) 7 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 76) (addR32Imm8Effect (π.pc code 76) 3 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (addR32Imm8Effect (π.pc code 76) 3 2 0x1) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 77) (ForAllInputs (DataStorePre (π.pc code 77) (fun s => AddrMode.addr (.sib 1 (some 0) 0 .none) s ((π.pc code 77) + BitVec.ofNat 64 7)) 4)) (movM32Imm32Effect (π.pc code 77) 7 (.sib 1 (some 0) 0 .none) 0x0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[1, 0]
    (.letOp (n := 60) (.out (π.pc code 78) (addR64Imm8Effect (π.pc code 78) 0 0x4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 61) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (addR64Imm8Effect (π.pc code 78) 0 0x4) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 62) (.out (π.pc code 79) (cmpR32R32Effect (π.pc code 79) 2 2 7) (EffectPart.reads (.flag .SF) [.gpr 2, .gpr 7] []) (.flag .SF)) #v[57, 55]
    (.letOp (n := 63) (.out (π.pc code 79) (cmpR32R32Effect (π.pc code 79) 2 2 7) (EffectPart.reads (.flag .OF) [.gpr 2, .gpr 7] []) (.flag .OF)) #v[57, 55]
    (.letOp (n := 64) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (cmpR32R32Effect (π.pc code 79) 2 2 7) (Reg.operands [.gpr 2, .gpr 7] [])) #v[57, 55]
    (.letOp (n := 65) (.pure (condOp 12)) #v[62, 63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 13, RegMap.args [(0, 60), (1, 1), (2, 57), (4, 4), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (20, 62), (21, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 14, RegMap.args [(0, 60), (1, 1), (2, 57), (4, 4), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (20, 62), (21, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 73) (movR32R32Effect (π.pc code 73) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (movR32R32Effect (π.pc code 73) 2 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 74) (shlR64Effect (π.pc code 74) 4 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (shlR64Effect (π.pc code 74) 4 0 2) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 67) (movR64M64Effect (π.pc code 67) 1 (.base 14 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 14] []) (.reg (.gpr 1))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 67) (ForAllInputs (DataLoadPre (π.pc code 67) (fun s => AddrMode.addr (.base 14 (.d8 0x8)) s ((π.pc code 67) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 67) 1 (.base 14 (.d8 0x8))) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 68) (movR64M64Effect (π.pc code 68) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 68) (ForAllInputs (DataLoadPre (π.pc code 68) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 68) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 68) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 69) (leaR32Effect (π.pc code 69) 5 2 (.sib 12 none 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (leaR32Effect (π.pc code 69) 5 2 (.sib 12 none 0 (.d8 0x1))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 61) (.exec (π.pc code 70) (ForAllInputs (DataStorePre (π.pc code 70) (fun s => AddrMode.addr (.sib 1 (some 12) 2 .none) s ((π.pc code 70) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 70) 8 (.sib 1 (some 12) 2 .none) 0x0) (Reg.operands [.gpr 1, .gpr 12] [])) #v[55, 12]
    (.letOp (n := 62) (.out (π.pc code 71) (cmpR64R64Effect (π.pc code 71) 12 0) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 0] []) (.flag .ZF)) #v[12, 57]
    (.letOp (n := 63) (.exec (π.pc code 71) (fun s => s.RIP = (π.pc code 71)) (cmpR64R64Effect (π.pc code 71) 12 0) (Reg.operands [.gpr 12, .gpr 0] [])) #v[12, 57]
    (.letOp (n := 64) (.pure (condOp 4)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 14, RegMap.args [(0, 57), (1, 55), (2, 59), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 12, RegMap.args [(0, 57), (1, 55), (2, 59), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 62) (addR64Imm8Effect (π.pc code 62) 12 0x1) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (addR64Imm8Effect (π.pc code 62) 12 0x1) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 63) (movR32R32Effect (π.pc code 63) 3 5 12) (EffectPart.reads (.reg (.gpr 5)) [.gpr 12] []) (.reg (.gpr 5))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (movR32R32Effect (π.pc code 63) 3 5 12) (Reg.operands [.gpr 12] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 64) (leaR64Effect (π.pc code 64) 9 (.abs (some 12) 2 0x0)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 12] []) (.reg (.gpr 9))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (leaR64Effect (π.pc code 64) 9 (.abs (some 12) 2 0x0)) (Reg.operands [.gpr 12] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 65) (testR32R32Effect (π.pc code 65) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[1, 1]
    (.letOp (n := 62) (.out (π.pc code 65) (testR32R32Effect (π.pc code 65) 2 1 1) (EffectPart.reads (.flag .SF) [.gpr 1, .gpr 1] []) (.flag .SF)) #v[1, 1]
    (.letOp (n := 63) (.out (π.pc code 65) (testR32R32Effect (π.pc code 65) 2 1 1) (EffectPart.reads (.flag .OF) [.gpr 1, .gpr 1] []) (.flag .OF)) #v[1, 1]
    (.letOp (n := 64) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (testR32R32Effect (π.pc code 65) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.letOp (n := 65) (.pure (condOp 15)) #v[61, 62, 63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 4, RegMap.args [(1, 1), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (19, 61), (20, 62), (21, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 11, RegMap.args [(1, 1), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (19, 61), (20, 62), (21, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 59) (movR64M64Effect (π.pc code 59) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 59) (ForAllInputs (DataLoadPre (π.pc code 59) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 59) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 59) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 60) (cmpR64R64Effect (π.pc code 60) 12 0) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 0] []) (.flag .ZF)) #v[12, 55]
    (.letOp (n := 58) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (cmpR64R64Effect (π.pc code 60) 12 0) (Reg.operands [.gpr 12, .gpr 0] [])) #v[12, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 14, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 10, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (movR64M64Effect (π.pc code 53) 0 (.base 14 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 53) (ForAllInputs (DataLoadPre (π.pc code 53) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 53) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 53) 0 (.base 14 .none)) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 54) (cvttss2siR32XmmEffect (π.pc code 54) 4 2 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 39]
    (.letOp (n := 58) (.out (π.pc code 54) (cvttss2siR32XmmEffect (π.pc code 54) 4 2 0) (EffectPart.reads (.reg (.gpr 2)) [.xmm 0, .mxcsr] []) (.reg (.gpr 2))) #v[23, 39]
    (.letOp (n := 59) (.exec (π.pc code 54) (FpMasked (fun s => s.RIP = (π.pc code 54))) (cvttss2siR32XmmEffect (π.pc code 54) 4 2 0) (Reg.operands [.xmm 0, .mxcsr] [])) #v[23, 39]
    (.letOp (n := 60) (.exec (π.pc code 55) (ForAllInputs (DataStorePre (π.pc code 55) (fun s => AddrMode.addr (.sib 0 (some 3) 0 .none) s ((π.pc code 55) + BitVec.ofNat 64 3)) 1)) (movM8R8Effect (π.pc code 55) 3 2 (.sib 0 (some 3) 0 .none)) (Reg.operands [.gpr 2, .gpr 0, .gpr 3] [])) #v[58, 55, 3]
    (.letOp (n := 61) (.out (π.pc code 56) (movR32M32LowEffect (π.pc code 56) 1 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 56) (ForAllInputs (DataLoadPre (π.pc code 56) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 56) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 56) 1 (.rip (π.rel32 code 4))) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 57) (cmpR32R32Effect (π.pc code 57) 3 1 15) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 15] []) (.flag .ZF)) #v[61, 15]
    (.letOp (n := 64) (.out (π.pc code 57) (cmpR32R32Effect (π.pc code 57) 3 1 15) (EffectPart.reads (.flag .SF) [.gpr 1, .gpr 15] []) (.flag .SF)) #v[61, 15]
    (.letOp (n := 65) (.out (π.pc code 57) (cmpR32R32Effect (π.pc code 57) 3 1 15) (EffectPart.reads (.flag .OF) [.gpr 1, .gpr 15] []) (.flag .OF)) #v[61, 15]
    (.letOp (n := 66) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (cmpR32R32Effect (π.pc code 57) 3 1 15) (Reg.operands [.gpr 1, .gpr 15] [])) #v[61, 15]
    (.letOp (n := 67) (.pure (condOp 15)) #v[63, 64, 65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 7, RegMap.args [(0, 55), (1, 61), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 9, RegMap.args [(0, 55), (1, 61), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 46) (imulR32R32Effect (π.pc code 46) 3 1 5) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 5] []) (.reg (.gpr 1))) #v[1, 5]
    (.letOp (n := 56) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (imulR32R32Effect (π.pc code 46) 3 1 5) (Reg.operands [.gpr 1, .gpr 5] [])) #v[1, 5]
    (.letOp (n := 57) (.out (π.pc code 47) (leaR32Effect (π.pc code 47) 4 3 (.sib 1 (some 15) 0 .none)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 1, .gpr 15] []) (.reg (.gpr 3))) #v[55, 15]
    (.letOp (n := 58) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (leaR32Effect (π.pc code 47) 4 3 (.sib 1 (some 15) 0 .none)) (Reg.operands [.gpr 1, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 59) (.out (π.pc code 48) (addR32Imm8Effect (π.pc code 48) 4 15 0x1) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 60) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (addR32Imm8Effect (π.pc code 48) 4 15 0x1) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 61) (.out (π.pc code 49) (movsxdR64R32Effect (π.pc code 49) 3 3 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (movsxdR64R32Effect (π.pc code 49) 3 3 3) (Reg.operands [.gpr 3] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 50) (movssXmmM32Effect (π.pc code 50) 7 0 (.sib 13 (some 3) 2 (.d8 0x0))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 13, .gpr 3] []) (.reg (.xmm 0))) #v[13, 61]
    (.letOp (n := 64) (.exec (π.pc code 50) (ForAllInputs (DataLoadPre (π.pc code 50) (fun s => AddrMode.addr (.sib 13 (some 3) 2 (.d8 0x0)) s ((π.pc code 50) + BitVec.ofNat 64 7)) 4)) (movssXmmM32Effect (π.pc code 50) 7 0 (.sib 13 (some 3) 2 (.d8 0x0))) (Reg.operands [.gpr 13, .gpr 3] [])) #v[13, 61]
    (.letOp (n := 65) (.out (π.pc code 51) (divssXmmM32Effect (π.pc code 51) 6 0 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 4] []) (.reg (.mxcsr))) #v[63, 39, 4]
    (.letOp (n := 66) (.out (π.pc code 51) (divssXmmM32Effect (π.pc code 51) 6 0 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 4] []) (.reg (.xmm 0))) #v[63, 39, 4]
    (.letOp (n := 67) (.exec (π.pc code 51) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 51) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 51) + BitVec.ofNat 64 6)) 4))) (divssXmmM32Effect (π.pc code 51) 6 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.xmm 0, .mxcsr, .gpr 4] [])) #v[63, 39, 4]
    (.letOp (n := 68) (.out (π.pc code 52) (callEffect (fun _ => (π.sym "roundf")) (π.pc code 53)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 69) (.exec (π.pc code 52) (ForAllInputs (DataPushPre (π.pc code 52))) (callEffect (fun _ => (π.sym "roundf")) (π.pc code 53)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 70) (.const ⟨64, π.pc code 53⟩) #v[]
    (.terminate (.call ⟨.fn "roundf", RegMap.args [(0, 0), (1, 55), (2, 2), (3, 61), (4, 68), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 59), (22, 22), (23, 66), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ { target := .local 8, kept := #v[], arity := rfl, guard := some (Fin.last 70) })))))))))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 40) (movR64M64Effect (π.pc code 40) 0 (.base 14 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 40) (ForAllInputs (DataLoadPre (π.pc code 40) (fun s => AddrMode.addr (.base 14 (.d8 0x8)) s ((π.pc code 40) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 40) 0 (.base 14 (.d8 0x8))) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 41) (divssXmmM32Effect (π.pc code 41) 8 1 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 39]
    (.letOp (n := 58) (.out (π.pc code 41) (divssXmmM32Effect (π.pc code 41) 8 1 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[24, 39]
    (.letOp (n := 59) (.exec (π.pc code 41) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 41) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 41) + BitVec.ofNat 64 8)) 4))) (divssXmmM32Effect (π.pc code 41) 8 1 (.rip (π.rel32 code 2))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[24, 39]
    (.letOp (n := 60) (.out (π.pc code 42) (xorR32R32Effect (π.pc code 42) 3 15 15) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 61) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (xorR32R32Effect (π.pc code 42) 3 15 15) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.exec (π.pc code 43) (ForAllInputs (DataStorePre (π.pc code 43) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 43) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 43) 6 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.xmm 1, .gpr 4] [])) #v[58, 4]
    (.letOp (n := 63) (.exec (π.pc code 44) (ForAllInputs (DataStorePre (π.pc code 44) (fun s => AddrMode.addr (.sib 0 (some 9) 0 .none) s ((π.pc code 44) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 44) 6 1 (.sib 0 (some 9) 0 .none)) (Reg.operands [.xmm 1, .gpr 0, .gpr 9] [])) #v[58, 55, 9]
    (.letOp (n := 64) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (fun _ => nopEffect (π.pc code 45) 10) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 7, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 60), (22, 22), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 33) (movssXmmM32Effect (π.pc code 33) 4 0 (.base 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 0] []) (.reg (.xmm 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 33) (ForAllInputs (DataLoadPre (π.pc code 33) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 33) + BitVec.ofNat 64 4)) 4)) (movssXmmM32Effect (π.pc code 33) 4 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 34) (andpsXmmM128Effect (π.pc code 34) 7 0 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 34) (ForAllInputs (DataAlignedLoadPre (π.pc code 34) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 34) + BitVec.ofNat 64 7)) 16 16)) (andpsXmmM128Effect (π.pc code 34) 7 0 (.rip (π.rel32 code 1))) (Reg.operands [.xmm 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 35) (addR64Imm8Effect (π.pc code 35) 0 0x4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (addR64Imm8Effect (π.pc code 35) 0 0x4) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.out (π.pc code 36) (maxssXmmXmmEffect (π.pc code 36) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[57, 24, 39]
    (.letOp (n := 62) (.out (π.pc code 36) (maxssXmmXmmEffect (π.pc code 36) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[57, 24, 39]
    (.letOp (n := 63) (.exec (π.pc code 36) (FpMasked (fun s => s.RIP = (π.pc code 36))) (maxssXmmXmmEffect (π.pc code 36) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[57, 24, 39]
    (.letOp (n := 64) (.out (π.pc code 37) (movapsXmmXmmEffect (π.pc code 37) 3 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 0] []) (.reg (.xmm 1))) #v[62]
    (.letOp (n := 65) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (movapsXmmXmmEffect (π.pc code 37) 3 1 0) (Reg.operands [.xmm 0] [])) #v[62]
    (.letOp (n := 66) (.out (π.pc code 38) (cmpR64R64Effect (π.pc code 38) 2 0) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 0] []) (.flag .ZF)) #v[2, 59]
    (.letOp (n := 67) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (cmpR64R64Effect (π.pc code 38) 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 59]
    (.letOp (n := 68) (.pure (condOp 5)) #v[66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 5, RegMap.args [(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 66), (22, 22), (23, 62), (24, 64), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 6, RegMap.args [(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 66), (22, 22), (23, 62), (24, 64), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 24) (movR32R32Effect (π.pc code 24) 2 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (movR32R32Effect (π.pc code 24) 2 2 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 25) (movsxdR64R32Effect (π.pc code 25) 3 8 1) (EffectPart.reads (.reg (.gpr 8)) [.gpr 1] []) (.reg (.gpr 8))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (movsxdR64R32Effect (π.pc code 25) 3 8 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.out (π.pc code 26) (pxorXmmXmmEffect (π.pc code 26) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 60) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (pxorXmmXmmEffect (π.pc code 26) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 61) (.out (π.pc code 27) (imulR32R32Effect (π.pc code 27) 4 2 12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 12] []) (.reg (.gpr 2))) #v[55, 12]
    (.letOp (n := 62) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (imulR32R32Effect (π.pc code 27) 4 2 12) (Reg.operands [.gpr 2, .gpr 12] [])) #v[55, 12]
    (.letOp (n := 63) (.out (π.pc code 28) (movsxdR64R32Effect (π.pc code 28) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (movsxdR64R32Effect (π.pc code 28) 3 2 2) (Reg.operands [.gpr 2] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 29) (leaR64Effect (π.pc code 29) 0 (.sib 13 (some 2) 2 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13, .gpr 2] []) (.reg (.gpr 0))) #v[13, 63]
    (.letOp (n := 66) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (leaR64Effect (π.pc code 29) 0 (.sib 13 (some 2) 2 (.d8 0x0))) (Reg.operands [.gpr 13, .gpr 2] [])) #v[13, 63]
    (.letOp (n := 67) (.out (π.pc code 30) (addR64R64Effect (π.pc code 30) 2 8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 8] []) (.reg (.gpr 2))) #v[63, 57]
    (.letOp (n := 68) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (addR64R64Effect (π.pc code 30) 2 8) (Reg.operands [.gpr 2, .gpr 8] [])) #v[63, 57]
    (.letOp (n := 69) (.out (π.pc code 31) (leaR64Effect (π.pc code 31) 2 (.sib 13 (some 2) 2 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13, .gpr 2] []) (.reg (.gpr 2))) #v[13, 67]
    (.letOp (n := 70) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (leaR64Effect (π.pc code 31) 2 (.sib 13 (some 2) 2 (.d8 0x0))) (Reg.operands [.gpr 13, .gpr 2] [])) #v[13, 67]
    (.letOp (n := 71) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (fun _ => nopEffect (π.pc code 32) 3) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 65), (1, 1), (2, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩))))))))))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (fun _ => nopEffect (π.pc code 23) 8) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 4, RegMap.args [(1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (xorR32R32Effect (π.pc code 17) 3 12 12) (EffectPart.reads (.reg (.gpr 12)) [] []) (.reg (.gpr 12))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (xorR32R32Effect (π.pc code 17) 3 12 12) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 18) (movR64R64Effect (π.pc code 18) 14 7) (EffectPart.reads (.reg (.gpr 14)) [.gpr 7] []) (.reg (.gpr 14))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (movR64R64Effect (π.pc code 18) 14 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 19) (movR32R32Effect (π.pc code 19) 3 5 12) (EffectPart.reads (.reg (.gpr 5)) [.gpr 12] []) (.reg (.gpr 5))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR32R32Effect (π.pc code 19) 3 5 12) (Reg.operands [.gpr 12] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 20) (leaR64Effect (π.pc code 20) 9 (.abs (some 12) 2 0x0)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 12] []) (.reg (.gpr 9))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (leaR64Effect (π.pc code 20) 9 (.abs (some 12) 2 0x0)) (Reg.operands [.gpr 12] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 21) (testR32R32Effect (π.pc code 21) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[1, 1]
    (.letOp (n := 64) (.out (π.pc code 21) (testR32R32Effect (π.pc code 21) 2 1 1) (EffectPart.reads (.flag .SF) [.gpr 1, .gpr 1] []) (.flag .SF)) #v[1, 1]
    (.letOp (n := 65) (.out (π.pc code 21) (testR32R32Effect (π.pc code 21) 2 1 1) (EffectPart.reads (.flag .OF) [.gpr 1, .gpr 1] []) (.flag .OF)) #v[1, 1]
    (.letOp (n := 66) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (testR32R32Effect (π.pc code 21) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.letOp (n := 67) (.pure (condOp 14)) #v[63, 64, 65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 11, RegMap.args [(1, 1), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 61), (10, 10), (11, 11), (12, 55), (13, 13), (14, 57), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 3, RegMap.args [(1, 1), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 61), (10, 10), (11, 11), (12, 55), (13, 13), (14, 57), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (subR64Imm8Effect (π.pc code 9) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (subR64Imm8Effect (π.pc code 9) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 10) (movR32M32LowEffect (π.pc code 10) 1 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 10) (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 10) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 10) 1 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 11) (idivR32Effect (π.pc code 11) 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1, .gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[57, 2, 0]
    (.letOp (n := 60) (.out (π.pc code 11) (idivR32Effect (π.pc code 11) 2 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[57, 2, 0]
    (.letOp (n := 61) (.exec (π.pc code 11) (DivPre (fun s => s.RIP = (π.pc code 11)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 1 : Operand 32).read s))) (idivR32Effect (π.pc code 11) 2 1) (Reg.operands [.gpr 1, .gpr 2, .gpr 0] [])) #v[57, 2, 0]
    (.letOp (n := 62) (.out (π.pc code 12) (leaR32Effect (π.pc code 12) 3 6 (.base 0 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[60]
    (.letOp (n := 63) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (leaR32Effect (π.pc code 12) 3 6 (.base 0 (.d8 0xff))) (Reg.operands [.gpr 0] [])) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 13) (ForAllInputs (DataStorePre (π.pc code 13) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 13) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 13) 0 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[60, 55]
    (.letOp (n := 65) (.exec (π.pc code 14) (ForAllInputs (DataStorePre (π.pc code 14) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 14) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 14) 6 (.sib 4 none 0 .none)) (Reg.operands [.gpr 6, .gpr 4] [])) #v[62, 55]
    (.letOp (n := 66) (.out (π.pc code 15) (testR32R32Effect (π.pc code 15) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[60, 60]
    (.letOp (n := 67) (.out (π.pc code 15) (testR32R32Effect (π.pc code 15) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[60, 60]
    (.letOp (n := 68) (.out (π.pc code 15) (testR32R32Effect (π.pc code 15) 2 0 0) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 0] []) (.flag .OF)) #v[60, 60]
    (.letOp (n := 69) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (testR32R32Effect (π.pc code 15) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[60, 60]
    (.letOp (n := 70) (.pure (condOp 14)) #v[66, 67, 68]
    (.terminate (.condBr (Fin.last 70) ⟨.local 14, RegMap.args [(0, 60), (1, 57), (2, 59), (4, 55), (6, 62), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 66), (20, 67), (21, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ ⟨.local 2, RegMap.args [(0, 60), (1, 57), (2, 59), (4, 55), (6, 62), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 66), (20, 67), (21, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (movR32R32Effect (π.pc code 1) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR32R32Effect (π.pc code 1) 2 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 61) (.out (π.pc code 3) (cdqEffect (π.pc code 3) 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (cdqEffect (π.pc code 3) 1) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[59, 13]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[59, 13]
    (.letOp (n := 65) (.out (π.pc code 5) (movR64R64Effect (π.pc code 5) 13 6) (EffectPart.reads (.reg (.gpr 13)) [.gpr 6] []) (.reg (.gpr 13))) #v[6]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR64R64Effect (π.pc code 5) 13 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[63, 12]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[63, 12]
    (.letOp (n := 69) (.out (π.pc code 7) (pushR64Effect (π.pc code 7) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[67, 5]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (pushR64Effect (π.pc code 7) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[67, 5]
    (.letOp (n := 71) (.out (π.pc code 8) (pushR64Effect (π.pc code 8) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[69, 3]
    (.letOp (n := 72) (.exec (π.pc code 8) (ForAllInputs (DataPushPre (π.pc code 8))) (pushR64Effect (π.pc code 8) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[69, 3]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 57), (2, 61), (3, 3), (4, 71), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 65), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) (.node (b11 π) .nil .nil))
    (.node (b5 π) (.node (b9 π) .nil .nil) (.node (b13 π) .nil .nil))) (.node (b2 π) (.node (b4 π)
    (.node (b8 π) .nil .nil) (.node (b12 π) .nil .nil)) (.node (b6 π) (.node (b10 π) .nil .nil)
    (.node (b14 π) .nil .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"quantize", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x4018b0 : Nat := 0
noncomputable abbrev block_0x4018c0 : Nat := 1
noncomputable abbrev block_0x4018df : Nat := 2
noncomputable abbrev block_0x4018f8 : Nat := 3
noncomputable abbrev block_0x401900 : Nat := 4
noncomputable abbrev block_0x401920 : Nat := 5
noncomputable abbrev block_0x40193b : Nat := 6
noncomputable abbrev block_0x401960 : Nat := 7
noncomputable abbrev block_0x401980 : Nat := 8
noncomputable abbrev block_0x401995 : Nat := 9
noncomputable abbrev block_0x40199e : Nat := 10
noncomputable abbrev block_0x4019b5 : Nat := 11
noncomputable abbrev block_0x4019cf : Nat := 12
noncomputable abbrev block_0x4019d5 : Nat := 13
noncomputable abbrev block_0x4019eb : Nat := 14

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 15 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 15 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.quantize
