/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Gate.Img.Fn.f_400400

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x55, 0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x53, 0x50, 0x48, 0x89, 0xFD, 0x4C, 0x8B,
    0x77, 0x18, 0x4D, 0x85, 0xF6, 0x74, 0x46, 0x4C, 0x89, 0xF7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x85, 0xC0, 0x0F, 0x95, 0xC1, 0x48, 0x83, 0xF8, 0xFD, 0x0F, 0x95, 0xC3, 0x20, 0xCB, 0x48, 0xC7,
    0x45, 0x18, 0x00, 0x00, 0x00, 0x00, 0xC7, 0x44, 0x24, 0x04, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8D,
    0x74, 0x24, 0x04, 0x4C, 0x89, 0xF7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xC0, 0x0F, 0x98,
    0xC1, 0x4C, 0x39, 0xF0, 0x0F, 0x95, 0xC2, 0x08, 0xCA, 0x08, 0xDA, 0xEB, 0x02, 0x31, 0xD2, 0x4C,
    0x8D, 0x75, 0x08, 0x41, 0xBF, 0x10, 0x00, 0x00, 0x00, 0x41, 0xBC, 0x08, 0x00, 0x00, 0x00, 0x41,
    0xB5, 0x01, 0x48, 0x89, 0xEB, 0x48, 0x89, 0xD8, 0x41, 0xF6, 0xC5, 0x01, 0x75, 0x1D, 0xEB, 0x60,
    0x48, 0x8D, 0x58, 0x04, 0x48, 0x63, 0x38, 0xC7, 0x00, 0xFF, 0xFF, 0xFF, 0xFF, 0x48, 0x85, 0xFF,
    0x79, 0x32, 0x48, 0x89, 0xD8, 0x41, 0xF6, 0xC5, 0x01, 0x74, 0x45, 0x41, 0xB5, 0x01, 0x48, 0x85,
    0xC0, 0x74, 0x05, 0x4C, 0x39, 0xF0, 0x75, 0xD8, 0x49, 0x83, 0xFC, 0x10, 0x75, 0x0A, 0x31, 0xDB,
    0x49, 0x83, 0xFF, 0x18, 0x75, 0x33, 0xEB, 0x3E, 0x49, 0x8D, 0x04, 0x2C, 0x49, 0x83, 0xC4, 0x04,
    0x31, 0xDB, 0xEB, 0xC0, 0x89, 0x14, 0x24, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x8B, 0x14, 0x24, 0x48,
    0x85, 0xC0, 0x0F, 0x98, 0xC0, 0x08, 0xC2, 0x48, 0x89, 0xD8, 0x41, 0xF6, 0xC5, 0x01, 0x75, 0xBB,
    0x48, 0x89, 0xC3, 0x49, 0x83, 0xFF, 0x18, 0x74, 0x0D, 0x49, 0x8D, 0x04, 0x2F, 0x49, 0x83, 0xC7,
    0x04, 0x45, 0x31, 0xED, 0xEB, 0x8E, 0x80, 0xE2, 0x01, 0x89, 0xD0, 0x48, 0x83, 0xC4, 0x08, 0x5B,
    0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F, 0x5D, 0xC3]
  instrs := [(0x0, 1), (0x1, 2), (0x3, 2), (0x5, 2), (0x7, 2), (0x9, 1), (0xa, 1), (0xb, 3),
    (0xe, 4), (0x12, 3), (0x15, 2), (0x17, 3), (0x1a, 5), (0x1f, 3), (0x22, 3), (0x25, 4),
    (0x29, 3), (0x2c, 2), (0x2e, 8), (0x36, 8), (0x3e, 5), (0x43, 3), (0x46, 5), (0x4b, 3),
    (0x4e, 3), (0x51, 3), (0x54, 3), (0x57, 2), (0x59, 2), (0x5b, 2), (0x5d, 2), (0x5f, 4),
    (0x63, 6), (0x69, 6), (0x6f, 3), (0x72, 3), (0x75, 3), (0x78, 4), (0x7c, 2), (0x7e, 2),
    (0x80, 4), (0x84, 3), (0x87, 6), (0x8d, 3), (0x90, 2), (0x92, 3), (0x95, 4), (0x99, 2),
    (0x9b, 3), (0x9e, 3), (0xa1, 2), (0xa3, 3), (0xa6, 2), (0xa8, 4), (0xac, 2), (0xae, 2),
    (0xb0, 4), (0xb4, 2), (0xb6, 2), (0xb8, 4), (0xbc, 4), (0xc0, 2), (0xc2, 2), (0xc4, 3),
    (0xc7, 5), (0xcc, 3), (0xcf, 3), (0xd2, 3), (0xd5, 2), (0xd7, 3), (0xda, 4), (0xde, 2),
    (0xe0, 3), (0xe3, 4), (0xe7, 2), (0xe9, 4), (0xed, 4), (0xf1, 3), (0xf4, 2), (0xf6, 3),
    (0xf9, 2), (0xfb, 4), (0xff, 1), (0x100, 2), (0x102, 2), (0x104, 2), (0x106, 2), (0x108, 1),
    (0x109, 1)]
  relocs := [⟨0x1b, .plt32, "f_400280", (-4)⟩, ⟨0x47, .plt32, "f_400260", (-4)⟩,
    ⟨0xc8, .plt32, "f_400220", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x5 (.node 0xb (.node 0x25 (.node 0x5f
    (.node 0xc4 .nil .nil) .nil) (.node 0x99 (.node 0xf6 .nil .nil) .nil)) (.node 0x4b (.node 0x7e
    (.node 0xde .nil .nil) .nil) (.node 0xae (.node 0x108 .nil .nil) .nil))) (.node 0x17
    (.node 0x36 (.node 0x72 (.node 0xd2 .nil .nil) .nil) (.node 0xa3
    (.node 0x100 .nil .nil) .nil)) (.node 0x57 (.node 0x8d (.node 0xe9 .nil .nil) .nil)
    (.node 0xb8 .nil .nil)))) (.node 0x9 (.node 0x12 (.node 0x2c (.node 0x69
    (.node 0xcc .nil .nil) .nil) (.node 0x9e (.node 0xfb .nil .nil) .nil)) (.node 0x51 (.node 0x84
    (.node 0xe3 .nil .nil) .nil) (.node 0xb4 .nil .nil))) (.node 0x1f (.node 0x43 (.node 0x78
    (.node 0xd7 .nil .nil) .nil) (.node 0xa8 (.node 0x104 .nil .nil) .nil)) (.node 0x5b
    (.node 0x92 (.node 0xf1 .nil .nil) .nil) (.node 0xc0 .nil .nil))))) (.node 0x3 (.node 0x7
    (.node 0xe (.node 0x29 (.node 0x63 (.node 0xc7 .nil .nil) .nil) (.node 0x9b
    (.node 0xf9 .nil .nil) .nil)) (.node 0x4e (.node 0x80 (.node 0xe0 .nil .nil) .nil) (.node 0xb0
    (.node 0x109 .nil .nil) .nil))) (.node 0x1a (.node 0x3e (.node 0x75
    (.node 0xd5 .nil .nil) .nil) (.node 0xa6 (.node 0x102 .nil .nil) .nil)) (.node 0x59
    (.node 0x90 (.node 0xed .nil .nil) .nil) (.node 0xbc .nil .nil)))) (.node 0xa (.node 0x15
    (.node 0x2e (.node 0x6f (.node 0xcf .nil .nil) .nil) (.node 0xa1 (.node 0xff .nil .nil) .nil))
    (.node 0x54 (.node 0x87 (.node 0xe7 .nil .nil) .nil) (.node 0xb6 .nil .nil))) (.node 0x22
    (.node 0x46 (.node 0x7c (.node 0xda .nil .nil) .nil) (.node 0xac
    (.node 0x106 .nil .nil) .nil)) (.node 0x5d (.node 0x95 (.node 0xf4 .nil .nil) .nil)
    (.node 0xc2 .nil .nil))))))
  firsts := (.node 0x0 (.node 0xb (.node 0x17 (.node 0x28 (.node 0x3b .nil .nil) .nil) (.node 0x33
    (.node 0x4b .nil .nil) .nil)) (.node 0x1f (.node 0x2d (.node 0x41 .nil .nil) .nil)
    (.node 0x37 .nil .nil))) (.node 0xd (.node 0x1e (.node 0x29 (.node 0x3f .nil .nil) .nil)
    (.node 0x35 (.node 0x4f .nil .nil) .nil)) (.node 0x27 (.node 0x30 (.node 0x48 .nil .nil) .nil)
    (.node 0x3a .nil .nil))))

noncomputable def sig : FnSig := ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (.node [2, 3] (.node [2, 2, 2, 2, 2, 2, 0] (.node [2]
    (.node [2, 2, 2, 0] .nil .nil) .nil) (.node [2, 1] (.node [2, 2, 2, 0] .nil .nil) .nil))
    (.node [2, 2, 2, 2, 2, 2, 2, 1] (.node [2, 2, 1] (.node [2, 2, 2, 2, 2, 2, 1] .nil .nil) .nil)
    (.node [2, 2, 1] .nil .nil))) (.node [2, 2, 2, 2, 2, 1, 1, 2, 2, 3] (.node [2]
    (.node [2, 1, 2, 1] (.node [1, 3] .nil .nil) .nil) (.node [2, 1]
    (.node [2, 2, 2, 3, 3, 3, 3, 3, 3, 3] .nil .nil) .nil)) (.node [0] (.node [2, 2, 1]
    (.node [2, 2, 1] .nil .nil) .nil) (.node [0] .nil .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0ffff (.node 0x6c00807fc0f37f (.node 0x6c00807fc06fff (.node 0x6c00807fc0ff77
    (.node 0x6c00807fc0ff76 .nil .nil) .nil) (.node 0x6c00807fc0fff7
    (.node 0x6c00807fc0df7e .nil .nil) .nil)) (.node 0x6c00807fc02ff6 (.node 0x6c00807fc0fffe
    (.node 0x6c00807fc0fffb .nil .nil) .nil) (.node 0x6c00807fc0dff6 .nil .nil)))
    (.node 0x6c00807fc0f33f (.node 0x6c00807fc02ff2 (.node 0x6c00807fc0ff7f
    (.node 0x6c00807fc0f3ff .nil .nil) .nil) (.node 0x6c00807fc0fff6
    (.node 0x6c00807fc00fd6 .nil .nil) .nil)) (.node 0x6c00807fc0dff7 (.node 0x6c00807fc0fff7
    (.node 0x6c00807fc0dff7 .nil .nil) .nil) (.node 0x6c00807fc00fd6 .nil .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 79) (andR8Imm8Effect (π.pc code 79) 3 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (andR8Imm8Effect (π.pc code 79) 3 2 0x1) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 80) (movR32R32Effect (π.pc code 80) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (movR32R32Effect (π.pc code 80) 2 0 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 81) (addR64Imm8Effect (π.pc code 81) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (addR64Imm8Effect (π.pc code 81) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 82) (popR64Effect (π.pc code 82) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[59]
    (.letOp (n := 62) (.out (π.pc code 82) (popR64Effect (π.pc code 82) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 82) (ForAllInputs (DataPopPre (π.pc code 82))) (popR64Effect (π.pc code 82) 1 3) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 64) (.out (π.pc code 83) (popR64Effect (π.pc code 83) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[62]
    (.letOp (n := 65) (.out (π.pc code 83) (popR64Effect (π.pc code 83) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[62]
    (.letOp (n := 66) (.exec (π.pc code 83) (ForAllInputs (DataPopPre (π.pc code 83))) (popR64Effect (π.pc code 83) 2 12) (Reg.operands [.gpr 4] [])) #v[62]
    (.letOp (n := 67) (.out (π.pc code 84) (popR64Effect (π.pc code 84) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[65]
    (.letOp (n := 68) (.out (π.pc code 84) (popR64Effect (π.pc code 84) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[65]
    (.letOp (n := 69) (.exec (π.pc code 84) (ForAllInputs (DataPopPre (π.pc code 84))) (popR64Effect (π.pc code 84) 2 13) (Reg.operands [.gpr 4] [])) #v[65]
    (.letOp (n := 70) (.out (π.pc code 85) (popR64Effect (π.pc code 85) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[68]
    (.letOp (n := 71) (.out (π.pc code 85) (popR64Effect (π.pc code 85) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[68]
    (.letOp (n := 72) (.exec (π.pc code 85) (ForAllInputs (DataPopPre (π.pc code 85))) (popR64Effect (π.pc code 85) 2 14) (Reg.operands [.gpr 4] [])) #v[68]
    (.letOp (n := 73) (.out (π.pc code 86) (popR64Effect (π.pc code 86) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[71]
    (.letOp (n := 74) (.out (π.pc code 86) (popR64Effect (π.pc code 86) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[71]
    (.letOp (n := 75) (.exec (π.pc code 86) (ForAllInputs (DataPopPre (π.pc code 86))) (popR64Effect (π.pc code 86) 2 15) (Reg.operands [.gpr 4] [])) #v[71]
    (.letOp (n := 76) (.out (π.pc code 87) (popR64Effect (π.pc code 87) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[74]
    (.letOp (n := 77) (.out (π.pc code 87) (popR64Effect (π.pc code 87) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[74]
    (.letOp (n := 78) (.exec (π.pc code 87) (ForAllInputs (DataPopPre (π.pc code 87))) (popR64Effect (π.pc code 87) 1 5) (Reg.operands [.gpr 4] [])) #v[74]
    (.letOp (n := 79) (.out (π.pc code 88) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[77]
    (.letOp (n := 80) (.out (π.pc code 88) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[77]
    (.letOp (n := 81) (.exec (π.pc code 88) (ForAllInputs (DataRetPre (π.pc code 88))) (retEffect) (Reg.operands [.gpr 4] [])) #v[77]
    (.terminate (.ret (RegMap.args [(0, 57), (1, 1), (2, 55), (3, 61), (4, 80), (5, 76), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 64), (13, 67), (14, 70), (15, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 82) (some ⟨79, by decide⟩)))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 75) (leaR64Effect (π.pc code 75) 0 (.sib 15 (some 5) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15, .gpr 5] []) (.reg (.gpr 0))) #v[15, 5]
    (.letOp (n := 56) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (leaR64Effect (π.pc code 75) 0 (.sib 15 (some 5) 0 .none)) (Reg.operands [.gpr 15, .gpr 5] [])) #v[15, 5]
    (.letOp (n := 57) (.out (π.pc code 76) (addR64Imm8Effect (π.pc code 76) 15 0x4) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (addR64Imm8Effect (π.pc code 76) 15 0x4) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 77) (xorR32R32Effect (π.pc code 77) 3 13 13) (EffectPart.reads (.reg (.gpr 13)) [] []) (.reg (.gpr 13))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (xorR32R32Effect (π.pc code 77) 3 13 13) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 59), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 72) (movR64R64Effect (π.pc code 72) 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (movR64R64Effect (π.pc code 72) 3 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 73) (cmpR64Imm8Effect (π.pc code 73) 15 0x18) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (cmpR64Imm8Effect (π.pc code 73) 15 0x18) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 65) (movR32M32LowEffect (π.pc code 65) 2 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 65) (ForAllInputs (DataLoadPre (π.pc code 65) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 65) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 65) 2 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 66) (testR64R64Effect (π.pc code 66) 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (testR64R64Effect (π.pc code 66) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 59) (.out (π.pc code 67) (atFlags (condHolds 8) (setccR8Effect (π.pc code 67) 3 0)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF]) (.reg (.gpr 0))) #v[0, 57]
    (.letOp (n := 60) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (atFlags (condHolds 8) (setccR8Effect (π.pc code 67) 3 0)) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF])) #v[0, 57]
    (.letOp (n := 61) (.out (π.pc code 68) (orR8R8Effect (π.pc code 68) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[55, 59]
    (.letOp (n := 62) (.exec (π.pc code 68) (fun s => s.RIP = (π.pc code 68)) (orR8R8Effect (π.pc code 68) 2 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[55, 59]
    (.letOp (n := 63) (.out (π.pc code 69) (movR64R64Effect (π.pc code 69) 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 64) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (movR64R64Effect (π.pc code 69) 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 65) (.out (π.pc code 70) (testR8Imm8Effect (π.pc code 70) 13 0x1) (EffectPart.reads (.flag .ZF) [.gpr 13] []) (.flag .ZF)) #v[13]
    (.letOp (n := 66) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (testR8Imm8Effect (π.pc code 70) 13 0x1) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 67) (.pure (condOp 5)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 10, RegMap.args [(0, 63), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 18, RegMap.args [(0, 63), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 63) (ForAllInputs (DataStorePre (π.pc code 63) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 63) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 63) 2 (.sib 4 none 0 .none)) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 4]
    (.letOp (n := 56) (.out (π.pc code 64) (callEffect (fun _ => (π.sym "f_400220")) (π.pc code 65)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 64) (ForAllInputs (DataPushPre (π.pc code 64))) (callEffect (fun _ => (π.sym "f_400220")) (π.pc code 65)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.const ⟨64, π.pc code 65⟩) #v[]
    (.terminate (.call ⟨.fn "f_400220", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ { target := .local 17, kept := #v[], arity := rfl, guard := some (Fin.last 58) })))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 59) (leaR64Effect (π.pc code 59) 0 (.sib 12 (some 5) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12, .gpr 5] []) (.reg (.gpr 0))) #v[12, 5]
    (.letOp (n := 56) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (leaR64Effect (π.pc code 59) 0 (.sib 12 (some 5) 0 .none)) (Reg.operands [.gpr 12, .gpr 5] [])) #v[12, 5]
    (.letOp (n := 57) (.out (π.pc code 60) (addR64Imm8Effect (π.pc code 60) 12 0x4) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (addR64Imm8Effect (π.pc code 60) 12 0x4) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 61) (xorR32R32Effect (π.pc code 61) 2 3 3) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (xorR32R32Effect (π.pc code 61) 2 3 3) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 59), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b14 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 20, RegMap.args (entryMap (live 14)) 55⟩)

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 55) (xorR32R32Effect (π.pc code 55) 2 3 3) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (xorR32R32Effect (π.pc code 55) 2 3 3) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 56) (cmpR64Imm8Effect (π.pc code 56) 15 0x18) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (cmpR64Imm8Effect (π.pc code 56) 15 0x18) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 19, RegMap.args [(1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 14, RegMap.args [(1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (cmpR64Imm8Effect (π.pc code 53) 12 0x10) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (cmpR64Imm8Effect (π.pc code 53) 12 0x10) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 15, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 13, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 51) (cmpR64R64Effect (π.pc code 51) 0 14) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 14] []) (.flag .ZF)) #v[0, 14]
    (.letOp (n := 56) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (cmpR64R64Effect (π.pc code 51) 0 14) (Reg.operands [.gpr 0, .gpr 14] [])) #v[0, 14]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 48) (movR8Imm8Effect (π.pc code 48) 3 13 0x1) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (movR8Imm8Effect (π.pc code 48) 3 13 0x1) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 49) (testR64R64Effect (π.pc code 49) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (testR64R64Effect (π.pc code 49) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 45) (movR64R64Effect (π.pc code 45) 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (movR64R64Effect (π.pc code 45) 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 46) (testR8Imm8Effect (π.pc code 46) 13 0x1) (EffectPart.reads (.flag .ZF) [.gpr 13] []) (.flag .ZF)) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (testR8Imm8Effect (π.pc code 46) 13 0x1) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 18, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 10, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 41) (movsxdR64M32Effect (π.pc code 41) 3 7 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 41) (ForAllInputs (DataLoadPre (π.pc code 41) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 41) + BitVec.ofNat 64 3)) 4)) (movsxdR64M32Effect (π.pc code 41) 3 7 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 42) (ForAllInputs (DataStorePre (π.pc code 42) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 42) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 42) 6 (.base 0 .none) 0xffffffff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.out (π.pc code 43) (testR64R64Effect (π.pc code 43) 7 7) (EffectPart.reads (.flag .SF) [.gpr 7, .gpr 7] []) (.flag .SF)) #v[55, 55]
    (.letOp (n := 59) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (testR64R64Effect (π.pc code 43) 7 7) (Reg.operands [.gpr 7, .gpr 7] [])) #v[55, 55]
    (.letOp (n := 60) (.pure (condOp 9)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 40) (leaR64Effect (π.pc code 40) 3 (.base 0 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (leaR64Effect (π.pc code 40) 3 (.base 0 (.d8 0x4))) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b6 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 18, RegMap.args (entryMap (live 6)) 55⟩)

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (leaR64Effect (π.pc code 31) 14 (.base 5 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 5] []) (.reg (.gpr 14))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (leaR64Effect (π.pc code 31) 14 (.base 5 (.d8 0x8))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 32) (movR32Imm32Effect (π.pc code 32) 6 15 0x10) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (movR32Imm32Effect (π.pc code 32) 6 15 0x10) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 33) (movR32Imm32Effect (π.pc code 33) 6 12 0x8) (EffectPart.reads (.reg (.gpr 12)) [] []) (.reg (.gpr 12))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movR32Imm32Effect (π.pc code 33) 6 12 0x8) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 34) (movR8Imm8Effect (π.pc code 34) 3 13 0x1) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 62) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (movR8Imm8Effect (π.pc code 34) 3 13 0x1) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 63) (.out (π.pc code 35) (movR64R64Effect (π.pc code 35) 3 5) (EffectPart.reads (.reg (.gpr 3)) [.gpr 5] []) (.reg (.gpr 3))) #v[5]
    (.letOp (n := 64) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (movR64R64Effect (π.pc code 35) 3 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 65) (.out (π.pc code 36) (movR64R64Effect (π.pc code 36) 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (movR64R64Effect (π.pc code 36) 0 3) (Reg.operands [.gpr 3] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 37) (testR8Imm8Effect (π.pc code 37) 13 0x1) (EffectPart.reads (.flag .ZF) [.gpr 13] []) (.flag .ZF)) #v[61]
    (.letOp (n := 68) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (testR8Imm8Effect (π.pc code 37) 13 0x1) (Reg.operands [.gpr 13] [])) #v[61]
    (.letOp (n := 69) (.pure (condOp 5)) #v[67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 10, RegMap.args [(0, 65), (1, 1), (2, 2), (3, 63), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 61), (14, 55), (15, 57), (19, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 6, RegMap.args [(0, 65), (1, 1), (2, 2), (3, 63), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 61), (14, 55), (15, 57), (19, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 30) (xorR32R32Effect (π.pc code 30) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (xorR32R32Effect (π.pc code 30) 2 2 2) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 5, RegMap.args [(1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 23) (testR64R64Effect (π.pc code 23) 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (testR64R64Effect (π.pc code 23) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.out (π.pc code 24) (atFlags (condHolds 8) (setccR8Effect (π.pc code 24) 3 1)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF]) (.reg (.gpr 1))) #v[1, 55]
    (.letOp (n := 58) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (atFlags (condHolds 8) (setccR8Effect (π.pc code 24) 3 1)) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF])) #v[1, 55]
    (.letOp (n := 59) (.out (π.pc code 25) (cmpR64R64Effect (π.pc code 25) 0 14) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 14] []) (.flag .ZF)) #v[0, 14]
    (.letOp (n := 60) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (cmpR64R64Effect (π.pc code 25) 0 14) (Reg.operands [.gpr 0, .gpr 14] [])) #v[0, 14]
    (.letOp (n := 61) (.out (π.pc code 26) (atFlags (condHolds 5) (setccR8Effect (π.pc code 26) 3 2)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 2))) #v[2, 59]
    (.letOp (n := 62) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (atFlags (condHolds 5) (setccR8Effect (π.pc code 26) 3 2)) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[2, 59]
    (.letOp (n := 63) (.out (π.pc code 27) (orR8R8Effect (π.pc code 27) 2 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1] []) (.reg (.gpr 2))) #v[61, 57]
    (.letOp (n := 64) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (orR8R8Effect (π.pc code 27) 2 2 1) (Reg.operands [.gpr 2, .gpr 1] [])) #v[61, 57]
    (.letOp (n := 65) (.out (π.pc code 28) (orR8R8Effect (π.pc code 28) 2 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 3] []) (.reg (.gpr 2))) #v[63, 3]
    (.letOp (n := 66) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (orR8R8Effect (π.pc code 28) 2 2 3) (Reg.operands [.gpr 2, .gpr 3] [])) #v[63, 3]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 57), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (testR64R64Effect (π.pc code 13) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (testR64R64Effect (π.pc code 13) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.out (π.pc code 14) (atFlags (condHolds 5) (setccR8Effect (π.pc code 14) 3 1)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 1))) #v[1, 55]
    (.letOp (n := 58) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (atFlags (condHolds 5) (setccR8Effect (π.pc code 14) 3 1)) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[1, 55]
    (.letOp (n := 59) (.out (π.pc code 15) (cmpR64Imm8Effect (π.pc code 15) 0 0xfd) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (cmpR64Imm8Effect (π.pc code 15) 0 0xfd) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.out (π.pc code 16) (atFlags (condHolds 5) (setccR8Effect (π.pc code 16) 3 3)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 3))) #v[3, 59]
    (.letOp (n := 62) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (atFlags (condHolds 5) (setccR8Effect (π.pc code 16) 3 3)) (Reg.operands [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[3, 59]
    (.letOp (n := 63) (.out (π.pc code 17) (andR8R8Effect (π.pc code 17) 2 3 1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 1] []) (.reg (.gpr 3))) #v[61, 57]
    (.letOp (n := 64) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (andR8R8Effect (π.pc code 17) 2 3 1) (Reg.operands [.gpr 3, .gpr 1] [])) #v[61, 57]
    (.letOp (n := 65) (.exec (π.pc code 18) (ForAllInputs (DataStorePre (π.pc code 18) (fun s => AddrMode.addr (.base 5 (.d8 0x18)) s ((π.pc code 18) + BitVec.ofNat 64 8)) 8)) (movM64Imm32Effect (π.pc code 18) (.base 5 (.d8 0x18)) 0x0) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 66) (.exec (π.pc code 19) (ForAllInputs (DataStorePre (π.pc code 19) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 19) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 19) 8 (.sib 4 none 0 (.d8 0x4)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.out (π.pc code 20) (leaR64Effect (π.pc code 20) 6 (.sib 4 none 0 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (leaR64Effect (π.pc code 20) 6 (.sib 4 none 0 (.d8 0x4))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.out (π.pc code 21) (movR64R64Effect (π.pc code 21) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 70) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR64R64Effect (π.pc code 21) 7 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 71) (.out (π.pc code 22) (callEffect (fun _ => (π.sym "f_400260")) (π.pc code 23)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 72) (.exec (π.pc code 22) (ForAllInputs (DataPushPre (π.pc code 22))) (callEffect (fun _ => (π.sym "f_400260")) (π.pc code 23)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 73) (.const ⟨64, π.pc code 23⟩) #v[]
    (.terminate (.call ⟨.fn "f_400260", RegMap.args [(0, 0), (1, 57), (2, 2), (3, 63), (4, 71), (5, 5), (6, 67), (7, 69), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 73) }))))))))))))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (movR64R64Effect (π.pc code 11) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR64R64Effect (π.pc code 11) 7 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 12) (callEffect (fun _ => (π.sym "f_400280")) (π.pc code 13)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 12) (ForAllInputs (DataPushPre (π.pc code 12))) (callEffect (fun _ => (π.sym "f_400280")) (π.pc code 13)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 13⟩) #v[]
    (.terminate (.call ⟨.fn "f_400280", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[4, 5]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[4, 5]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[55, 15]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[57, 14]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[57, 14]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[59, 13]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[59, 13]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[61, 12]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[61, 12]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[63, 3]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[63, 3]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 0) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 0] []) (.reg (.gpr 4))) #v[65, 0]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 0) (Reg.operands [.gpr 4, .gpr 0] [])) #v[65, 0]
    (.letOp (n := 69) (.out (π.pc code 7) (movR64R64Effect (π.pc code 7) 5 7) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7] []) (.reg (.gpr 5))) #v[7]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR64R64Effect (π.pc code 7) 5 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 71) (.out (π.pc code 8) (movR64M64Effect (π.pc code 8) 14 (.base 7 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 7] []) (.reg (.gpr 14))) #v[7]
    (.letOp (n := 72) (.exec (π.pc code 8) (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.base 7 (.d8 0x18)) s ((π.pc code 8) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 8) 14 (.base 7 (.d8 0x18))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 73) (.out (π.pc code 9) (testR64R64Effect (π.pc code 9) 14 14) (EffectPart.reads (.flag .ZF) [.gpr 14, .gpr 14] []) (.flag .ZF)) #v[71, 71]
    (.letOp (n := 74) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (testR64R64Effect (π.pc code 9) 14 14) (Reg.operands [.gpr 14, .gpr 14] [])) #v[71, 71]
    (.letOp (n := 75) (.pure (condOp 4)) #v[73]
    (.terminate (.condBr (Fin.last 75) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 67), (5, 69), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 71), (15, 15), (19, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 67), (5, 69), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 71), (15, 15), (19, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) .nil .nil) .nil) (.node
    (b11 π) (.node (b19 π) .nil .nil) .nil)) (.node (b5 π) (.node (b9 π) (.node
    (b17 π) .nil .nil) .nil) (.node (b13 π) .nil .nil))) (.node (b2 π) (.node (b4 π) (.node (b8 π)
    (.node (b16 π) .nil .nil) .nil) (.node (b12 π) (.node (b20 π) .nil .nil) .nil)) (.node (b6 π)
    (.node (b10 π) (.node (b18 π) .nil .nil) .nil) (.node (b14 π) .nil .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"f_400400", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x400400 : Nat := 0
noncomputable abbrev block_0x400417 : Nat := 1
noncomputable abbrev block_0x40041f : Nat := 2
noncomputable abbrev block_0x40044b : Nat := 3
noncomputable abbrev block_0x40045d : Nat := 4
noncomputable abbrev block_0x40045f : Nat := 5
noncomputable abbrev block_0x40047e : Nat := 6
noncomputable abbrev block_0x400480 : Nat := 7
noncomputable abbrev block_0x400484 : Nat := 8
noncomputable abbrev block_0x400492 : Nat := 9
noncomputable abbrev block_0x40049b : Nat := 10
noncomputable abbrev block_0x4004a3 : Nat := 11
noncomputable abbrev block_0x4004a8 : Nat := 12
noncomputable abbrev block_0x4004ae : Nat := 13
noncomputable abbrev block_0x4004b6 : Nat := 14
noncomputable abbrev block_0x4004b8 : Nat := 15
noncomputable abbrev block_0x4004c4 : Nat := 16
noncomputable abbrev block_0x4004cc : Nat := 17
noncomputable abbrev block_0x4004e0 : Nat := 18
noncomputable abbrev block_0x4004e9 : Nat := 19
noncomputable abbrev block_0x4004f6 : Nat := 20

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 21 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 21 (by kernel_decide)

end ProvableZdr.Gate.Img.Fn.f_400400
