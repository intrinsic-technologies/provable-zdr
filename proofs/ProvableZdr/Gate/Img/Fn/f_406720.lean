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
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Gate.Img.Fn.f_406720

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x55, 0x48, 0x89, 0xE5, 0x41, 0x57, 0x41, 0x56, 0x41, 0x54, 0x53, 0x48, 0x83, 0xEC, 0x10, 0x48,
    0x89, 0xD1, 0x48, 0x89, 0xF2, 0x48, 0x89, 0xFE, 0x49, 0x89, 0xC8, 0x49, 0x83, 0xE0, 0xF0, 0x74,
    0x41, 0x4E, 0x8D, 0x0C, 0x06, 0x4E, 0x8D, 0x14, 0x02, 0x45, 0x31, 0xDB, 0x0F, 0x1F, 0x40, 0x00,
    0x4A, 0x8B, 0x04, 0x1E, 0x4A, 0x8B, 0x5C, 0x1E, 0x08, 0x4A, 0x8B, 0x3C, 0x1A, 0x4E, 0x8B, 0x74,
    0x1A, 0x08, 0x49, 0x89, 0xDF, 0x4D, 0x31, 0xF7, 0x49, 0x89, 0xC4, 0x49, 0x31, 0xFC, 0x4D, 0x09,
    0xFC, 0x75, 0x1D, 0x49, 0x83, 0xC3, 0x10, 0x4D, 0x39, 0xD8, 0x75, 0xD4, 0x4C, 0x89, 0xD2, 0x4C,
    0x89, 0xCE, 0x83, 0xE1, 0x0F, 0x48, 0x8D, 0x7D, 0xD8, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xEB, 0x53,
    0x48, 0x39, 0xF8, 0x75, 0x0B, 0x4C, 0x39, 0xF3, 0x74, 0x3C, 0x48, 0x89, 0xD8, 0x4C, 0x89, 0xF7,
    0x39, 0xF8, 0x75, 0x0D, 0x48, 0xC1, 0xEF, 0x20, 0x48, 0xC1, 0xE8, 0x20, 0x48, 0x39, 0xF8, 0x74,
    0x25, 0x66, 0x39, 0xF8, 0x75, 0x0A, 0xC1, 0xEF, 0x10, 0xC1, 0xE8, 0x10, 0x39, 0xF8, 0x74, 0x16,
    0x40, 0x38, 0xF8, 0x75, 0x15, 0x0F, 0xB7, 0xFF, 0xC1, 0xEF, 0x08, 0x0F, 0xB7, 0xC0, 0xC1, 0xE8,
    0x08, 0x66, 0x39, 0xF8, 0x75, 0x04, 0x31, 0xC0, 0xEB, 0x09, 0x0F, 0xB6, 0xC0, 0x40, 0x0F, 0xB6,
    0xCF, 0x29, 0xC8, 0x48, 0x83, 0xC4, 0x10, 0x5B, 0x41, 0x5C, 0x41, 0x5E, 0x41, 0x5F, 0x5D, 0xC3]
  instrs := [(0x0, 1), (0x1, 3), (0x4, 2), (0x6, 2), (0x8, 2), (0xa, 1), (0xb, 4), (0xf, 3),
    (0x12, 3), (0x15, 3), (0x18, 3), (0x1b, 4), (0x1f, 2), (0x21, 4), (0x25, 4), (0x29, 3),
    (0x2c, 4), (0x30, 4), (0x34, 5), (0x39, 4), (0x3d, 5), (0x42, 3), (0x45, 3), (0x48, 3),
    (0x4b, 3), (0x4e, 3), (0x51, 2), (0x53, 4), (0x57, 3), (0x5a, 2), (0x5c, 3), (0x5f, 3),
    (0x62, 3), (0x65, 4), (0x69, 5), (0x6e, 2), (0x70, 3), (0x73, 2), (0x75, 3), (0x78, 2),
    (0x7a, 3), (0x7d, 3), (0x80, 2), (0x82, 2), (0x84, 4), (0x88, 4), (0x8c, 3), (0x8f, 2),
    (0x91, 3), (0x94, 2), (0x96, 3), (0x99, 3), (0x9c, 2), (0x9e, 2), (0xa0, 3), (0xa3, 2),
    (0xa5, 3), (0xa8, 3), (0xab, 3), (0xae, 3), (0xb1, 3), (0xb4, 2), (0xb6, 2), (0xb8, 2),
    (0xba, 3), (0xbd, 4), (0xc1, 2), (0xc3, 4), (0xc7, 1), (0xc8, 2), (0xca, 2), (0xcc, 2),
    (0xce, 1), (0xcf, 1)]
  relocs := [⟨0x6a, .plt32, "f_406820", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x6 (.node 0xf (.node 0x29 (.node 0x5f
    (.node 0xb8 .nil .nil) .nil) (.node 0x8f .nil .nil)) (.node 0x48 (.node 0x78
    (.node 0xcc .nil .nil) .nil) (.node 0xa3 .nil .nil))) (.node 0x1b (.node 0x39 (.node 0x6e
    (.node 0xc3 .nil .nil) .nil) (.node 0x99 .nil .nil)) (.node 0x53 (.node 0x82 .nil .nil)
    (.node 0xae .nil .nil)))) (.node 0xa (.node 0x15 (.node 0x30 (.node 0x65
    (.node 0xbd .nil .nil) .nil) (.node 0x94 .nil .nil)) (.node 0x4e (.node 0x7d
    (.node 0xcf .nil .nil) .nil) (.node 0xa8 .nil .nil))) (.node 0x21 (.node 0x42 (.node 0x73
    (.node 0xc8 .nil .nil) .nil) (.node 0x9e .nil .nil)) (.node 0x5a (.node 0x88 .nil .nil)
    (.node 0xb4 .nil .nil))))) (.node 0x4 (.node 0x8 (.node 0x12 (.node 0x2c (.node 0x62
    (.node 0xba .nil .nil) .nil) (.node 0x91 .nil .nil)) (.node 0x4b (.node 0x7a
    (.node 0xce .nil .nil) .nil) (.node 0xa5 .nil .nil))) (.node 0x1f (.node 0x3d (.node 0x70
    (.node 0xc7 .nil .nil) .nil) (.node 0x9c .nil .nil)) (.node 0x57 (.node 0x84 .nil .nil)
    (.node 0xb1 .nil .nil)))) (.node 0xb (.node 0x18 (.node 0x34 (.node 0x69
    (.node 0xc1 .nil .nil) .nil) (.node 0x96 .nil .nil)) (.node 0x51 (.node 0x80 .nil .nil)
    (.node 0xab .nil .nil))) (.node 0x25 (.node 0x45 (.node 0x75 (.node 0xca .nil .nil) .nil)
    (.node 0xa0 .nil .nil)) (.node 0x5c (.node 0x8c .nil .nil) (.node 0xb6 .nil .nil))))))
  firsts := (.node 0x0 (.node 0xd (.node 0x1b (.node 0x24 (.node 0x38 .nil .nil) .nil)
    (.node 0x2c .nil .nil)) (.node 0x20 (.node 0x28 (.node 0x40 .nil .nil) .nil)
    (.node 0x32 .nil .nil))) (.node 0x11 (.node 0x1e (.node 0x26 (.node 0x3e .nil .nil) .nil)
    (.node 0x30 .nil .nil)) (.node 0x23 (.node 0x2a (.node 0x43 .nil .nil) .nil)
    (.node 0x36 .nil .nil))))

noncomputable def sig : FnSig := ⟨0x6c00807fc0f7ff, 0x6c00807fc0f7ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1] (.node [2, 2, 2, 1] (.node [2, 2, 1]
    (.node [2, 1] (.node [2, 2, 2, 2, 2, 1] .nil .nil) .nil) (.node [2, 2, 2, 1] .nil .nil))
    (.node [2, 2, 3] (.node [2, 2] (.node [2, 2, 2] .nil .nil) .nil)
    (.node [2, 2, 2, 1] .nil .nil))) (.node [2, 2, 2, 2, 2, 2, 2, 2, 3, 1] (.node [2, 2]
    (.node [2, 1] (.node [2, 0] .nil .nil) .nil) (.node [2, 1] .nil .nil)) (.node [0]
    (.node [2, 1] (.node [2, 3, 3, 3, 3, 3, 3] .nil .nil) .nil) (.node [2, 1] .nil .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f6fd (.node 0x6c00807fc02176 (.node 0x6c00807fc0ff7f (.node 0x6c00807fc067df
    (.node 0x6c00807fc027d7 .nil .nil) .nil) (.node 0x6c00807fc027d7 .nil .nil))
    (.node 0x6c00807fc0f77f (.node 0x6c00807fc0675e (.node 0x6c00807fc027d5 .nil .nil) .nil)
    (.node 0x6c00807fc027d7 .nil .nil))) (.node 0x6c00807fc02f76 (.node 0x6c00807fc0f73b
    (.node 0x6c00807fc067de (.node 0x6c00807fc027d6 .nil .nil) .nil)
    (.node 0x6c00807fc027d7 .nil .nil)) (.node 0x6c00807fc027d7 (.node 0x6c00807fc027d7
    (.node 0x6c00807fc027d7 .nil .nil) .nil) (.node 0x6c00807fc027d7 .nil .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 67) (addR64Imm8Effect (π.pc code 67) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (addR64Imm8Effect (π.pc code 67) 4 0x10) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 68) (popR64Effect (π.pc code 68) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 68) (popR64Effect (π.pc code 68) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 68) (ForAllInputs (DataPopPre (π.pc code 68))) (popR64Effect (π.pc code 68) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 69) (popR64Effect (π.pc code 69) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 69) (popR64Effect (π.pc code 69) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 69) (ForAllInputs (DataPopPre (π.pc code 69))) (popR64Effect (π.pc code 69) 2 12) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 70) (popR64Effect (π.pc code 70) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 70) (popR64Effect (π.pc code 70) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 70) (ForAllInputs (DataPopPre (π.pc code 70))) (popR64Effect (π.pc code 70) 2 14) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 71) (popR64Effect (π.pc code 71) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 71) (popR64Effect (π.pc code 71) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 71) (ForAllInputs (DataPopPre (π.pc code 71))) (popR64Effect (π.pc code 71) 2 15) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 72) (popR64Effect (π.pc code 72) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 72) (popR64Effect (π.pc code 72) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 72) (ForAllInputs (DataPopPre (π.pc code 72))) (popR64Effect (π.pc code 72) 1 5) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 73) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[70]
    (.letOp (n := 73) (.out (π.pc code 73) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 73) (ForAllInputs (DataRetPre (π.pc code 73))) (retEffect) (Reg.operands [.gpr 4] [])) #v[70]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 73), (5, 69), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 60), (13, 13), (14, 63), (15, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 75) (some ⟨72, by decide⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (movzxR32R8Effect (π.pc code 64) 3 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (movzxR32R8Effect (π.pc code 64) 3 0 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 65) (movzxR32R8Effect (π.pc code 65) 4 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (movzxR32R8Effect (π.pc code 65) 4 1 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 66) (subR32R32Effect (π.pc code 66) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[55, 57]
    (.letOp (n := 60) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (subR32R32Effect (π.pc code 66) 2 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[55, 57]
    (.terminate (.br ⟨.local 18, RegMap.args [(0, 59), (1, 57), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 62) (xorR32R32Effect (π.pc code 62) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (xorR32R32Effect (π.pc code 62) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 18, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 56) (movzxR32R16Effect (π.pc code 56) 3 7 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (movzxR32R16Effect (π.pc code 56) 3 7 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 57) (shrR32Effect (π.pc code 57) 3 7 8) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (shrR32Effect (π.pc code 57) 3 7 8) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 58) (movzxR32R16Effect (π.pc code 58) 3 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 58) (fun s => s.RIP = (π.pc code 58)) (movzxR32R16Effect (π.pc code 58) 3 0 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.out (π.pc code 59) (shrR32Effect (π.pc code 59) 3 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (shrR32Effect (π.pc code 59) 3 0 8) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 60) (cmpR16R16Effect (π.pc code 60) 3 0 7) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 7] []) (.flag .ZF)) #v[61, 57]
    (.letOp (n := 64) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (cmpR16R16Effect (π.pc code 60) 3 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[61, 57]
    (.letOp (n := 65) (.pure (condOp 5)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 17, RegMap.args [(0, 61), (1, 1), (2, 2), (4, 4), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (13, 13), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 16, RegMap.args [(0, 61), (1, 1), (2, 2), (4, 4), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (13, 13), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 54) (cmpR8R8Effect (π.pc code 54) 3 0 7) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 7] []) (.flag .ZF)) #v[0, 7]
    (.letOp (n := 56) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (cmpR8R8Effect (π.pc code 54) 3 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 17, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (13, 13), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (13, 13), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 50) (shrR32Effect (π.pc code 50) 3 7 16) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (shrR32Effect (π.pc code 50) 3 7 16) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 51) (shrR32Effect (π.pc code 51) 3 0 16) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (shrR32Effect (π.pc code 51) 3 0 16) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 52) (cmpR32R32Effect (π.pc code 52) 2 0 7) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 7] []) (.flag .ZF)) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (cmpR32R32Effect (π.pc code 52) 2 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[57, 55]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 16, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (13, 13), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 14, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (13, 13), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 48) (cmpR16R16Effect (π.pc code 48) 3 0 7) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 7] []) (.flag .ZF)) #v[0, 7]
    (.letOp (n := 56) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (cmpR16R16Effect (π.pc code 48) 3 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (13, 13), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (13, 13), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 44) (shrR64Effect (π.pc code 44) 4 7 32) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (shrR64Effect (π.pc code 44) 4 7 32) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 45) (shrR64Effect (π.pc code 45) 4 0 32) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (shrR64Effect (π.pc code 45) 4 0 32) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 46) (cmpR64R64Effect (π.pc code 46) 0 7) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 7] []) (.flag .ZF)) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (cmpR64R64Effect (π.pc code 46) 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[57, 55]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 16, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (13, 13), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 12, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (13, 13), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 42) (cmpR32R32Effect (π.pc code 42) 2 0 7) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 7] []) (.flag .ZF)) #v[0, 7]
    (.letOp (n := 56) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (cmpR32R32Effect (π.pc code 42) 2 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (13, 13), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (13, 13), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 40) (movR64R64Effect (π.pc code 40) 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (movR64R64Effect (π.pc code 40) 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 41) (movR64R64Effect (π.pc code 41) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (movR64R64Effect (π.pc code 41) 7 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.terminate (.br ⟨.local 10, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 38) (cmpR64R64Effect (π.pc code 38) 3 14) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 14] []) (.flag .ZF)) #v[3, 14]
    (.letOp (n := 56) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (cmpR64R64Effect (π.pc code 38) 3 14) (Reg.operands [.gpr 3, .gpr 14] [])) #v[3, 14]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 16, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (13, 13), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 9, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (13, 13), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 36) (cmpR64R64Effect (π.pc code 36) 0 7) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 7] []) (.flag .ZF)) #v[0, 7]
    (.letOp (n := 56) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (cmpR64R64Effect (π.pc code 36) 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (13, 13), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (13, 13), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b6 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 18, RegMap.args (entryMap (live 6)) 55⟩)

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 32) (andR32Imm8Effect (π.pc code 32) 3 1 0xf) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (andR32Imm8Effect (π.pc code 32) 3 1 0xf) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 33) (leaR64Effect (π.pc code 33) 7 (.base 5 (.d8 0xd8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (leaR64Effect (π.pc code 33) 7 (.base 5 (.d8 0xd8))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 34) (callEffect (fun _ => (π.sym "f_406820")) (π.pc code 35)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 34) (ForAllInputs (DataPushPre (π.pc code 34))) (callEffect (fun _ => (π.sym "f_406820")) (π.pc code 35)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 35⟩) #v[]
    (.terminate (.call ⟨.fn "f_406820", RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 30) (movR64R64Effect (π.pc code 30) 2 10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 10] []) (.reg (.gpr 2))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (movR64R64Effect (π.pc code 30) 2 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.out (π.pc code 31) (movR64R64Effect (π.pc code 31) 6 9) (EffectPart.reads (.reg (.gpr 6)) [.gpr 9] []) (.reg (.gpr 6))) #v[9]
    (.letOp (n := 58) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (movR64R64Effect (π.pc code 31) 6 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (addR64Imm8Effect (π.pc code 27) 11 0x10) (EffectPart.reads (.reg (.gpr 11)) [.gpr 11] []) (.reg (.gpr 11))) #v[11]
    (.letOp (n := 56) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (addR64Imm8Effect (π.pc code 27) 11 0x10) (Reg.operands [.gpr 11] [])) #v[11]
    (.letOp (n := 57) (.out (π.pc code 28) (cmpR64R64Effect (π.pc code 28) 8 11) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 11] []) (.flag .ZF)) #v[8, 55]
    (.letOp (n := 58) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (cmpR64R64Effect (π.pc code 28) 8 11) (Reg.operands [.gpr 8, .gpr 11] [])) #v[8, 55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (movR64M64Effect (π.pc code 17) 0 (.sib 6 (some 11) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6, .gpr 11] []) (.reg (.gpr 0))) #v[6, 11]
    (.letOp (n := 56) (.exec (π.pc code 17) (ForAllInputs (DataLoadPre (π.pc code 17) (fun s => AddrMode.addr (.sib 6 (some 11) 0 .none) s ((π.pc code 17) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 17) 0 (.sib 6 (some 11) 0 .none)) (Reg.operands [.gpr 6, .gpr 11] [])) #v[6, 11]
    (.letOp (n := 57) (.out (π.pc code 18) (movR64M64Effect (π.pc code 18) 3 (.sib 6 (some 11) 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 6, .gpr 11] []) (.reg (.gpr 3))) #v[6, 11]
    (.letOp (n := 58) (.exec (π.pc code 18) (ForAllInputs (DataLoadPre (π.pc code 18) (fun s => AddrMode.addr (.sib 6 (some 11) 0 (.d8 0x8)) s ((π.pc code 18) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 18) 3 (.sib 6 (some 11) 0 (.d8 0x8))) (Reg.operands [.gpr 6, .gpr 11] [])) #v[6, 11]
    (.letOp (n := 59) (.out (π.pc code 19) (movR64M64Effect (π.pc code 19) 7 (.sib 2 (some 11) 0 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 2, .gpr 11] []) (.reg (.gpr 7))) #v[2, 11]
    (.letOp (n := 60) (.exec (π.pc code 19) (ForAllInputs (DataLoadPre (π.pc code 19) (fun s => AddrMode.addr (.sib 2 (some 11) 0 .none) s ((π.pc code 19) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 19) 7 (.sib 2 (some 11) 0 .none)) (Reg.operands [.gpr 2, .gpr 11] [])) #v[2, 11]
    (.letOp (n := 61) (.out (π.pc code 20) (movR64M64Effect (π.pc code 20) 14 (.sib 2 (some 11) 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 2, .gpr 11] []) (.reg (.gpr 14))) #v[2, 11]
    (.letOp (n := 62) (.exec (π.pc code 20) (ForAllInputs (DataLoadPre (π.pc code 20) (fun s => AddrMode.addr (.sib 2 (some 11) 0 (.d8 0x8)) s ((π.pc code 20) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 20) 14 (.sib 2 (some 11) 0 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 11] [])) #v[2, 11]
    (.letOp (n := 63) (.out (π.pc code 21) (movR64R64Effect (π.pc code 21) 15 3) (EffectPart.reads (.reg (.gpr 15)) [.gpr 3] []) (.reg (.gpr 15))) #v[57]
    (.letOp (n := 64) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR64R64Effect (π.pc code 21) 15 3) (Reg.operands [.gpr 3] [])) #v[57]
    (.letOp (n := 65) (.out (π.pc code 22) (xorR64R64Effect (π.pc code 22) 15 14) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 14] []) (.reg (.gpr 15))) #v[63, 61]
    (.letOp (n := 66) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (xorR64R64Effect (π.pc code 22) 15 14) (Reg.operands [.gpr 15, .gpr 14] [])) #v[63, 61]
    (.letOp (n := 67) (.out (π.pc code 23) (movR64R64Effect (π.pc code 23) 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 0] []) (.reg (.gpr 12))) #v[55]
    (.letOp (n := 68) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (movR64R64Effect (π.pc code 23) 12 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 69) (.out (π.pc code 24) (xorR64R64Effect (π.pc code 24) 12 7) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 7] []) (.reg (.gpr 12))) #v[67, 59]
    (.letOp (n := 70) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (xorR64R64Effect (π.pc code 24) 12 7) (Reg.operands [.gpr 12, .gpr 7] [])) #v[67, 59]
    (.letOp (n := 71) (.out (π.pc code 25) (orR64R64Effect (π.pc code 25) 12 15) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 15] []) (.reg (.gpr 12))) #v[69, 65]
    (.letOp (n := 72) (.out (π.pc code 25) (orR64R64Effect (π.pc code 25) 12 15) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 15] []) (.flag .ZF)) #v[69, 65]
    (.letOp (n := 73) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (orR64R64Effect (π.pc code 25) 12 15) (Reg.operands [.gpr 12, .gpr 15] [])) #v[69, 65]
    (.letOp (n := 74) (.pure (condOp 5)) #v[72]
    (.terminate (.condBr (Fin.last 74) ⟨.local 7, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 57), (4, 4), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 71), (13, 13), (14, 61), (15, 65), (19, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩ ⟨.local 3, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 57), (4, 4), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 71), (13, 13), (14, 61), (15, 65), (19, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩)))))))))))))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (leaR64Effect (π.pc code 13) 9 (.sib 6 (some 8) 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 6, .gpr 8] []) (.reg (.gpr 9))) #v[6, 8]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (leaR64Effect (π.pc code 13) 9 (.sib 6 (some 8) 0 .none)) (Reg.operands [.gpr 6, .gpr 8] [])) #v[6, 8]
    (.letOp (n := 57) (.out (π.pc code 14) (leaR64Effect (π.pc code 14) 10 (.sib 2 (some 8) 0 .none)) (EffectPart.reads (.reg (.gpr 10)) [.gpr 2, .gpr 8] []) (.reg (.gpr 10))) #v[2, 8]
    (.letOp (n := 58) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (leaR64Effect (π.pc code 14) 10 (.sib 2 (some 8) 0 .none)) (Reg.operands [.gpr 2, .gpr 8] [])) #v[2, 8]
    (.letOp (n := 59) (.out (π.pc code 15) (xorR32R32Effect (π.pc code 15) 3 11 11) (EffectPart.reads (.reg (.gpr 11)) [] []) (.reg (.gpr 11))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (xorR32R32Effect (π.pc code 15) 3 11 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (fun _ => nopEffect (π.pc code 16) 4) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 2, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 57), (11, 59), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[4, 5]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[4, 5]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 5 4) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 5 4) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[55, 15]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[59, 14]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[59, 14]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[61, 12]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[61, 12]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[63, 3]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[63, 3]
    (.letOp (n := 67) (.out (π.pc code 6) (subR64Imm8Effect (π.pc code 6) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (subR64Imm8Effect (π.pc code 6) 4 0x10) (Reg.operands [.gpr 4] [])) #v[65]
    (.letOp (n := 69) (.out (π.pc code 7) (movR64R64Effect (π.pc code 7) 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR64R64Effect (π.pc code 7) 1 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 71) (.out (π.pc code 8) (movR64R64Effect (π.pc code 8) 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR64R64Effect (π.pc code 8) 2 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 73) (.out (π.pc code 9) (movR64R64Effect (π.pc code 9) 6 7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[7]
    (.letOp (n := 74) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR64R64Effect (π.pc code 9) 6 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 75) (.out (π.pc code 10) (movR64R64Effect (π.pc code 10) 8 1) (EffectPart.reads (.reg (.gpr 8)) [.gpr 1] []) (.reg (.gpr 8))) #v[69]
    (.letOp (n := 76) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (movR64R64Effect (π.pc code 10) 8 1) (Reg.operands [.gpr 1] [])) #v[69]
    (.letOp (n := 77) (.out (π.pc code 11) (andR64Imm8Effect (π.pc code 11) 8 0xf0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[75]
    (.letOp (n := 78) (.out (π.pc code 11) (andR64Imm8Effect (π.pc code 11) 8 0xf0) (EffectPart.reads (.flag .ZF) [.gpr 8] []) (.flag .ZF)) #v[75]
    (.letOp (n := 79) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (andR64Imm8Effect (π.pc code 11) 8 0xf0) (Reg.operands [.gpr 8] [])) #v[75]
    (.letOp (n := 80) (.pure (condOp 4)) #v[78]
    (.terminate (.condBr (Fin.last 80) ⟨.local 5, RegMap.args [(0, 0), (1, 69), (2, 71), (3, 3), (4, 67), (5, 57), (6, 73), (7, 7), (8, 77), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 78), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 81⟩ ⟨.local 1, RegMap.args [(0, 0), (1, 69), (2, 71), (3, 3), (4, 67), (5, 57), (6, 73), (7, 7), (8, 77), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 78), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 81⟩)))))))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) .nil .nil) .nil) (.node
    (b11 π) .nil .nil)) (.node (b5 π) (.node (b9 π) (.node (b17 π) .nil .nil) .nil) (.node
    (b13 π) .nil .nil))) (.node (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) .nil .nil) .nil)
    (.node (b12 π) .nil .nil)) (.node (b6 π) (.node (b10 π) (.node (b18 π) .nil .nil) .nil) (.node
    (b14 π) .nil .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"f_406720", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x406720 : Nat := 0
noncomputable abbrev block_0x406741 : Nat := 1
noncomputable abbrev block_0x406750 : Nat := 2
noncomputable abbrev block_0x406773 : Nat := 3
noncomputable abbrev block_0x40677c : Nat := 4
noncomputable abbrev block_0x406782 : Nat := 5
noncomputable abbrev block_0x40678e : Nat := 6
noncomputable abbrev block_0x406790 : Nat := 7
noncomputable abbrev block_0x406795 : Nat := 8
noncomputable abbrev block_0x40679a : Nat := 9
noncomputable abbrev block_0x4067a0 : Nat := 10
noncomputable abbrev block_0x4067a4 : Nat := 11
noncomputable abbrev block_0x4067b1 : Nat := 12
noncomputable abbrev block_0x4067b6 : Nat := 13
noncomputable abbrev block_0x4067c0 : Nat := 14
noncomputable abbrev block_0x4067c5 : Nat := 15
noncomputable abbrev block_0x4067d6 : Nat := 16
noncomputable abbrev block_0x4067da : Nat := 17
noncomputable abbrev block_0x4067e3 : Nat := 18

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 19 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 19 (by kernel_decide)

end ProvableZdr.Gate.Img.Fn.f_406720
