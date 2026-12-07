/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Bswap
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Inc
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Rol
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Gate.Img.Fn.f_406410

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x40, 0xC0, 0xE6, 0x05, 0x48, 0x83, 0xFA, 0x18, 0x73, 0x0D, 0x48, 0x8B, 0x4F, 0x10, 0x48, 0x3B,
    0x4F, 0x08, 0x72, 0x6A, 0x31, 0xC0, 0xC3, 0x48, 0x81, 0xFA, 0x00, 0x01, 0x00, 0x00, 0x73, 0x28,
    0x4C, 0x8B, 0x47, 0x10, 0x31, 0xC0, 0x49, 0x83, 0xF8, 0xFD, 0x77, 0x65, 0x49, 0x8D, 0x48, 0x02,
    0x48, 0x3B, 0x4F, 0x08, 0x77, 0x5B, 0x40, 0x80, 0xCE, 0x18, 0x48, 0x8B, 0x07, 0x42, 0x88, 0x34,
    0x00, 0x42, 0x88, 0x54, 0x00, 0x01, 0xEB, 0x43, 0x48, 0x81, 0xFA, 0x00, 0x00, 0x01, 0x00, 0x73,
    0x41, 0x4C, 0x8B, 0x47, 0x10, 0x31, 0xC0, 0x49, 0x83, 0xF8, 0xFC, 0x77, 0x34, 0x49, 0x8D, 0x48,
    0x03, 0x48, 0x3B, 0x4F, 0x08, 0x77, 0x2A, 0x66, 0xC1, 0xC2, 0x08, 0x40, 0x80, 0xCE, 0x19, 0x48,
    0x8B, 0x07, 0x42, 0x88, 0x34, 0x00, 0x66, 0x42, 0x89, 0x54, 0x00, 0x01, 0xEB, 0x0D, 0x40, 0x08,
    0xD6, 0x48, 0x8B, 0x07, 0x40, 0x88, 0x34, 0x08, 0x48, 0xFF, 0xC1, 0x48, 0x89, 0x4F, 0x10, 0xB0,
    0xFF, 0xC3, 0x48, 0x89, 0xD0, 0x48, 0xC1, 0xE8, 0x20, 0x75, 0x2A, 0x4C, 0x8B, 0x47, 0x10, 0x31,
    0xC0, 0x49, 0x83, 0xF8, 0xFA, 0x77, 0xEA, 0x49, 0x8D, 0x48, 0x05, 0x48, 0x3B, 0x4F, 0x08, 0x77,
    0xE0, 0x40, 0x80, 0xCE, 0x1A, 0x0F, 0xCA, 0x48, 0x8B, 0x07, 0x42, 0x88, 0x34, 0x00, 0x42, 0x89,
    0x54, 0x00, 0x01, 0xEB, 0xC6, 0x4C, 0x8B, 0x4F, 0x08, 0x48, 0x8B, 0x4F, 0x10, 0x4C, 0x39, 0xC9,
    0x72, 0x03, 0x31, 0xC0, 0xC3, 0x48, 0x8D, 0x41, 0x01, 0x40, 0x80, 0xCE, 0x1B, 0x4C, 0x8B, 0x07,
    0x41, 0x88, 0x34, 0x08, 0x48, 0x89, 0x47, 0x10, 0x48, 0x83, 0xE9, 0xF7, 0x40, 0x0F, 0x93, 0xC6,
    0x4C, 0x39, 0xC9, 0x41, 0x0F, 0x97, 0xC1, 0x41, 0x08, 0xF1, 0x74, 0x03, 0x31, 0xC0, 0xC3, 0x48,
    0x0F, 0xCA, 0x49, 0x89, 0x14, 0x00, 0xEB, 0x83]
  instrs := [(0x0, 4), (0x4, 4), (0x8, 2), (0xa, 4), (0xe, 4), (0x12, 2), (0x14, 2), (0x16, 1),
    (0x17, 7), (0x1e, 2), (0x20, 4), (0x24, 2), (0x26, 4), (0x2a, 2), (0x2c, 4), (0x30, 4),
    (0x34, 2), (0x36, 4), (0x3a, 3), (0x3d, 4), (0x41, 5), (0x46, 2), (0x48, 7), (0x4f, 2),
    (0x51, 4), (0x55, 2), (0x57, 4), (0x5b, 2), (0x5d, 4), (0x61, 4), (0x65, 2), (0x67, 4),
    (0x6b, 4), (0x6f, 3), (0x72, 4), (0x76, 6), (0x7c, 2), (0x7e, 3), (0x81, 3), (0x84, 4),
    (0x88, 3), (0x8b, 4), (0x8f, 2), (0x91, 1), (0x92, 3), (0x95, 4), (0x99, 2), (0x9b, 4),
    (0x9f, 2), (0xa1, 4), (0xa5, 2), (0xa7, 4), (0xab, 4), (0xaf, 2), (0xb1, 4), (0xb5, 2),
    (0xb7, 3), (0xba, 4), (0xbe, 5), (0xc3, 2), (0xc5, 4), (0xc9, 4), (0xcd, 3), (0xd0, 2),
    (0xd2, 2), (0xd4, 1), (0xd5, 4), (0xd9, 4), (0xdd, 3), (0xe0, 4), (0xe4, 4), (0xe8, 4),
    (0xec, 4), (0xf0, 3), (0xf3, 4), (0xf7, 3), (0xfa, 2), (0xfc, 2), (0xfe, 1), (0xff, 3),
    (0x102, 4), (0x106, 2)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x4 (.node 0xa (.node 0x16 (.node 0x30 (.node 0x67
    (.node 0xd0 .nil .nil) .nil) (.node 0x9b (.node 0xff .nil .nil) .nil)) (.node 0x4f (.node 0x84
    (.node 0xe8 .nil .nil) .nil) (.node 0xb5 .nil .nil))) (.node 0x24 (.node 0x3d (.node 0x76
    (.node 0xd9 .nil .nil) .nil) (.node 0xa7 .nil .nil)) (.node 0x5b (.node 0x91
    (.node 0xf7 .nil .nil) .nil) (.node 0xc3 .nil .nil)))) (.node 0x12 (.node 0x1e (.node 0x36
    (.node 0x6f (.node 0xd4 .nil .nil) .nil) (.node 0xa1 (.node 0x106 .nil .nil) .nil))
    (.node 0x55 (.node 0x8b (.node 0xf0 .nil .nil) .nil) (.node 0xba .nil .nil))) (.node 0x2a
    (.node 0x46 (.node 0x7e (.node 0xe0 .nil .nil) .nil) (.node 0xaf .nil .nil)) (.node 0x61
    (.node 0x95 (.node 0xfc .nil .nil) .nil) (.node 0xc9 .nil .nil))))) (.node 0x8 (.node 0xe
    (.node 0x17 (.node 0x34 (.node 0x6b (.node 0xd2 .nil .nil) .nil) (.node 0x9f
    (.node 0x102 .nil .nil) .nil)) (.node 0x51 (.node 0x88 (.node 0xec .nil .nil) .nil)
    (.node 0xb7 .nil .nil))) (.node 0x26 (.node 0x41 (.node 0x7c (.node 0xdd .nil .nil) .nil)
    (.node 0xab .nil .nil)) (.node 0x5d (.node 0x92 (.node 0xfa .nil .nil) .nil)
    (.node 0xc5 .nil .nil)))) (.node 0x14 (.node 0x20 (.node 0x3a (.node 0x72
    (.node 0xd5 .nil .nil) .nil) (.node 0xa5 .nil .nil)) (.node 0x57 (.node 0x8f
    (.node 0xf3 .nil .nil) .nil) (.node 0xbe .nil .nil))) (.node 0x2c (.node 0x48 (.node 0x81
    (.node 0xe4 .nil .nil) .nil) (.node 0xb1 .nil .nil)) (.node 0x65 (.node 0x99
    (.node 0xfe .nil .nil) .nil) (.node 0xcd .nil .nil))))))
  firsts := (.node 0x0 (.node 0x3 (.node 0x8 (.node 0x16 (.node 0x2f .nil .nil) .nil) (.node 0x25
    (.node 0x40 .nil .nil) .nil)) (.node 0xe (.node 0x1c (.node 0x36 .nil .nil) .nil) (.node 0x2b
    (.node 0x4d .nil .nil) .nil))) (.node 0x6 (.node 0xa (.node 0x18 (.node 0x33 .nil .nil) .nil)
    (.node 0x29 (.node 0x42 .nil .nil) .nil)) (.node 0x11 (.node 0x1f (.node 0x3c .nil .nil) .nil)
    (.node 0x2c (.node 0x4f .nil .nil) .nil))))

noncomputable def sig : FnSig := ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 1] (.node [2, 2, 1] (.node [2, 1] (.node [2, 1]
    (.node [2, 2, 3, 1] .nil .nil) .nil) (.node [2, 2, 1, 2] (.node [2, 3] .nil .nil) .nil))
    (.node [2, 3, 1] (.node [2, 3, 1] (.node [2, 2, 2, 1, 1, 0] .nil .nil) .nil) (.node [3]
    (.node [2, 3] .nil .nil) .nil))) (.node [2, 3] (.node [2, 2, 3, 1] (.node [2, 2, 3, 1]
    (.node [2, 3, 1] .nil .nil) .nil) (.node [1, 2]
    (.node [2, 2, 2, 1, 1, 3, 2, 3, 2, 3, 1] .nil .nil) .nil)) (.node [2, 2, 1, 1, 0]
    (.node [2, 2, 2, 1, 1, 0] (.node [2, 2, 2, 1] .nil .nil) .nil) (.node [2, 2, 1]
    (.node [2, 1, 0] .nil .nil) .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0fffe (.node 0x6c00807fc0fffc (.node 0x6c00807fc0fffe (.node 0x6c00807fc0fffe
    (.node 0x6c00807fc0fefe .nil .nil) .nil) (.node 0x6c00807fc0fffe
    (.node 0x6c00807fc0fffe .nil .nil) .nil)) (.node 0x6c00807fc0fffd (.node 0x6c00807fc0fffd
    (.node 0x6c00807fc0fffe .nil .nil) .nil) (.node 0x6c00807fc0ffff
    (.node 0x6c00807fc0fffe .nil .nil) .nil))) (.node 0x6c00807fc0fffe (.node 0x6c00807fc0fefe
    (.node 0x6c00807fc0fefe (.node 0x6c00807fc0fffd .nil .nil) .nil) (.node 0x6c00807fc0ffff
    (.node 0x6c00807fc0fefe .nil .nil) .nil)) (.node 0x6c00807fc0fffe (.node 0x6c00807fc0fffe
    (.node 0x6c00807fc0fdfc .nil .nil) .nil) (.node 0x6c00807fc0fffe
    (.node 0x6c00807fc0ffff .nil .nil) .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 79) (bswapR64Effect (π.pc code 79) 3 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (bswapR64Effect (π.pc code 79) 3 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 80) (ForAllInputs (DataStorePre (π.pc code 80) (fun s => AddrMode.addr (.sib 8 (some 0) 0 .none) s ((π.pc code 80) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 80) 2 (.sib 8 (some 0) 0 .none)) (Reg.operands [.gpr 2, .gpr 8, .gpr 0] [])) #v[55, 8, 0]
    (.terminate (.br ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 77) (xorR32R32Effect (π.pc code 77) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (xorR32R32Effect (π.pc code 77) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 78) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 78) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 78) (ForAllInputs (DataRetPre (π.pc code 78))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 66) (leaR64Effect (π.pc code 66) 0 (.base 1 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (leaR64Effect (π.pc code 66) 0 (.base 1 (.d8 0x1))) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 67) (orR8Imm8Effect (π.pc code 67) 4 6 0x1b) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (orR8Imm8Effect (π.pc code 67) 4 6 0x1b) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 68) (movR64M64Effect (π.pc code 68) 8 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 7] []) (.reg (.gpr 8))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 68) (ForAllInputs (DataLoadPre (π.pc code 68) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 68) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 68) 8 (.base 7 .none)) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.exec (π.pc code 69) (ForAllInputs (DataStorePre (π.pc code 69) (fun s => AddrMode.addr (.sib 8 (some 1) 0 .none) s ((π.pc code 69) + BitVec.ofNat 64 4)) 1)) (movM8R8Effect (π.pc code 69) 4 6 (.sib 8 (some 1) 0 .none)) (Reg.operands [.gpr 6, .gpr 8, .gpr 1] [])) #v[57, 59, 1]
    (.letOp (n := 62) (.exec (π.pc code 70) (ForAllInputs (DataStorePre (π.pc code 70) (fun s => AddrMode.addr (.base 7 (.d8 0x10)) s ((π.pc code 70) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 70) 0 (.base 7 (.d8 0x10))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 63) (.out (π.pc code 71) (subR64Imm8Effect (π.pc code 71) 1 0xf7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 64) (.out (π.pc code 71) (subR64Imm8Effect (π.pc code 71) 1 0xf7) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[1]
    (.letOp (n := 65) (.exec (π.pc code 71) (fun s => s.RIP = (π.pc code 71)) (subR64Imm8Effect (π.pc code 71) 1 0xf7) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 66) (.out (π.pc code 72) (atFlags (condHolds 3) (setccR8Effect (π.pc code 72) 4 6)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF]) (.reg (.gpr 6))) #v[57, 64]
    (.letOp (n := 67) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (atFlags (condHolds 3) (setccR8Effect (π.pc code 72) 4 6)) (Reg.operands [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF])) #v[57, 64]
    (.letOp (n := 68) (.out (π.pc code 73) (cmpR64R64Effect (π.pc code 73) 1 9) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 9] []) (.flag .CF)) #v[63, 9]
    (.letOp (n := 69) (.out (π.pc code 73) (cmpR64R64Effect (π.pc code 73) 1 9) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 9] []) (.flag .ZF)) #v[63, 9]
    (.letOp (n := 70) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (cmpR64R64Effect (π.pc code 73) 1 9) (Reg.operands [.gpr 1, .gpr 9] [])) #v[63, 9]
    (.letOp (n := 71) (.out (π.pc code 74) (atFlags (condHolds 7) (setccR8Effect (π.pc code 74) 4 9)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF]) (.reg (.gpr 9))) #v[9, 68, 69]
    (.letOp (n := 72) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (atFlags (condHolds 7) (setccR8Effect (π.pc code 74) 4 9)) (Reg.operands [.gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF])) #v[9, 68, 69]
    (.letOp (n := 73) (.out (π.pc code 75) (orR8R8Effect (π.pc code 75) 3 9 6) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 6] []) (.reg (.gpr 9))) #v[71, 66]
    (.letOp (n := 74) (.out (π.pc code 75) (orR8R8Effect (π.pc code 75) 3 9 6) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 6] []) (.flag .ZF)) #v[71, 66]
    (.letOp (n := 75) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (orR8R8Effect (π.pc code 75) 3 9 6) (Reg.operands [.gpr 9, .gpr 6] [])) #v[71, 66]
    (.letOp (n := 76) (.pure (condOp 4)) #v[74]
    (.terminate (.condBr (Fin.last 76) ⟨.local 22, RegMap.args [(0, 55), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 66), (7, 7), (8, 59), (9, 73), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩ ⟨.local 21, RegMap.args [(0, 55), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 66), (7, 7), (8, 59), (9, 73), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩)))))))))))))))))))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (xorR32R32Effect (π.pc code 64) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (xorR32R32Effect (π.pc code 64) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 65) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 65) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 65) (ForAllInputs (DataRetPre (π.pc code 65))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 60) (movR64M64Effect (π.pc code 60) 9 (.base 7 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 7] []) (.reg (.gpr 9))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 60) (ForAllInputs (DataLoadPre (π.pc code 60) (fun s => AddrMode.addr (.base 7 (.d8 0x8)) s ((π.pc code 60) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 60) 9 (.base 7 (.d8 0x8))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 61) (movR64M64Effect (π.pc code 61) 1 (.base 7 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 61) (ForAllInputs (DataLoadPre (π.pc code 61) (fun s => AddrMode.addr (.base 7 (.d8 0x10)) s ((π.pc code 61) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 61) 1 (.base 7 (.d8 0x10))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 62) (cmpR64R64Effect (π.pc code 62) 1 9) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 9] []) (.flag .CF)) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (cmpR64R64Effect (π.pc code 62) 1 9) (Reg.operands [.gpr 1, .gpr 9] [])) #v[57, 55]
    (.letOp (n := 61) (.pure (condOp 2)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 20, RegMap.args [(1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 19, RegMap.args [(1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 54) (orR8Imm8Effect (π.pc code 54) 4 6 0x1a) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (orR8Imm8Effect (π.pc code 54) 4 6 0x1a) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 55) (bswapR32Effect (π.pc code 55) 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (bswapR32Effect (π.pc code 55) 2 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 56) (movR64M64Effect (π.pc code 56) 0 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 56) (ForAllInputs (DataLoadPre (π.pc code 56) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 56) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 56) 0 (.base 7 .none)) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.exec (π.pc code 57) (ForAllInputs (DataStorePre (π.pc code 57) (fun s => AddrMode.addr (.sib 0 (some 8) 0 .none) s ((π.pc code 57) + BitVec.ofNat 64 4)) 1)) (movM8R8Effect (π.pc code 57) 4 6 (.sib 0 (some 8) 0 .none)) (Reg.operands [.gpr 6, .gpr 0, .gpr 8] [])) #v[55, 59, 8]
    (.letOp (n := 62) (.exec (π.pc code 58) (ForAllInputs (DataStorePre (π.pc code 58) (fun s => AddrMode.addr (.sib 0 (some 8) 0 (.d8 0x1)) s ((π.pc code 58) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 58) 2 (.sib 0 (some 8) 0 (.d8 0x1))) (Reg.operands [.gpr 2, .gpr 0, .gpr 8] [])) #v[57, 59, 8]
    (.terminate (.br ⟨.local 12, RegMap.args [(0, 59), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 51) (leaR64Effect (π.pc code 51) 1 (.base 8 (.d8 0x5))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 8] []) (.reg (.gpr 1))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (leaR64Effect (π.pc code 51) 1 (.base 8 (.d8 0x5))) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 52) (cmpR64M64Effect (π.pc code 52) 1 (.base 7 (.d8 0x8))) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 7] []) (.flag .CF)) #v[55, 7]
    (.letOp (n := 58) (.out (π.pc code 52) (cmpR64M64Effect (π.pc code 52) 1 (.base 7 (.d8 0x8))) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 7] []) (.flag .ZF)) #v[55, 7]
    (.letOp (n := 59) (.exec (π.pc code 52) (ForAllInputs (DataLoadPre (π.pc code 52) (fun s => AddrMode.addr (.base 7 (.d8 0x8)) s ((π.pc code 52) + BitVec.ofNat 64 4)) 8)) (cmpR64M64Effect (π.pc code 52) 1 (.base 7 (.d8 0x8))) (Reg.operands [.gpr 1, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 13, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 17, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 47) (movR64M64Effect (π.pc code 47) 8 (.base 7 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 7] []) (.reg (.gpr 8))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 47) (ForAllInputs (DataLoadPre (π.pc code 47) (fun s => AddrMode.addr (.base 7 (.d8 0x10)) s ((π.pc code 47) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 47) 8 (.base 7 (.d8 0x10))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 48) (xorR32R32Effect (π.pc code 48) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (xorR32R32Effect (π.pc code 48) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 49) (cmpR64Imm8Effect (π.pc code 49) 8 0xfa) (EffectPart.reads (.flag .CF) [.gpr 8] []) (.flag .CF)) #v[55]
    (.letOp (n := 60) (.out (π.pc code 49) (cmpR64Imm8Effect (π.pc code 49) 8 0xfa) (EffectPart.reads (.flag .ZF) [.gpr 8] []) (.flag .ZF)) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (cmpR64Imm8Effect (π.pc code 49) 8 0xfa) (Reg.operands [.gpr 8] [])) #v[55]
    (.letOp (n := 62) (.pure (condOp 7)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 13, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 16, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 44) (movR64R64Effect (π.pc code 44) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (movR64R64Effect (π.pc code 44) 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 45) (shrR64Effect (π.pc code 45) 4 0 32) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (shrR64Effect (π.pc code 45) 4 0 32) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 18, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 15, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 43) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 43) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 43) (ForAllInputs (DataRetPre (π.pc code 43))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 41) (ForAllInputs (DataStorePre (π.pc code 41) (fun s => AddrMode.addr (.base 7 (.d8 0x10)) s ((π.pc code 41) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 41) 1 (.base 7 (.d8 0x10))) (Reg.operands [.gpr 1, .gpr 7] [])) #v[1, 7]
    (.letOp (n := 56) (.out (π.pc code 42) (movR8Imm8Effect (π.pc code 42) 2 0 0xff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (movR8Imm8Effect (π.pc code 42) 2 0 0xff) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 37) (orR8R8Effect (π.pc code 37) 3 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 2] []) (.reg (.gpr 6))) #v[6, 2]
    (.letOp (n := 56) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (orR8R8Effect (π.pc code 37) 3 6 2) (Reg.operands [.gpr 6, .gpr 2] [])) #v[6, 2]
    (.letOp (n := 57) (.out (π.pc code 38) (movR64M64Effect (π.pc code 38) 0 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 38) (ForAllInputs (DataLoadPre (π.pc code 38) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 38) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 38) 0 (.base 7 .none)) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.exec (π.pc code 39) (ForAllInputs (DataStorePre (π.pc code 39) (fun s => AddrMode.addr (.sib 0 (some 1) 0 .none) s ((π.pc code 39) + BitVec.ofNat 64 4)) 1)) (movM8R8Effect (π.pc code 39) 4 6 (.sib 0 (some 1) 0 .none)) (Reg.operands [.gpr 6, .gpr 0, .gpr 1] [])) #v[55, 57, 1]
    (.letOp (n := 60) (.out (π.pc code 40) (incR64Effect (π.pc code 40) 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 61) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (incR64Effect (π.pc code 40) 1) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[1]
    (.terminate (.br ⟨.local 12, RegMap.args [(0, 57), (1, 60), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (rolR16Effect (π.pc code 31) 4 2 8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (rolR16Effect (π.pc code 31) 4 2 8) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 32) (orR8Imm8Effect (π.pc code 32) 4 6 0x19) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (orR8Imm8Effect (π.pc code 32) 4 6 0x19) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 33) (movR64M64Effect (π.pc code 33) 0 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 33) (ForAllInputs (DataLoadPre (π.pc code 33) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 33) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 33) 0 (.base 7 .none)) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.exec (π.pc code 34) (ForAllInputs (DataStorePre (π.pc code 34) (fun s => AddrMode.addr (.sib 0 (some 8) 0 .none) s ((π.pc code 34) + BitVec.ofNat 64 4)) 1)) (movM8R8Effect (π.pc code 34) 4 6 (.sib 0 (some 8) 0 .none)) (Reg.operands [.gpr 6, .gpr 0, .gpr 8] [])) #v[57, 59, 8]
    (.letOp (n := 62) (.exec (π.pc code 35) (ForAllInputs (DataStorePre (π.pc code 35) (fun s => AddrMode.addr (.sib 0 (some 8) 0 (.d8 0x1)) s ((π.pc code 35) + BitVec.ofNat 64 6)) 2)) (movM16R16Effect (π.pc code 35) 6 2 (.sib 0 (some 8) 0 (.d8 0x1))) (Reg.operands [.gpr 2, .gpr 0, .gpr 8] [])) #v[55, 59, 8]
    (.terminate (.br ⟨.local 12, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 28) (leaR64Effect (π.pc code 28) 1 (.base 8 (.d8 0x3))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 8] []) (.reg (.gpr 1))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (leaR64Effect (π.pc code 28) 1 (.base 8 (.d8 0x3))) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 29) (cmpR64M64Effect (π.pc code 29) 1 (.base 7 (.d8 0x8))) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 7] []) (.flag .CF)) #v[55, 7]
    (.letOp (n := 58) (.out (π.pc code 29) (cmpR64M64Effect (π.pc code 29) 1 (.base 7 (.d8 0x8))) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 7] []) (.flag .ZF)) #v[55, 7]
    (.letOp (n := 59) (.exec (π.pc code 29) (ForAllInputs (DataLoadPre (π.pc code 29) (fun s => AddrMode.addr (.base 7 (.d8 0x8)) s ((π.pc code 29) + BitVec.ofNat 64 4)) 8)) (cmpR64M64Effect (π.pc code 29) 1 (.base 7 (.d8 0x8))) (Reg.operands [.gpr 1, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 13, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 24) (movR64M64Effect (π.pc code 24) 8 (.base 7 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 7] []) (.reg (.gpr 8))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 24) (ForAllInputs (DataLoadPre (π.pc code 24) (fun s => AddrMode.addr (.base 7 (.d8 0x10)) s ((π.pc code 24) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 24) 8 (.base 7 (.d8 0x10))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 25) (xorR32R32Effect (π.pc code 25) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (xorR32R32Effect (π.pc code 25) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 26) (cmpR64Imm8Effect (π.pc code 26) 8 0xfc) (EffectPart.reads (.flag .CF) [.gpr 8] []) (.flag .CF)) #v[55]
    (.letOp (n := 60) (.out (π.pc code 26) (cmpR64Imm8Effect (π.pc code 26) 8 0xfc) (EffectPart.reads (.flag .ZF) [.gpr 8] []) (.flag .ZF)) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (cmpR64Imm8Effect (π.pc code 26) 8 0xfc) (Reg.operands [.gpr 8] [])) #v[55]
    (.letOp (n := 62) (.pure (condOp 7)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 13, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 9, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 22) (cmpR64Imm32Effect (π.pc code 22) 2 0x10000) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (cmpR64Imm32Effect (π.pc code 22) 2 0x10000) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.pure (condOp 3)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 14, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 8, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (orR8Imm8Effect (π.pc code 17) 4 6 0x18) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (orR8Imm8Effect (π.pc code 17) 4 6 0x18) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 18) (movR64M64Effect (π.pc code 18) 0 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 18) (ForAllInputs (DataLoadPre (π.pc code 18) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 18) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 18) 0 (.base 7 .none)) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.exec (π.pc code 19) (ForAllInputs (DataStorePre (π.pc code 19) (fun s => AddrMode.addr (.sib 0 (some 8) 0 .none) s ((π.pc code 19) + BitVec.ofNat 64 4)) 1)) (movM8R8Effect (π.pc code 19) 4 6 (.sib 0 (some 8) 0 .none)) (Reg.operands [.gpr 6, .gpr 0, .gpr 8] [])) #v[55, 57, 8]
    (.letOp (n := 60) (.exec (π.pc code 20) (ForAllInputs (DataStorePre (π.pc code 20) (fun s => AddrMode.addr (.sib 0 (some 8) 0 (.d8 0x1)) s ((π.pc code 20) + BitVec.ofNat 64 5)) 1)) (movM8R8Effect (π.pc code 20) 5 2 (.sib 0 (some 8) 0 (.d8 0x1))) (Reg.operands [.gpr 2, .gpr 0, .gpr 8] [])) #v[2, 57, 8]
    (.terminate (.br ⟨.local 12, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 14) (leaR64Effect (π.pc code 14) 1 (.base 8 (.d8 0x2))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 8] []) (.reg (.gpr 1))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (leaR64Effect (π.pc code 14) 1 (.base 8 (.d8 0x2))) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 15) (cmpR64M64Effect (π.pc code 15) 1 (.base 7 (.d8 0x8))) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 7] []) (.flag .CF)) #v[55, 7]
    (.letOp (n := 58) (.out (π.pc code 15) (cmpR64M64Effect (π.pc code 15) 1 (.base 7 (.d8 0x8))) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 7] []) (.flag .ZF)) #v[55, 7]
    (.letOp (n := 59) (.exec (π.pc code 15) (ForAllInputs (DataLoadPre (π.pc code 15) (fun s => AddrMode.addr (.base 7 (.d8 0x8)) s ((π.pc code 15) + BitVec.ofNat 64 4)) 8)) (cmpR64M64Effect (π.pc code 15) 1 (.base 7 (.d8 0x8))) (Reg.operands [.gpr 1, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 13, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (movR64M64Effect (π.pc code 10) 8 (.base 7 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 7] []) (.reg (.gpr 8))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 10) (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.base 7 (.d8 0x10)) s ((π.pc code 10) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 10) 8 (.base 7 (.d8 0x10))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 11) (xorR32R32Effect (π.pc code 11) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (xorR32R32Effect (π.pc code 11) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 12) (cmpR64Imm8Effect (π.pc code 12) 8 0xfd) (EffectPart.reads (.flag .CF) [.gpr 8] []) (.flag .CF)) #v[55]
    (.letOp (n := 60) (.out (π.pc code 12) (cmpR64Imm8Effect (π.pc code 12) 8 0xfd) (EffectPart.reads (.flag .ZF) [.gpr 8] []) (.flag .ZF)) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (cmpR64Imm8Effect (π.pc code 12) 8 0xfd) (Reg.operands [.gpr 8] [])) #v[55]
    (.letOp (n := 62) (.pure (condOp 7)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 13, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 5, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (cmpR64Imm32Effect (π.pc code 8) 2 0x100) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (cmpR64Imm32Effect (π.pc code 8) 2 0x100) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.pure (condOp 3)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 7, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 4, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 6) (xorR32R32Effect (π.pc code 6) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (xorR32R32Effect (π.pc code 6) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 7) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 7) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 7) (ForAllInputs (DataRetPre (π.pc code 7))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 3) (movR64M64Effect (π.pc code 3) 1 (.base 7 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 3) (ForAllInputs (DataLoadPre (π.pc code 3) (fun s => AddrMode.addr (.base 7 (.d8 0x10)) s ((π.pc code 3) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 3) 1 (.base 7 (.d8 0x10))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 4) (cmpR64M64Effect (π.pc code 4) 1 (.base 7 (.d8 0x8))) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 7] []) (.flag .CF)) #v[55, 7]
    (.letOp (n := 58) (.exec (π.pc code 4) (ForAllInputs (DataLoadPre (π.pc code 4) (fun s => AddrMode.addr (.base 7 (.d8 0x8)) s ((π.pc code 4) + BitVec.ofNat 64 4)) 8)) (cmpR64M64Effect (π.pc code 4) 1 (.base 7 (.d8 0x8))) (Reg.operands [.gpr 1, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 59) (.pure (condOp 2)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 11, RegMap.args [(1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 2, RegMap.args [(1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (shlR8Effect (π.pc code 0) 4 6 5) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (shlR8Effect (π.pc code 0) 4 6 5) (Reg.operands [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 1) (cmpR64Imm8Effect (π.pc code 1) 2 0x18) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (cmpR64Imm8Effect (π.pc code 1) 2 0x18) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.pure (condOp 3)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 3, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 1, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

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

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"f_406410", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x406410 : Nat := 0
noncomputable abbrev block_0x40641a : Nat := 1
noncomputable abbrev block_0x406424 : Nat := 2
noncomputable abbrev block_0x406427 : Nat := 3
noncomputable abbrev block_0x406430 : Nat := 4
noncomputable abbrev block_0x40643c : Nat := 5
noncomputable abbrev block_0x406446 : Nat := 6
noncomputable abbrev block_0x406458 : Nat := 7
noncomputable abbrev block_0x406461 : Nat := 8
noncomputable abbrev block_0x40646d : Nat := 9
noncomputable abbrev block_0x406477 : Nat := 10
noncomputable abbrev block_0x40648e : Nat := 11
noncomputable abbrev block_0x40649b : Nat := 12
noncomputable abbrev block_0x4064a1 : Nat := 13
noncomputable abbrev block_0x4064a2 : Nat := 14
noncomputable abbrev block_0x4064ab : Nat := 15
noncomputable abbrev block_0x4064b7 : Nat := 16
noncomputable abbrev block_0x4064c1 : Nat := 17
noncomputable abbrev block_0x4064d5 : Nat := 18
noncomputable abbrev block_0x4064e2 : Nat := 19
noncomputable abbrev block_0x4064e5 : Nat := 20
noncomputable abbrev block_0x40650c : Nat := 21
noncomputable abbrev block_0x40650f : Nat := 22

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 23 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 23 (by kernel_decide)

end ProvableZdr.Gate.Img.Fn.f_406410
