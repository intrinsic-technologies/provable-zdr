/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Instructions.MovSeg.Triple
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Sar
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Literal
import X86Proofs.Lift.Seg
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.wcrtomb

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x48, 0x85, 0xFF, 0x0F, 0x84, 0xFD, 0x00, 0x00, 0x00, 0x48, 0x89, 0xFA, 0x89, 0xF0, 0x83, 0xFE,
    0x7F, 0x0F, 0x86, 0xEC, 0x00, 0x00, 0x00, 0x48, 0x83, 0xEC, 0x08, 0x64, 0x48, 0x8B, 0x0C, 0x25,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x89, 0xA8, 0x00, 0x00, 0x00, 0x48, 0x83, 0x39, 0x00, 0x74,
    0x40, 0x81, 0xFE, 0xFF, 0x07, 0x00, 0x00, 0x76, 0x4F, 0x8D, 0x8E, 0x00, 0x20, 0xFF, 0xFF, 0x81,
    0xF9, 0xFF, 0x1F, 0x00, 0x00, 0x76, 0x5B, 0x81, 0xFE, 0xFF, 0xD7, 0x00, 0x00, 0x76, 0x53, 0x8D,
    0x8E, 0x00, 0x00, 0xFF, 0xFF, 0x81, 0xF9, 0xFF, 0xFF, 0x0F, 0x00, 0x76, 0x6D, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0xC7, 0x00, 0x54, 0x00, 0x00, 0x00, 0x48, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF, 0xEB,
    0x12, 0x8D, 0x8E, 0x80, 0x20, 0xFF, 0xFF, 0x83, 0xF9, 0x7F, 0x77, 0xE1, 0x88, 0x02, 0xB8, 0x01,
    0x00, 0x00, 0x00, 0x48, 0x83, 0xC4, 0x08, 0xC3, 0x89, 0xF1, 0x83, 0xE0, 0x3F, 0xC1, 0xF9, 0x06,
    0x83, 0xC8, 0x80, 0x83, 0xC9, 0xC0, 0x88, 0x47, 0x01, 0xB8, 0x02, 0x00, 0x00, 0x00, 0x88, 0x0F,
    0xEB, 0xE1, 0x89, 0xC1, 0xC1, 0xF9, 0x0C, 0x83, 0xC9, 0xE0, 0x88, 0x0A, 0x89, 0xC1, 0x83, 0xE0,
    0x3F, 0xC1, 0xF9, 0x06, 0x83, 0xC8, 0x80, 0x83, 0xE1, 0x3F, 0x88, 0x42, 0x02, 0xB8, 0x03, 0x00,
    0x00, 0x00, 0x83, 0xC9, 0x80, 0x88, 0x4A, 0x01, 0xEB, 0xB9, 0x89, 0xC7, 0x83, 0xE0, 0x3F, 0x89,
    0xF1, 0xC1, 0xFE, 0x0C, 0xC1, 0xFF, 0x06, 0xC1, 0xE0, 0x08, 0x83, 0xE6, 0x3F, 0x83, 0xE7, 0x3F,
    0xC1, 0xF9, 0x12, 0x09, 0xF8, 0x0F, 0xB6, 0xC9, 0xC1, 0xE0, 0x08, 0x09, 0xF0, 0x8B, 0x35, 0x00,
    0x00, 0x00, 0x00, 0xC1, 0xE0, 0x08, 0x09, 0xC8, 0x09, 0xF0, 0x89, 0x02, 0xB8, 0x04, 0x00, 0x00,
    0x00, 0xEB, 0x80, 0x40, 0x88, 0x32, 0xB8, 0x01, 0x00, 0x00, 0x00, 0xC3]
  instrs := [(0x0, 3), (0x3, 6), (0x9, 3), (0xc, 2), (0xe, 3), (0x11, 6), (0x17, 4), (0x1b, 9),
    (0x24, 7), (0x2b, 4), (0x2f, 2), (0x31, 6), (0x37, 2), (0x39, 6), (0x3f, 6), (0x45, 2),
    (0x47, 6), (0x4d, 2), (0x4f, 6), (0x55, 6), (0x5b, 2), (0x5d, 5), (0x62, 6), (0x68, 7),
    (0x6f, 2), (0x71, 6), (0x77, 3), (0x7a, 2), (0x7c, 2), (0x7e, 5), (0x83, 4), (0x87, 1),
    (0x88, 2), (0x8a, 3), (0x8d, 3), (0x90, 3), (0x93, 3), (0x96, 3), (0x99, 5), (0x9e, 2),
    (0xa0, 2), (0xa2, 2), (0xa4, 3), (0xa7, 3), (0xaa, 2), (0xac, 2), (0xae, 3), (0xb1, 3),
    (0xb4, 3), (0xb7, 3), (0xba, 3), (0xbd, 5), (0xc2, 3), (0xc5, 3), (0xc8, 2), (0xca, 2),
    (0xcc, 3), (0xcf, 2), (0xd1, 3), (0xd4, 3), (0xd7, 3), (0xda, 3), (0xdd, 3), (0xe0, 3),
    (0xe3, 2), (0xe5, 3), (0xe8, 3), (0xeb, 2), (0xed, 6), (0xf3, 3), (0xf6, 2), (0xf8, 2),
    (0xfa, 2), (0xfc, 5), (0x101, 2), (0x103, 3), (0x106, 5), (0x10b, 1)]
  relocs := [⟨0x5e, .plt32, "__errno_location", (-4)⟩, ⟨0xef, .pc32, ".rodata", 1944⟩]
  links := []
  offsets := (.node 0x0 (.node 0x3 (.node 0xc (.node 0x1b (.node 0x45 (.node 0x87
    (.node 0xe0 .nil .nil) .nil) (.node 0xb1 .nil .nil)) (.node 0x68 (.node 0x9e
    (.node 0xf8 .nil .nil) .nil) (.node 0xca .nil .nil))) (.node 0x31 (.node 0x55 (.node 0x90
    (.node 0xeb .nil .nil) .nil) (.node 0xbd .nil .nil)) (.node 0x7a (.node 0xa7
    (.node 0x103 .nil .nil) .nil) (.node 0xd4 .nil .nil)))) (.node 0x11 (.node 0x2b (.node 0x4d
    (.node 0x8a (.node 0xe5 .nil .nil) .nil) (.node 0xb7 .nil .nil)) (.node 0x71 (.node 0xa2
    (.node 0xfc .nil .nil) .nil) (.node 0xcf .nil .nil))) (.node 0x39 (.node 0x5d (.node 0x96
    (.node 0xf3 .nil .nil) .nil) (.node 0xc5 .nil .nil)) (.node 0x7e (.node 0xac
    (.node 0x10b .nil .nil) .nil) (.node 0xda .nil .nil))))) (.node 0x9 (.node 0xe (.node 0x24
    (.node 0x47 (.node 0x88 (.node 0xe3 .nil .nil) .nil) (.node 0xb4 .nil .nil)) (.node 0x6f
    (.node 0xa0 (.node 0xfa .nil .nil) .nil) (.node 0xcc .nil .nil))) (.node 0x37 (.node 0x5b
    (.node 0x93 (.node 0xed .nil .nil) .nil) (.node 0xc2 .nil .nil)) (.node 0x7c (.node 0xaa
    (.node 0x106 .nil .nil) .nil) (.node 0xd7 .nil .nil)))) (.node 0x17 (.node 0x2f (.node 0x4f
    (.node 0x8d (.node 0xe8 .nil .nil) .nil) (.node 0xba .nil .nil)) (.node 0x77 (.node 0xa4
    (.node 0x101 .nil .nil) .nil) (.node 0xd1 .nil .nil))) (.node 0x3f (.node 0x62 (.node 0x99
    (.node 0xf6 .nil .nil) .nil) (.node 0xc8 .nil .nil)) (.node 0x83 (.node 0xae .nil .nil)
    (.node 0xdd .nil .nil))))))
  firsts := (.node 0x0 (.node 0x2 (.node 0xb (.node 0x15 (.node 0x41 .nil .nil) .nil)
    (.node 0x1e .nil .nil)) (.node 0x10 (.node 0x19 (.node 0x4c .nil .nil) .nil)
    (.node 0x29 .nil .nil))) (.node 0x6 (.node 0xd (.node 0x16 (.node 0x4b .nil .nil) .nil)
    (.node 0x20 .nil .nil)) (.node 0x12 (.node 0x1c .nil .nil) (.node 0x37 .nil .nil))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 1] (.node [2, 2, 3, 1] (.node [3, 1] (.node [3]
    (.node [2, 2, 2, 2, 2, 2, 2, 1, 2, 0] .nil .nil) .nil) (.node [2, 3] .nil .nil)) (.node [3, 1]
    (.node [2, 3, 1] (.node [2, 3] .nil .nil) .nil)
    (.node [2, 2, 2, 1, 2, 2, 2, 2, 2, 1, 2, 2, 1, 0] .nil .nil))) (.node [2, 2, 2, 2, 1]
    (.node [2, 3, 1] (.node [1, 2, 0] (.node [1] .nil .nil) .nil)
    (.node [2, 2, 2, 2, 2, 1, 2, 1, 0] .nil .nil)) (.node [2, 3, 1] (.node [1, 2] .nil .nil)
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2] .nil .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fffa (.node 0x6dff81ffc0fffd (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffff .nil .nil) .nil) (.node 0x6dff81ffc0ffff .nil .nil))
    (.node 0x6dff81ffc0fffd (.node 0x6dff81ffc0fffd (.node 0x6dff81ffc0fffe .nil .nil) .nil)
    (.node 0x6dff81ffc0fffd .nil .nil))) (.node 0x6dff81ffc0fffd (.node 0x6dff81ffc0fffd
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fffe .nil .nil) .nil)
    (.node 0x6dff81ffc0fffd .nil .nil)) (.node 0x6dff81ffc0fffd (.node 0x6dff81ffc0ffff .nil .nil)
    (.node 0x6dff81ffc0ff7d .nil .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 76) (movR32Imm32Effect (π.pc code 76) 5 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (movR32Imm32Effect (π.pc code 76) 5 0 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 77) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 77) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 77) (ForAllInputs (DataRetPre (π.pc code 77))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 75) (ForAllInputs (DataStorePre (π.pc code 75) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 75) + BitVec.ofNat 64 3)) 1)) (movM8R8Effect (π.pc code 75) 3 6 (.base 2 .none)) (Reg.operands [.gpr 6, .gpr 2] [])) #v[6, 2]
    (.terminate (.br ⟨.local 17, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 65) (movzxR32R8Effect (π.pc code 65) 3 1 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (movzxR32R8Effect (π.pc code 65) 3 1 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 66) (shlR32Effect (π.pc code 66) 3 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (shlR32Effect (π.pc code 66) 3 0 8) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 67) (orR32R32Effect (π.pc code 67) 2 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 6] []) (.reg (.gpr 0))) #v[57, 6]
    (.letOp (n := 60) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (orR32R32Effect (π.pc code 67) 2 0 6) (Reg.operands [.gpr 0, .gpr 6] [])) #v[57, 6]
    (.letOp (n := 61) (.out (π.pc code 68) (movR32M32LowEffect (π.pc code 68) 6 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 68) (ForAllInputs (DataLoadPre (π.pc code 68) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 68) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 68) 6 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 69) (shlR32Effect (π.pc code 69) 3 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (shlR32Effect (π.pc code 69) 3 0 8) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59]
    (.letOp (n := 65) (.out (π.pc code 70) (orR32R32Effect (π.pc code 70) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[63, 55]
    (.letOp (n := 66) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (orR32R32Effect (π.pc code 70) 2 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[63, 55]
    (.letOp (n := 67) (.out (π.pc code 71) (orR32R32Effect (π.pc code 71) 2 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 6] []) (.reg (.gpr 0))) #v[65, 61]
    (.letOp (n := 68) (.exec (π.pc code 71) (fun s => s.RIP = (π.pc code 71)) (orR32R32Effect (π.pc code 71) 2 0 6) (Reg.operands [.gpr 0, .gpr 6] [])) #v[65, 61]
    (.letOp (n := 69) (.exec (π.pc code 72) (ForAllInputs (DataStorePre (π.pc code 72) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 72) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 72) 0 (.base 2 .none)) (Reg.operands [.gpr 0, .gpr 2] [])) #v[67, 2]
    (.letOp (n := 70) (.out (π.pc code 73) (movR32Imm32Effect (π.pc code 73) 5 0 0x4) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 71) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (movR32Imm32Effect (π.pc code 73) 5 0 0x4) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 70), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩))))))))))))))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 55) (movR32R32Effect (π.pc code 55) 2 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (movR32R32Effect (π.pc code 55) 2 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 56) (andR32Imm8Effect (π.pc code 56) 3 0 0x3f) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (andR32Imm8Effect (π.pc code 56) 3 0 0x3f) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 57) (movR32R32Effect (π.pc code 57) 2 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (movR32R32Effect (π.pc code 57) 2 1 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 61) (.out (π.pc code 58) (sarR32Effect (π.pc code 58) 3 6 12) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 62) (.exec (π.pc code 58) (fun s => s.RIP = (π.pc code 58)) (sarR32Effect (π.pc code 58) 3 6 12) (Reg.operands [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[6]
    (.letOp (n := 63) (.out (π.pc code 59) (sarR32Effect (π.pc code 59) 3 7 6) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (sarR32Effect (π.pc code 59) 3 7 6) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 60) (shlR32Effect (π.pc code 60) 3 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 66) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (shlR32Effect (π.pc code 60) 3 0 8) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 67) (.out (π.pc code 61) (andR32Imm8Effect (π.pc code 61) 3 6 0x3f) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[61]
    (.letOp (n := 68) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (andR32Imm8Effect (π.pc code 61) 3 6 0x3f) (Reg.operands [.gpr 6] [])) #v[61]
    (.letOp (n := 69) (.out (π.pc code 62) (andR32Imm8Effect (π.pc code 62) 3 7 0x3f) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[63]
    (.letOp (n := 70) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (andR32Imm8Effect (π.pc code 62) 3 7 0x3f) (Reg.operands [.gpr 7] [])) #v[63]
    (.letOp (n := 71) (.out (π.pc code 63) (sarR32Effect (π.pc code 63) 3 1 18) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[59]
    (.letOp (n := 72) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (sarR32Effect (π.pc code 63) 3 1 18) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59]
    (.letOp (n := 73) (.out (π.pc code 64) (orR32R32Effect (π.pc code 64) 2 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[65, 69]
    (.letOp (n := 74) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (orR32R32Effect (π.pc code 64) 2 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[65, 69]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 73), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 67), (7, 69), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩)))))))))))))))))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 41) (movR32R32Effect (π.pc code 41) 2 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (movR32R32Effect (π.pc code 41) 2 1 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 42) (sarR32Effect (π.pc code 42) 3 1 12) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (sarR32Effect (π.pc code 42) 3 1 12) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 43) (orR32Imm8Effect (π.pc code 43) 3 1 0xe0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (orR32Imm8Effect (π.pc code 43) 3 1 0xe0) (Reg.operands [.gpr 1] [])) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 44) (ForAllInputs (DataStorePre (π.pc code 44) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 44) + BitVec.ofNat 64 2)) 1)) (movM8R8Effect (π.pc code 44) 2 1 (.base 2 .none)) (Reg.operands [.gpr 1, .gpr 2] [])) #v[59, 2]
    (.letOp (n := 62) (.out (π.pc code 45) (movR32R32Effect (π.pc code 45) 2 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 63) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (movR32R32Effect (π.pc code 45) 2 1 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 64) (.out (π.pc code 46) (andR32Imm8Effect (π.pc code 46) 3 0 0x3f) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 65) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (andR32Imm8Effect (π.pc code 46) 3 0 0x3f) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 66) (.out (π.pc code 47) (sarR32Effect (π.pc code 47) 3 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[62]
    (.letOp (n := 67) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (sarR32Effect (π.pc code 47) 3 1 6) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[62]
    (.letOp (n := 68) (.out (π.pc code 48) (orR32Imm8Effect (π.pc code 48) 3 0 0x80) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[64]
    (.letOp (n := 69) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (orR32Imm8Effect (π.pc code 48) 3 0 0x80) (Reg.operands [.gpr 0] [])) #v[64]
    (.letOp (n := 70) (.out (π.pc code 49) (andR32Imm8Effect (π.pc code 49) 3 1 0x3f) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[66]
    (.letOp (n := 71) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (andR32Imm8Effect (π.pc code 49) 3 1 0x3f) (Reg.operands [.gpr 1] [])) #v[66]
    (.letOp (n := 72) (.exec (π.pc code 50) (ForAllInputs (DataStorePre (π.pc code 50) (fun s => AddrMode.addr (.base 2 (.d8 0x2)) s ((π.pc code 50) + BitVec.ofNat 64 3)) 1)) (movM8R8Effect (π.pc code 50) 3 0 (.base 2 (.d8 0x2))) (Reg.operands [.gpr 0, .gpr 2] [])) #v[68, 2]
    (.letOp (n := 73) (.out (π.pc code 51) (movR32Imm32Effect (π.pc code 51) 5 0 0x3) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 74) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (movR32Imm32Effect (π.pc code 51) 5 0 0x3) (Reg.operands [] [])) #v[]
    (.letOp (n := 75) (.out (π.pc code 52) (orR32Imm8Effect (π.pc code 52) 3 1 0x80) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[70]
    (.letOp (n := 76) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (orR32Imm8Effect (π.pc code 52) 3 1 0x80) (Reg.operands [.gpr 1] [])) #v[70]
    (.letOp (n := 77) (.exec (π.pc code 53) (ForAllInputs (DataStorePre (π.pc code 53) (fun s => AddrMode.addr (.base 2 (.d8 0x1)) s ((π.pc code 53) + BitVec.ofNat 64 3)) 1)) (movM8R8Effect (π.pc code 53) 3 1 (.base 2 (.d8 0x1))) (Reg.operands [.gpr 1, .gpr 2] [])) #v[75, 2]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 73), (1, 75), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩))))))))))))))))))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 32) (movR32R32Effect (π.pc code 32) 2 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (movR32R32Effect (π.pc code 32) 2 1 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 33) (andR32Imm8Effect (π.pc code 33) 3 0 0x3f) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (andR32Imm8Effect (π.pc code 33) 3 0 0x3f) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 34) (sarR32Effect (π.pc code 34) 3 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (sarR32Effect (π.pc code 34) 3 1 6) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 35) (orR32Imm8Effect (π.pc code 35) 3 0 0x80) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (orR32Imm8Effect (π.pc code 35) 3 0 0x80) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 36) (orR32Imm8Effect (π.pc code 36) 3 1 0xc0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (orR32Imm8Effect (π.pc code 36) 3 1 0xc0) (Reg.operands [.gpr 1] [])) #v[59]
    (.letOp (n := 65) (.exec (π.pc code 37) (ForAllInputs (DataStorePre (π.pc code 37) (fun s => AddrMode.addr (.base 7 (.d8 0x1)) s ((π.pc code 37) + BitVec.ofNat 64 3)) 1)) (movM8R8Effect (π.pc code 37) 3 0 (.base 7 (.d8 0x1))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[61, 7]
    (.letOp (n := 66) (.out (π.pc code 38) (movR32Imm32Effect (π.pc code 38) 5 0 0x2) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 67) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (movR32Imm32Effect (π.pc code 38) 5 0 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 68) (.exec (π.pc code 39) (ForAllInputs (DataStorePre (π.pc code 39) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 39) + BitVec.ofNat 64 2)) 1)) (movM8R8Effect (π.pc code 39) 2 1 (.base 7 .none)) (Reg.operands [.gpr 1, .gpr 7] [])) #v[63, 7]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 66), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 30) (addR64Imm8Effect (π.pc code 30) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (addR64Imm8Effect (π.pc code 30) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 31) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 31) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 31) (ForAllInputs (DataRetPre (π.pc code 31))) (retEffect) (Reg.operands [.gpr 4] [])) #v[55]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 28) (ForAllInputs (DataStorePre (π.pc code 28) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 28) + BitVec.ofNat 64 2)) 1)) (movM8R8Effect (π.pc code 28) 2 0 (.base 2 .none)) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 2]
    (.letOp (n := 56) (.out (π.pc code 29) (movR32Imm32Effect (π.pc code 29) 5 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (movR32Imm32Effect (π.pc code 29) 5 0 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (leaR32Effect (π.pc code 25) 6 1 (.base 6 (.d32 0xffff2080))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (leaR32Effect (π.pc code 25) 6 1 (.base 6 (.d32 0xffff2080))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 26) (cmpR32Imm8Effect (π.pc code 26) 3 1 0x7f) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 26) (cmpR32Imm8Effect (π.pc code 26) 3 1 0x7f) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (cmpR32Imm8Effect (π.pc code 26) 3 1 0x7f) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 7, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 22) (ForAllInputs (DataStorePre (π.pc code 22) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 22) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 22) 6 (.base 0 .none) 0x54) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 56) (.out (π.pc code 23) (movR64Imm32Effect (π.pc code 23) 0 0xffffffff) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (movR64Imm32Effect (π.pc code 23) 0 0xffffffff) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 21) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 22)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 21) (ForAllInputs (DataPushPre (π.pc code 21))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 22)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 22⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 8, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 18) (leaR32Effect (π.pc code 18) 6 1 (.base 6 (.d32 0xffff0000))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (leaR32Effect (π.pc code 18) 6 1 (.base 6 (.d32 0xffff0000))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 19) (cmpR32Imm32Effect (π.pc code 19) 6 1 0xfffff) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 19) (cmpR32Imm32Effect (π.pc code 19) 6 1 0xfffff) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (cmpR32Imm32Effect (π.pc code 19) 6 1 0xfffff) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 14, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 16) (cmpR32Imm32Effect (π.pc code 16) 6 6 0xd7ff) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[6]
    (.letOp (n := 56) (.out (π.pc code 16) (cmpR32Imm32Effect (π.pc code 16) 6 6 0xd7ff) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 57) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (cmpR32Imm32Effect (π.pc code 16) 6 6 0xd7ff) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 13, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 6, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (leaR32Effect (π.pc code 13) 6 1 (.base 6 (.d32 0xffff2000))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (leaR32Effect (π.pc code 13) 6 1 (.base 6 (.d32 0xffff2000))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 14) (cmpR32Imm32Effect (π.pc code 14) 6 1 0x1fff) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 14) (cmpR32Imm32Effect (π.pc code 14) 6 1 0x1fff) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (cmpR32Imm32Effect (π.pc code 14) 6 1 0x1fff) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 13, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (cmpR32Imm32Effect (π.pc code 11) 6 6 0x7ff) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[6]
    (.letOp (n := 56) (.out (π.pc code 11) (cmpR32Imm32Effect (π.pc code 11) 6 6 0x7ff) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 57) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (cmpR32Imm32Effect (π.pc code 11) 6 6 0x7ff) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 12, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 4, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 6) (subR64Imm8Effect (π.pc code 6) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (subR64Imm8Effect (π.pc code 6) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 7) (movR64SegM64Effect (π.pc code 7) 9 .fs 1 (.abs none 0 0x0)) (EffectPart.reads (.reg (.gpr 1)) [.fsBase] []) (.reg (.gpr 1))) #v[53]
    (.letOp (n := 58) (.exec (π.pc code 7) (ForAllInputs (DataLoadPre (π.pc code 7) (fun s => segBase (SegReg.read .fs s) + AddrMode.addr (.abs none 0 0x0) s ((π.pc code 7) + BitVec.ofNat 64 9)) 8)) (movR64SegM64Effect (π.pc code 7) 9 .fs 1 (.abs none 0 0x0)) (Reg.operands [.fsBase] [])) #v[53]
    (.letOp (n := 59) (.out (π.pc code 8) (movR64M64Effect (π.pc code 8) 1 (.base 1 (.d32 0xa8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 8) (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.base 1 (.d32 0xa8)) s ((π.pc code 8) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 8) 1 (.base 1 (.d32 0xa8))) (Reg.operands [.gpr 1] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 9) (cmpMImm8Effect (π.pc code 9) 4 64 (.base 1 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 9) + BitVec.ofNat 64 4)) 8)) (cmpMImm8Effect (π.pc code 9) 4 64 (.base 1 .none) 0x0) (Reg.operands [.gpr 1] [])) #v[59]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 9, RegMap.args [(0, 0), (1, 59), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 59), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 2 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 3) (movR32R32Effect (π.pc code 3) 2 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR32R32Effect (π.pc code 3) 2 0 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 4) (cmpR32Imm8Effect (π.pc code 4) 3 6 0x7f) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[6]
    (.letOp (n := 60) (.out (π.pc code 4) (cmpR32Imm8Effect (π.pc code 4) 3 6 0x7f) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 61) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (cmpR32Imm8Effect (π.pc code 4) 3 6 0x7f) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 62) (.pure (condOp 6)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 16, RegMap.args [(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 2, RegMap.args [(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (testR64R64Effect (π.pc code 0) 7 7) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 7] []) (.flag .ZF)) #v[7, 7]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (testR64R64Effect (π.pc code 0) 7 7) (Reg.operands [.gpr 7, .gpr 7] [])) #v[7, 7]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 17, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 1, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) .nil .nil) .nil) (.node
    (b11 π) .nil .nil)) (.node (b5 π) (.node (b9 π) (.node (b17 π) .nil .nil) .nil) (.node
    (b13 π) .nil .nil))) (.node (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) .nil .nil) .nil)
    (.node (b12 π) .nil .nil)) (.node (b6 π) (.node (b10 π) .nil .nil) (.node (b14 π) .nil .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"wcrtomb", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x4119ba : Nat := 0
noncomputable abbrev block_0x4119c3 : Nat := 1
noncomputable abbrev block_0x4119d1 : Nat := 2
noncomputable abbrev block_0x4119eb : Nat := 3
noncomputable abbrev block_0x4119f3 : Nat := 4
noncomputable abbrev block_0x411a01 : Nat := 5
noncomputable abbrev block_0x411a09 : Nat := 6
noncomputable abbrev block_0x411a17 : Nat := 7
noncomputable abbrev block_0x411a1c : Nat := 8
noncomputable abbrev block_0x411a2b : Nat := 9
noncomputable abbrev block_0x411a36 : Nat := 10
noncomputable abbrev block_0x411a3d : Nat := 11
noncomputable abbrev block_0x411a42 : Nat := 12
noncomputable abbrev block_0x411a5c : Nat := 13
noncomputable abbrev block_0x411a84 : Nat := 14
noncomputable abbrev block_0x411a9f : Nat := 15
noncomputable abbrev block_0x411abd : Nat := 16
noncomputable abbrev block_0x411ac0 : Nat := 17

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 18 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 18 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.wcrtomb
