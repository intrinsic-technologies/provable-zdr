/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Adc
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Punpcklqdq
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sbb
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__stdio_read

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x54, 0x49, 0x89, 0xF4, 0x55, 0x48, 0x89, 0xD5, 0x53, 0x48, 0x89, 0xE8, 0x48, 0x89, 0xFB,
    0x48, 0x83, 0xEC, 0x20, 0x48, 0x8B, 0x57, 0x60, 0x48, 0x89, 0x34, 0x24, 0x48, 0x8B, 0x77, 0x58,
    0x48, 0x83, 0xFA, 0x01, 0x48, 0x89, 0x54, 0x24, 0x18, 0x48, 0x63, 0x7F, 0x78, 0x48, 0x83, 0xD0,
    0xFF, 0x48, 0x89, 0x74, 0x24, 0x10, 0x48, 0x89, 0x44, 0x24, 0x08, 0x48, 0x85, 0xC0, 0x74, 0x51,
    0x48, 0x89, 0xE6, 0xB8, 0x13, 0x00, 0x00, 0x00, 0xBA, 0x02, 0x00, 0x00, 0x00, 0x0F, 0x05, 0x48,
    0x89, 0xC7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xC0, 0x7E, 0x41, 0x48, 0x8B, 0x4C, 0x24,
    0x08, 0x48, 0x89, 0xC2, 0x48, 0x39, 0xC1, 0x73, 0x44, 0x48, 0x8B, 0x53, 0x58, 0x48, 0x29, 0xC8,
    0x48, 0x01, 0xD0, 0x66, 0x48, 0x0F, 0x6E, 0xC2, 0x48, 0x83, 0x7B, 0x60, 0x00, 0x66, 0x48, 0x0F,
    0x6E, 0xC8, 0x66, 0x0F, 0x6C, 0xC1, 0x0F, 0x11, 0x43, 0x08, 0x75, 0x2D, 0x48, 0x89, 0xEA, 0xEB,
    0x1C, 0x0F, 0x05, 0x48, 0x89, 0xC7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xEB, 0xBA, 0x48, 0x83, 0xF8,
    0x01, 0x19, 0xC0, 0x31, 0xD2, 0x83, 0xE0, 0xF0, 0x83, 0xC0, 0x20, 0x09, 0x03, 0x48, 0x83, 0xC4,
    0x20, 0x48, 0x89, 0xD0, 0x5B, 0x5D, 0x41, 0x5C, 0xC3, 0x48, 0x8D, 0x42, 0x01, 0x48, 0x89, 0x43,
    0x08, 0x0F, 0xB6, 0x02, 0x41, 0x88, 0x44, 0x2C, 0xFF, 0xEB, 0xC1]
  instrs := [(0x0, 2), (0x2, 3), (0x5, 1), (0x6, 3), (0x9, 1), (0xa, 3), (0xd, 3), (0x10, 4),
    (0x14, 4), (0x18, 4), (0x1c, 4), (0x20, 4), (0x24, 5), (0x29, 4), (0x2d, 4), (0x31, 5),
    (0x36, 5), (0x3b, 3), (0x3e, 2), (0x40, 3), (0x43, 5), (0x48, 5), (0x4d, 2), (0x4f, 3),
    (0x52, 5), (0x57, 3), (0x5a, 2), (0x5c, 5), (0x61, 3), (0x64, 3), (0x67, 2), (0x69, 4),
    (0x6d, 3), (0x70, 3), (0x73, 5), (0x78, 5), (0x7d, 5), (0x82, 4), (0x86, 4), (0x8a, 2),
    (0x8c, 3), (0x8f, 2), (0x91, 2), (0x93, 3), (0x96, 5), (0x9b, 2), (0x9d, 4), (0xa1, 2),
    (0xa3, 2), (0xa5, 3), (0xa8, 3), (0xab, 2), (0xad, 4), (0xb1, 3), (0xb4, 1), (0xb5, 1),
    (0xb6, 2), (0xb8, 1), (0xb9, 4), (0xbd, 4), (0xc1, 3), (0xc4, 5), (0xc9, 2)]
  relocs := [⟨0x53, .plt32, "__syscall_ret", (-4)⟩, ⟨0x97, .plt32, "__syscall_ret", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x6 (.node 0x10 (.node 0x31 (.node 0x69 .nil .nil)
    (.node 0xa1 .nil .nil)) (.node 0x4f (.node 0x8a .nil .nil) (.node 0xb5 .nil .nil)))
    (.node 0x20 (.node 0x40 (.node 0x78 .nil .nil) (.node 0xab .nil .nil)) (.node 0x5c
    (.node 0x93 .nil .nil) (.node 0xbd .nil .nil)))) (.node 0xa (.node 0x18 (.node 0x3b
    (.node 0x70 .nil .nil) (.node 0xa5 .nil .nil)) (.node 0x57 (.node 0x8f .nil .nil)
    (.node 0xb8 .nil .nil))) (.node 0x29 (.node 0x48 (.node 0x82 .nil .nil)
    (.node 0xb1 .nil .nil)) (.node 0x64 (.node 0x9b .nil .nil) (.node 0xc4 .nil .nil)))))
    (.node 0x5 (.node 0x9 (.node 0x14 (.node 0x36 (.node 0x6d .nil .nil) (.node 0xa3 .nil .nil))
    (.node 0x52 (.node 0x8c .nil .nil) (.node 0xb6 .nil .nil))) (.node 0x24 (.node 0x43
    (.node 0x7d .nil .nil) (.node 0xad .nil .nil)) (.node 0x61 (.node 0x96 .nil .nil)
    (.node 0xc1 .nil .nil)))) (.node 0xd (.node 0x1c (.node 0x3e (.node 0x73 .nil .nil)
    (.node 0xa8 .nil .nil)) (.node 0x5a (.node 0x91 .nil .nil) (.node 0xb9 .nil .nil)))
    (.node 0x2d (.node 0x4d (.node 0x86 .nil .nil) (.node 0xb4 .nil .nil)) (.node 0x67
    (.node 0x9d .nil .nil) (.node 0xc9 .nil .nil))))))
  firsts := (.node 0x0 (.node 0xa (.node 0x16 (.node 0x1f .nil .nil) (.node 0x2d .nil .nil))
    (.node 0x19 (.node 0x2a .nil .nil) (.node 0x34 .nil .nil))) (.node 0x13 (.node 0x17
    (.node 0x28 .nil .nil) (.node 0x2e .nil .nil)) (.node 0x1b (.node 0x2b .nil .nil)
    (.node 0x3a .nil .nil))))

noncomputable def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (.node [2, 2, 1, 2, 2, 1, 1, 2, 1] (.node [0]
    (.node [2, 2, 2, 2, 2, 2, 2, 1, 1] .nil .nil) (.node [0] .nil .nil)) (.node [4, 1]
    (.node [0] .nil .nil) (.node [2, 2, 3, 3, 3, 3] .nil .nil))) (.node [2, 2, 2] (.node [2, 3]
    (.node [2, 0] .nil .nil) (.node [2, 2, 2, 2, 2, 1] .nil .nil)) (.node [2, 2, 2, 1]
    (.node [2, 3] .nil .nil) (.node [2, 1, 2, 1, 0] .nil .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f3fc (.node 0x6c00807fc0f3bd (.node 0x6c00807fc0f3fd
    (.node 0x6dff81fe40fffb .nil .nil) (.node 0x6dff81ffc0fffb .nil .nil)) (.node 0x6dff81ffc0fffb
    (.node 0x6c00807fc0f3fd .nil .nil) (.node 0x6dff81ffc0efd6 .nil .nil)))
    (.node 0x6c00807fc0f3b8 (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0eff2 .nil .nil)
    (.node 0x6dff81ffc0efdb .nil .nil)) (.node 0x6dff81ffc0fff9 (.node 0x6dff81ffc0ff7f .nil .nil)
    (.node 0x6dff81ffc0fffe .nil .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 58) (leaR64Effect (π.pc code 58) 0 (.base 2 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 58) (fun s => s.RIP = (π.pc code 58)) (leaR64Effect (π.pc code 58) 0 (.base 2 (.d8 0x1))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 59) (ForAllInputs (DataStorePre (π.pc code 59) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 59) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 59) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 60) (movzxR32M8Effect (π.pc code 60) 3 0 (.base 2 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 60) (ForAllInputs (DataLoadPre (π.pc code 60) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 60) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 60) 3 0 (.base 2 .none)) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 60) (.exec (π.pc code 61) (ForAllInputs (DataStorePre (π.pc code 61) (fun s => AddrMode.addr (.sib 12 (some 5) 0 (.d8 0xff)) s ((π.pc code 61) + BitVec.ofNat 64 5)) 1)) (movM8R8Effect (π.pc code 61) 5 0 (.sib 12 (some 5) 0 (.d8 0xff))) (Reg.operands [.gpr 0, .gpr 12, .gpr 5] [])) #v[58, 12, 5]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 52) (addR64Imm8Effect (π.pc code 52) 4 0x20) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (addR64Imm8Effect (π.pc code 52) 4 0x20) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 53) (movR64R64Effect (π.pc code 53) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (movR64R64Effect (π.pc code 53) 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 54) (popR64Effect (π.pc code 54) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 54) (popR64Effect (π.pc code 54) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 54) (ForAllInputs (DataPopPre (π.pc code 54))) (popR64Effect (π.pc code 54) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 62) (.out (π.pc code 55) (popR64Effect (π.pc code 55) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 55) (popR64Effect (π.pc code 55) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 55) (ForAllInputs (DataPopPre (π.pc code 55))) (popR64Effect (π.pc code 55) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 56) (popR64Effect (π.pc code 56) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[63]
    (.letOp (n := 66) (.out (π.pc code 56) (popR64Effect (π.pc code 56) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 56) (ForAllInputs (DataPopPre (π.pc code 56))) (popR64Effect (π.pc code 56) 2 12) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 68) (.out (π.pc code 57) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[66]
    (.letOp (n := 69) (.out (π.pc code 57) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 57) (ForAllInputs (DataRetPre (π.pc code 57))) (retEffect) (Reg.operands [.gpr 4] [])) #v[66]
    (.terminate (.ret (RegMap.args [(0, 57), (1, 1), (2, 2), (3, 59), (4, 69), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71) (some ⟨68, by decide⟩))))))))))))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 46) (cmpR64Imm8Effect (π.pc code 46) 0 0x1) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (cmpR64Imm8Effect (π.pc code 46) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 47) (atFlags StatusFlags.CF (sbbR32R32Effect (π.pc code 47) 2 0 0)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF]) (.reg (.gpr 0))) #v[0, 0, 55]
    (.letOp (n := 58) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (atFlags StatusFlags.CF (sbbR32R32Effect (π.pc code 47) 2 0 0)) (Reg.operands [.gpr 0, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF])) #v[0, 0, 55]
    (.letOp (n := 59) (.out (π.pc code 48) (xorR32R32Effect (π.pc code 48) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (xorR32R32Effect (π.pc code 48) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 49) (andR32Imm8Effect (π.pc code 49) 3 0 0xf0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (andR32Imm8Effect (π.pc code 49) 3 0 0xf0) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 50) (addR32Imm8Effect (π.pc code 50) 3 0 0x20) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (addR32Imm8Effect (π.pc code 50) 3 0 0x20) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 51) (ForAllInputs (DataRmwPre (π.pc code 51) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 51) + BitVec.ofNat 64 2)) 4)) (orMREffect (π.pc code 51) 2 32 0 (.base 3 .none)) (Reg.operands [.gpr 0, .gpr 3] [])) #v[63, 3]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 63), (1, 1), (2, 59), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b11 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 5, RegMap.args (entryMap (live 11)) 55⟩)

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 43) (movR64R64Effect (π.pc code 43) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (movR64R64Effect (π.pc code 43) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 44) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 45)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 44) (ForAllInputs (DataPushPre (π.pc code 44))) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 45)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 45⟩) #v[]
    (.terminate (.call ⟨.fn "__syscall_ret", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 11, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b9 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 9)) 55⟩ { target := .local 10, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 40) (movR64R64Effect (π.pc code 40) 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (movR64R64Effect (π.pc code 40) 2 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.terminate (.br ⟨.local 13, RegMap.args [(1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (movR64M64Effect (π.pc code 31) 2 (.base 3 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 31) (ForAllInputs (DataLoadPre (π.pc code 31) (fun s => AddrMode.addr (.base 3 (.d8 0x58)) s ((π.pc code 31) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 31) 2 (.base 3 (.d8 0x58))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 32) (subR64R64Effect (π.pc code 32) 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[0, 1]
    (.letOp (n := 58) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (subR64R64Effect (π.pc code 32) 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[0, 1]
    (.letOp (n := 59) (.out (π.pc code 33) (addR64R64Effect (π.pc code 33) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (addR64R64Effect (π.pc code 33) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 34) (movqXmmR64Effect (π.pc code 34) 5 0 2) (EffectPart.reads (.reg (.xmm 0)) [.gpr 2] []) (.reg (.xmm 0))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (movqXmmR64Effect (π.pc code 34) 5 0 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 35) (cmpMImm8Effect (π.pc code 35) 5 64 (.base 3 (.d8 0x60)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 64) (.exec (π.pc code 35) (ForAllInputs (DataLoadPre (π.pc code 35) (fun s => AddrMode.addr (.base 3 (.d8 0x60)) s ((π.pc code 35) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 35) 5 64 (.base 3 (.d8 0x60)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 65) (.out (π.pc code 36) (movqXmmR64Effect (π.pc code 36) 5 1 0) (EffectPart.reads (.reg (.xmm 1)) [.gpr 0] []) (.reg (.xmm 1))) #v[59]
    (.letOp (n := 66) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (movqXmmR64Effect (π.pc code 36) 5 1 0) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 67) (.out (π.pc code 37) (punpcklqdqXmmXmmEffect (π.pc code 37) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1] []) (.reg (.xmm 0))) #v[61, 65]
    (.letOp (n := 68) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (punpcklqdqXmmXmmEffect (π.pc code 37) 4 0 1) (Reg.operands [.xmm 0, .xmm 1] [])) #v[61, 65]
    (.letOp (n := 69) (.exec (π.pc code 38) (ForAllInputs (DataStorePre (π.pc code 38) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 38) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 38) 4 0 (.base 3 (.d8 0x8))) (Reg.operands [.xmm 0, .gpr 3] [])) #v[67, 3]
    (.letOp (n := 70) (.pure (condOp 5)) #v[63]
    (.terminate (.condBr (Fin.last 70) ⟨.local 14, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 67), (24, 65), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ ⟨.local 8, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 67), (24, 65), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (movR64M64Effect (π.pc code 27) 1 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 27) (ForAllInputs (DataLoadPre (π.pc code 27) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 27) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 27) 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 28) (movR64R64Effect (π.pc code 28) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (movR64R64Effect (π.pc code 28) 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 29) (cmpR64R64Effect (π.pc code 29) 1 0) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 0] []) (.flag .CF)) #v[55, 0]
    (.letOp (n := 60) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (cmpR64R64Effect (π.pc code 29) 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 61) (.pure (condOp 3)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 13, RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (testR64R64Effect (π.pc code 25) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.out (π.pc code 25) (testR64R64Effect (π.pc code 25) 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 57) (.out (π.pc code 25) (testR64R64Effect (π.pc code 25) 0 0) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 0] []) (.flag .OF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (testR64R64Effect (π.pc code 25) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 12, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 23) (movR64R64Effect (π.pc code 23) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (movR64R64Effect (π.pc code 23) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 24) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 25)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 24) (ForAllInputs (DataPushPre (π.pc code 24))) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 25)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 25⟩) #v[]
    (.terminate (.call ⟨.fn "__syscall_ret", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 5, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b3 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 3)) 55⟩ { target := .local 4, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (movR64R64Effect (π.pc code 19) 6 4) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR64R64Effect (π.pc code 19) 6 4) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 20) (movR32Imm32Effect (π.pc code 20) 5 0 0x13) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR32Imm32Effect (π.pc code 20) 5 0 0x13) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 21) (movR32Imm32Effect (π.pc code 21) 5 2 0x2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR32Imm32Effect (π.pc code 21) 5 2 0x2) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (movR64M64Effect (π.pc code 10) 6 (.base 7 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 10) (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.base 7 (.d8 0x58)) s ((π.pc code 10) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 10) 6 (.base 7 (.d8 0x58))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 11) (cmpR64Imm8Effect (π.pc code 11) 2 0x1) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (cmpR64Imm8Effect (π.pc code 11) 2 0x1) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 12) (ForAllInputs (DataStorePre (π.pc code 12) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 12) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 12) 2 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 4]
    (.letOp (n := 60) (.out (π.pc code 13) (movsxdR64M32Effect (π.pc code 13) 4 7 (.base 7 (.d8 0x78))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 61) (.exec (π.pc code 13) (ForAllInputs (DataLoadPre (π.pc code 13) (fun s => AddrMode.addr (.base 7 (.d8 0x78)) s ((π.pc code 13) + BitVec.ofNat 64 4)) 4)) (movsxdR64M32Effect (π.pc code 13) 4 7 (.base 7 (.d8 0x78))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 62) (.out (π.pc code 14) (atFlags StatusFlags.CF (adcR64Imm8Effect (π.pc code 14) 0 0xff)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF]) (.reg (.gpr 0))) #v[0, 57]
    (.letOp (n := 63) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (atFlags StatusFlags.CF (adcR64Imm8Effect (π.pc code 14) 0 0xff)) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF])) #v[0, 57]
    (.letOp (n := 64) (.exec (π.pc code 15) (ForAllInputs (DataStorePre (π.pc code 15) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 15) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 15) 6 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 65) (.exec (π.pc code 16) (ForAllInputs (DataStorePre (π.pc code 16) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 16) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 16) 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[62, 4]
    (.letOp (n := 66) (.out (π.pc code 17) (testR64R64Effect (π.pc code 17) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[62, 62]
    (.letOp (n := 67) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (testR64R64Effect (π.pc code 17) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[62, 62]
    (.letOp (n := 68) (.pure (condOp 4)) #v[66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 9, RegMap.args [(0, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 60), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 2, RegMap.args [(0, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 60), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[4, 12]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[4, 12]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 12 6) (EffectPart.reads (.reg (.gpr 12)) [.gpr 6] []) (.reg (.gpr 12))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 12 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[55, 5]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 61) (.out (π.pc code 3) (movR64R64Effect (π.pc code 3) 5 2) (EffectPart.reads (.reg (.gpr 5)) [.gpr 2] []) (.reg (.gpr 5))) #v[2]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR64R64Effect (π.pc code 3) 5 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[59, 3]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[59, 3]
    (.letOp (n := 65) (.out (π.pc code 5) (movR64R64Effect (π.pc code 5) 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR64R64Effect (π.pc code 5) 0 5) (Reg.operands [.gpr 5] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 69) (.out (π.pc code 7) (subR64Imm8Effect (π.pc code 7) 4 0x20) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (subR64Imm8Effect (π.pc code 7) 4 0x20) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 71) (.out (π.pc code 8) (movR64M64Effect (π.pc code 8) 2 (.base 7 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[7]
    (.letOp (n := 72) (.exec (π.pc code 8) (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.base 7 (.d8 0x60)) s ((π.pc code 8) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 8) 2 (.base 7 (.d8 0x60))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 73) (.exec (π.pc code 9) (ForAllInputs (DataStorePre (π.pc code 9) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 9) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 9) 6 (.sib 4 none 0 .none)) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 69]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 65), (2, 71), (3, 67), (4, 69), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (12, 57), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩))))))))))))))))))))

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

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__stdio_read", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40ef2c : Nat := 0
noncomputable abbrev block_0x40ef48 : Nat := 1
noncomputable abbrev block_0x40ef6c : Nat := 2
noncomputable abbrev block_0x40ef79 : Nat := 3
noncomputable abbrev block_0x40ef7b : Nat := 4
noncomputable abbrev block_0x40ef83 : Nat := 5
noncomputable abbrev block_0x40ef88 : Nat := 6
noncomputable abbrev block_0x40ef95 : Nat := 7
noncomputable abbrev block_0x40efb8 : Nat := 8
noncomputable abbrev block_0x40efbd : Nat := 9
noncomputable abbrev block_0x40efbf : Nat := 10
noncomputable abbrev block_0x40efc7 : Nat := 11
noncomputable abbrev block_0x40efc9 : Nat := 12
noncomputable abbrev block_0x40efd9 : Nat := 13
noncomputable abbrev block_0x40efe5 : Nat := 14

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 15 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 15 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__stdio_read
