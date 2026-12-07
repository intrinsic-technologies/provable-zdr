/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__fmodeflags

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x55, 0xBE, 0x2B, 0x00, 0x00, 0x00, 0x48, 0x89, 0xFD, 0x53, 0xBB, 0x02, 0x00, 0x00, 0x00, 0x48,
    0x83, 0xEC, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xC0, 0x74, 0x52, 0xBE, 0x78, 0x00,
    0x00, 0x00, 0x48, 0x89, 0xEF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xBE, 0x65, 0x00, 0x00, 0x00, 0x48,
    0x89, 0xEF, 0x48, 0x89, 0xC2, 0x89, 0xD8, 0x0C, 0x80, 0x48, 0x85, 0xD2, 0x0F, 0x45, 0xD8, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xC2, 0x89, 0xD8, 0x0D, 0x00, 0x00, 0x08, 0x00, 0x48, 0x85,
    0xD2, 0x0F, 0x45, 0xD8, 0x0F, 0xB6, 0x45, 0x00, 0x3C, 0x72, 0x74, 0x0A, 0x3C, 0x77, 0x75, 0x1A,
    0x81, 0xCB, 0x40, 0x02, 0x00, 0x00, 0x48, 0x83, 0xC4, 0x08, 0x89, 0xD8, 0x5B, 0x5D, 0xC3, 0x31,
    0xDB, 0x80, 0x7D, 0x00, 0x72, 0x0F, 0x95, 0xC3, 0xEB, 0xA3, 0x89, 0xDA, 0x81, 0xCB, 0x40, 0x04,
    0x00, 0x00, 0x83, 0xCA, 0x40, 0x3C, 0x61, 0x0F, 0x45, 0xDA, 0xEB, 0xDA]
  instrs := [(0x0, 1), (0x1, 5), (0x6, 3), (0x9, 1), (0xa, 5), (0xf, 4), (0x13, 5), (0x18, 3),
    (0x1b, 2), (0x1d, 5), (0x22, 3), (0x25, 5), (0x2a, 5), (0x2f, 3), (0x32, 3), (0x35, 2),
    (0x37, 2), (0x39, 3), (0x3c, 3), (0x3f, 5), (0x44, 3), (0x47, 2), (0x49, 5), (0x4e, 3),
    (0x51, 3), (0x54, 4), (0x58, 2), (0x5a, 2), (0x5c, 2), (0x5e, 2), (0x60, 6), (0x66, 4),
    (0x6a, 2), (0x6c, 1), (0x6d, 1), (0x6e, 1), (0x6f, 2), (0x71, 4), (0x75, 3), (0x78, 2),
    (0x7a, 2), (0x7c, 6), (0x82, 3), (0x85, 2), (0x87, 3), (0x8a, 2)]
  relocs := [⟨0x14, .plt32, "strchr", (-4)⟩, ⟨0x26, .plt32, "strchr", (-4)⟩,
    ⟨0x40, .plt32, "strchr", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x9 (.node 0x18 (.node 0x35 (.node 0x66 .nil .nil) .nil)
    (.node 0x4e (.node 0x78 .nil .nil) .nil)) (.node 0x25 (.node 0x3f (.node 0x6e .nil .nil) .nil)
    (.node 0x5a (.node 0x85 .nil .nil) .nil))) (.node 0xf (.node 0x1d (.node 0x39
    (.node 0x6c .nil .nil) .nil) (.node 0x54 (.node 0x7c .nil .nil) .nil)) (.node 0x2f (.node 0x47
    (.node 0x71 .nil .nil) .nil) (.node 0x5e (.node 0x8a .nil .nil) .nil)))) (.node 0x6 (.node 0xa
    (.node 0x1b (.node 0x37 (.node 0x6a .nil .nil) .nil) (.node 0x51 (.node 0x7a .nil .nil) .nil))
    (.node 0x2a (.node 0x44 (.node 0x6f .nil .nil) .nil) (.node 0x5c
    (.node 0x87 .nil .nil) .nil))) (.node 0x13 (.node 0x22 (.node 0x3c
    (.node 0x6d .nil .nil) .nil) (.node 0x58 (.node 0x82 .nil .nil) .nil)) (.node 0x32 (.node 0x49
    (.node 0x75 .nil .nil) .nil) (.node 0x60 .nil .nil)))))
  firsts := (.node 0x0 (.node 0x7 (.node 0xc (.node 0x1f .nil .nil) .nil) (.node 0x1c
    (.node 0x28 .nil .nil) .nil)) (.node 0x9 (.node 0x14 (.node 0x24 .nil .nil) .nil)
    (.node 0x1e .nil .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 3] (.node [2, 1] (.node [2, 2, 2, 2, 2, 2, 2, 3]
    (.node [2, 2, 3, 3, 3] .nil .nil) .nil) (.node [2, 1]
    (.node [2, 2, 2, 2, 2, 0] .nil .nil) .nil)) (.node [2, 2, 3] (.node [2, 2, 2, 2, 2, 2, 2, 1]
    (.node [2, 2, 2, 0] .nil .nil) .nil) (.node [2] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffbf (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0ff3b
    (.node 0x6c00807fc0f3de .nil .nil) .nil) (.node 0x6c00807fc0f3df
    (.node 0x6c00807fc0f3db .nil .nil) .nil)) (.node 0x6dff81ffc0ff3f (.node 0x6c00807fc0f3fb
    (.node 0x6dff81ffc0ff37 .nil .nil) .nil) (.node 0x6c00807fc0f3de .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 40) (movR32R32Effect (π.pc code 40) 2 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (movR32R32Effect (π.pc code 40) 2 2 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 41) (orR32Imm32Effect (π.pc code 41) 6 3 0x440) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (orR32Imm32Effect (π.pc code 41) 6 3 0x440) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 42) (orR32Imm8Effect (π.pc code 42) 3 2 0x40) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (orR32Imm8Effect (π.pc code 42) 3 2 0x40) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 43) (cmpAlImm8Effect (π.pc code 43) 0x61) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (cmpAlImm8Effect (π.pc code 43) 0x61) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.out (π.pc code 44) (atFlags (condHolds 5) (cmovR32R32Effect (π.pc code 44) 3 3 2)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 3))) #v[57, 59, 61]
    (.letOp (n := 64) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (atFlags (condHolds 5) (cmovR32R32Effect (π.pc code 44) 3 3 2)) (Reg.operands [.gpr 3, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[57, 59, 61]
    (.terminate (.br ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 59), (3, 63), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 36) (xorR32R32Effect (π.pc code 36) 2 3 3) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (xorR32R32Effect (π.pc code 36) 2 3 3) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 37) (cmpM8Imm8Effect (π.pc code 37) 4 (.base 5 (.d8 0x0)) 0x72) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 37) (ForAllInputs (DataLoadPre (π.pc code 37) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 37) + BitVec.ofNat 64 4)) 1)) (cmpM8Imm8Effect (π.pc code 37) 4 (.base 5 (.d8 0x0)) 0x72) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 38) (atFlags (condHolds 5) (setccR8Effect (π.pc code 38) 3 3)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 3))) #v[55, 57]
    (.letOp (n := 60) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (atFlags (condHolds 5) (setccR8Effect (π.pc code 38) 3 3)) (Reg.operands [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[55, 57]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 59), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (addR64Imm8Effect (π.pc code 31) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (addR64Imm8Effect (π.pc code 31) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 32) (movR32R32Effect (π.pc code 32) 2 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (movR32R32Effect (π.pc code 32) 2 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 33) (popR64Effect (π.pc code 33) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 33) (popR64Effect (π.pc code 33) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 33) (ForAllInputs (DataPopPre (π.pc code 33))) (popR64Effect (π.pc code 33) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 62) (.out (π.pc code 34) (popR64Effect (π.pc code 34) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 34) (popR64Effect (π.pc code 34) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 34) (ForAllInputs (DataPopPre (π.pc code 34))) (popR64Effect (π.pc code 34) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 35) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[63]
    (.letOp (n := 66) (.out (π.pc code 35) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 35) (ForAllInputs (DataRetPre (π.pc code 35))) (retEffect) (Reg.operands [.gpr 4] [])) #v[63]
    (.terminate (.ret (RegMap.args [(0, 57), (1, 1), (2, 2), (3, 59), (4, 66), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 68) (some ⟨65, by decide⟩)))))))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 30) (orR32Imm32Effect (π.pc code 30) 6 3 0x240) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (orR32Imm32Effect (π.pc code 30) 6 3 0x240) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 7, RegMap.args [(1, 1), (2, 2), (3, 55), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 28) (cmpAlImm8Effect (π.pc code 28) 0x77) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (cmpAlImm8Effect (π.pc code 28) 0x77) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (movR64R64Effect (π.pc code 20) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR64R64Effect (π.pc code 20) 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 21) (movR32R32Effect (π.pc code 21) 2 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR32R32Effect (π.pc code 21) 2 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 22) (orEaxImm32Effect (π.pc code 22) 0x80000) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (orEaxImm32Effect (π.pc code 22) 0x80000) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 23) (testR64R64Effect (π.pc code 23) 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 62) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (testR64R64Effect (π.pc code 23) 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[55, 55]
    (.letOp (n := 63) (.out (π.pc code 24) (atFlags (condHolds 5) (cmovR32R32Effect (π.pc code 24) 3 3 0)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 3))) #v[3, 59, 61]
    (.letOp (n := 64) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (atFlags (condHolds 5) (cmovR32R32Effect (π.pc code 24) 3 3 0)) (Reg.operands [.gpr 3, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[3, 59, 61]
    (.letOp (n := 65) (.out (π.pc code 25) (movzxR32M8Effect (π.pc code 25) 4 0 (.base 5 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 66) (.exec (π.pc code 25) (ForAllInputs (DataLoadPre (π.pc code 25) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 25) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 25) 4 0 (.base 5 (.d8 0x0))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 67) (.out (π.pc code 26) (cmpAlImm8Effect (π.pc code 26) 0x72) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (cmpAlImm8Effect (π.pc code 26) 0x72) (Reg.operands [.gpr 0] [])) #v[65]
    (.letOp (n := 69) (.pure (condOp 4)) #v[67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 7, RegMap.args [(0, 65), (1, 1), (2, 55), (3, 63), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 5, RegMap.args [(0, 65), (1, 1), (2, 55), (3, 63), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (movR32Imm32Effect (π.pc code 12) 5 6 0x65) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movR32Imm32Effect (π.pc code 12) 5 6 0x65) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 13) (movR64R64Effect (π.pc code 13) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movR64R64Effect (π.pc code 13) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 14) (movR64R64Effect (π.pc code 14) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (movR64R64Effect (π.pc code 14) 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.out (π.pc code 15) (movR32R32Effect (π.pc code 15) 2 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR32R32Effect (π.pc code 15) 2 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 63) (.out (π.pc code 16) (orAlImm8Effect (π.pc code 16) 0x80) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (orAlImm8Effect (π.pc code 16) 0x80) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 17) (testR64R64Effect (π.pc code 17) 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[59, 59]
    (.letOp (n := 66) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (testR64R64Effect (π.pc code 17) 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[59, 59]
    (.letOp (n := 67) (.out (π.pc code 18) (atFlags (condHolds 5) (cmovR32R32Effect (π.pc code 18) 3 3 0)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 3))) #v[3, 63, 65]
    (.letOp (n := 68) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (atFlags (condHolds 5) (cmovR32R32Effect (π.pc code 18) 3 3 0)) (Reg.operands [.gpr 3, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[3, 63, 65]
    (.letOp (n := 69) (.out (π.pc code 19) (callEffect (fun _ => (π.sym "strchr")) (π.pc code 20)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 70) (.exec (π.pc code 19) (ForAllInputs (DataPushPre (π.pc code 19))) (callEffect (fun _ => (π.sym "strchr")) (π.pc code 20)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 71) (.const ⟨64, π.pc code 20⟩) #v[]
    (.terminate (.call ⟨.fn "strchr", RegMap.args [(0, 63), (1, 1), (2, 59), (3, 67), (4, 69), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ { target := .local 4, kept := #v[], arity := rfl, guard := some (Fin.last 71) }))))))))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (movR32Imm32Effect (π.pc code 9) 5 6 0x78) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR32Imm32Effect (π.pc code 9) 5 6 0x78) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 10) (movR64R64Effect (π.pc code 10) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (movR64R64Effect (π.pc code 10) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 11) (callEffect (fun _ => (π.sym "strchr")) (π.pc code 12)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 11) (ForAllInputs (DataPushPre (π.pc code 11))) (callEffect (fun _ => (π.sym "strchr")) (π.pc code 12)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 12⟩) #v[]
    (.terminate (.call ⟨.fn "strchr", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 7) (testR64R64Effect (π.pc code 7) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (testR64R64Effect (π.pc code 7) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[4, 5]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[4, 5]
    (.letOp (n := 57) (.out (π.pc code 1) (movR32Imm32Effect (π.pc code 1) 5 6 0x2b) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR32Imm32Effect (π.pc code 1) 5 6 0x2b) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 5 7) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7] []) (.reg (.gpr 5))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 5 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[55, 3]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 63) (.out (π.pc code 4) (movR32Imm32Effect (π.pc code 4) 5 3 0x2) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR32Imm32Effect (π.pc code 4) 5 3 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 5) (subR64Imm8Effect (π.pc code 5) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (subR64Imm8Effect (π.pc code 5) 4 0x8) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 6) (callEffect (fun _ => (π.sym "strchr")) (π.pc code 7)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (callEffect (fun _ => (π.sym "strchr")) (π.pc code 7)) (Reg.operands [.gpr 4] [])) #v[65]
    (.letOp (n := 69) (.const ⟨64, π.pc code 7⟩) #v[]
    (.terminate (.call ⟨.fn "strchr", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 63), (4, 67), (5, 59), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 69) }))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node (b5 π) (.node
    (b9 π) .nil .nil) .nil)) (.node (b2 π) (.node (b4 π) (.node (b8 π) .nil .nil) .nil) (.node
    (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__fmodeflags", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40ed2b : Nat := 0
noncomputable abbrev block_0x40ed43 : Nat := 1
noncomputable abbrev block_0x40ed48 : Nat := 2
noncomputable abbrev block_0x40ed55 : Nat := 3
noncomputable abbrev block_0x40ed6f : Nat := 4
noncomputable abbrev block_0x40ed87 : Nat := 5
noncomputable abbrev block_0x40ed8b : Nat := 6
noncomputable abbrev block_0x40ed91 : Nat := 7
noncomputable abbrev block_0x40ed9a : Nat := 8
noncomputable abbrev block_0x40eda5 : Nat := 9

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 10 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 10 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__fmodeflags
