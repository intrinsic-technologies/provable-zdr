/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Stos
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.Lift.Rep
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.memset

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x48, 0x0F, 0xB6, 0xC6, 0x49, 0xB8, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x49, 0x0F,
    0xAF, 0xC0, 0x48, 0x83, 0xFA, 0x7E, 0x77, 0x78, 0x85, 0xD2, 0x74, 0x70, 0x40, 0x88, 0x37, 0x40,
    0x88, 0x74, 0x17, 0xFF, 0x83, 0xFA, 0x02, 0x76, 0x63, 0x66, 0x89, 0x47, 0x01, 0x66, 0x89, 0x44,
    0x17, 0xFD, 0x83, 0xFA, 0x06, 0x76, 0x55, 0x89, 0x47, 0x03, 0x89, 0x44, 0x17, 0xF9, 0x83, 0xFA,
    0x0E, 0x76, 0x49, 0x48, 0x89, 0x47, 0x07, 0x48, 0x89, 0x44, 0x17, 0xF1, 0x83, 0xFA, 0x1E, 0x76,
    0x3B, 0x48, 0x89, 0x47, 0x0F, 0x48, 0x89, 0x47, 0x17, 0x48, 0x89, 0x44, 0x17, 0xE1, 0x48, 0x89,
    0x44, 0x17, 0xE9, 0x83, 0xFA, 0x3E, 0x76, 0x24, 0x48, 0x89, 0x47, 0x1F, 0x48, 0x89, 0x47, 0x27,
    0x48, 0x89, 0x47, 0x2F, 0x48, 0x89, 0x47, 0x37, 0x48, 0x89, 0x44, 0x17, 0xC1, 0x48, 0x89, 0x44,
    0x17, 0xC9, 0x48, 0x89, 0x44, 0x17, 0xD1, 0x48, 0x89, 0x44, 0x17, 0xD9, 0x48, 0x89, 0xF8, 0xC3,
    0xF7, 0xC7, 0x0F, 0x00, 0x00, 0x00, 0x49, 0x89, 0xF8, 0x48, 0x89, 0x44, 0x17, 0xF8, 0x48, 0x89,
    0xD1, 0x75, 0x0B, 0x48, 0xC1, 0xE9, 0x03, 0xF3, 0x48, 0xAB, 0x4C, 0x89, 0xC0, 0xC3, 0x31, 0xD2,
    0x29, 0xFA, 0x83, 0xE2, 0x0F, 0x48, 0x89, 0x07, 0x48, 0x89, 0x47, 0x08, 0x48, 0x29, 0xD1, 0x48,
    0x01, 0xD7, 0xEB, 0xDF]
  instrs := [(0x0, 4), (0x4, 10), (0xe, 4), (0x12, 4), (0x16, 2), (0x18, 2), (0x1a, 2), (0x1c, 3),
    (0x1f, 5), (0x24, 3), (0x27, 2), (0x29, 4), (0x2d, 5), (0x32, 3), (0x35, 2), (0x37, 3),
    (0x3a, 4), (0x3e, 3), (0x41, 2), (0x43, 4), (0x47, 5), (0x4c, 3), (0x4f, 2), (0x51, 4),
    (0x55, 4), (0x59, 5), (0x5e, 5), (0x63, 3), (0x66, 2), (0x68, 4), (0x6c, 4), (0x70, 4),
    (0x74, 4), (0x78, 5), (0x7d, 5), (0x82, 5), (0x87, 5), (0x8c, 3), (0x8f, 1), (0x90, 6),
    (0x96, 3), (0x99, 5), (0x9e, 3), (0xa1, 2), (0xa3, 4), (0xa7, 3), (0xaa, 3), (0xad, 1),
    (0xae, 2), (0xb0, 2), (0xb2, 3), (0xb5, 3), (0xb8, 4), (0xbc, 3), (0xbf, 3), (0xc2, 2)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x4 (.node 0x12 (.node 0x1c (.node 0x37 (.node 0x70 .nil .nil)
    (.node 0xad .nil .nil)) (.node 0x51 (.node 0x90 .nil .nil) (.node 0xc2 .nil .nil)))
    (.node 0x29 (.node 0x43 (.node 0x82 .nil .nil) (.node 0xb5 .nil .nil)) (.node 0x63
    (.node 0xa1 .nil .nil) .nil))) (.node 0x18 (.node 0x24 (.node 0x3e (.node 0x78 .nil .nil)
    (.node 0xb0 .nil .nil)) (.node 0x59 (.node 0x99 .nil .nil) .nil)) (.node 0x32 (.node 0x4c
    (.node 0x8c .nil .nil) (.node 0xbc .nil .nil)) (.node 0x68 (.node 0xa7 .nil .nil) .nil))))
    (.node 0xe (.node 0x16 (.node 0x1f (.node 0x3a (.node 0x74 .nil .nil) (.node 0xae .nil .nil))
    (.node 0x55 (.node 0x96 .nil .nil) .nil)) (.node 0x2d (.node 0x47 (.node 0x87 .nil .nil)
    (.node 0xb8 .nil .nil)) (.node 0x66 (.node 0xa3 .nil .nil) .nil))) (.node 0x1a (.node 0x27
    (.node 0x41 (.node 0x7d .nil .nil) (.node 0xb2 .nil .nil)) (.node 0x5e
    (.node 0x9e .nil .nil) .nil)) (.node 0x35 (.node 0x4f (.node 0x8f .nil .nil)
    (.node 0xbf .nil .nil)) (.node 0x6c (.node 0xaa .nil .nil) .nil)))))
  firsts := (.node 0x0 (.node 0x5 (.node 0xb (.node 0x1d .nil .nil) (.node 0x2d .nil .nil))
    (.node 0x13 (.node 0x27 .nil .nil) (.node 0x30 .nil .nil))) (.node 0x7 (.node 0xf
    (.node 0x25 .nil .nil) (.node 0x2e .nil .nil)) (.node 0x17 (.node 0x2c .nil .nil) .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 3, 1] (.node [2, 1] (.node [1, 1, 3, 1]
    (.node [1, 1, 1, 1, 1, 1, 1, 1] .nil .nil) (.node [4] .nil .nil)) (.node [1, 1, 3, 1]
    (.node [2, 2, 1, 2, 1] .nil .nil) (.node [2, 2, 2, 1, 1, 2, 2, 0] .nil .nil)))
    (.node [1, 1, 3, 1] (.node [1, 1, 3, 1] (.node [2, 3] .nil .nil) (.node [2, 3] .nil .nil))
    (.node [1, 1, 1, 1, 3, 1] (.node [2] .nil .nil) .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fefe (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffff .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0fefd .nil .nil) (.node 0x6dff81ffc0fffb .nil .nil)))
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fffe .nil .nil)
    (.node 0x6dff81ffc0fffe .nil .nil)) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffff .nil .nil) .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 48) (xorR32R32Effect (π.pc code 48) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (xorR32R32Effect (π.pc code 48) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 49) (subR32R32Effect (π.pc code 49) 2 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 7] []) (.reg (.gpr 2))) #v[55, 7]
    (.letOp (n := 58) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (subR32R32Effect (π.pc code 49) 2 2 7) (Reg.operands [.gpr 2, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 59) (.out (π.pc code 50) (andR32Imm8Effect (π.pc code 50) 3 2 0xf) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (andR32Imm8Effect (π.pc code 50) 3 2 0xf) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 51) (ForAllInputs (DataStorePre (π.pc code 51) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 51) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 51) 0 (.base 7 .none)) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.letOp (n := 62) (.exec (π.pc code 52) (ForAllInputs (DataStorePre (π.pc code 52) (fun s => AddrMode.addr (.base 7 (.d8 0x8)) s ((π.pc code 52) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 52) 0 (.base 7 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.letOp (n := 63) (.out (π.pc code 53) (subR64R64Effect (π.pc code 53) 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 2] []) (.reg (.gpr 1))) #v[1, 59]
    (.letOp (n := 64) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (subR64R64Effect (π.pc code 53) 1 2) (Reg.operands [.gpr 1, .gpr 2] [])) #v[1, 59]
    (.letOp (n := 65) (.out (π.pc code 54) (addR64R64Effect (π.pc code 54) 7 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 2] []) (.reg (.gpr 7))) #v[7, 59]
    (.letOp (n := 66) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (addR64R64Effect (π.pc code 54) 7 2) (Reg.operands [.gpr 7, .gpr 2] [])) #v[7, 59]
    (.terminate (.br ⟨.local 10, RegMap.args [(0, 0), (1, 63), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 46) (movR64R64Effect (π.pc code 46) 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (movR64R64Effect (π.pc code 46) 0 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 47) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 47) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 47) (ForAllInputs (DataRetPre (π.pc code 47))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 45) (repStosStepEffect 64 (π.pc code 45) 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 7))) #v[0, 7, 1, 22]
    (.letOp (n := 56) (.out (π.pc code 45) (repStosStepEffect 64 (π.pc code 45) 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 1))) #v[0, 7, 1, 22]
    (.letOp (n := 57) (.exec (π.pc code 45) (ForAllInputs (RepStosStepPre (π.pc code 45) 8)) (repStosStepEffect 64 (π.pc code 45) 3) (Reg.operands [.gpr 0, .gpr 7, .gpr 1, .df] [])) #v[0, 7, 1, 22]
    (.letOp (n := 58) (.pure nonzeroOp) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 11, RegMap.args [(0, 0), (1, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 44) (shrR64Effect (π.pc code 44) 4 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (shrR64Effect (π.pc code 44) 4 1 3) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[1]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (testR32Imm32Effect (π.pc code 39) 6 7 0xf) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (testR32Imm32Effect (π.pc code 39) 6 7 0xf) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 40) (movR64R64Effect (π.pc code 40) 8 7) (EffectPart.reads (.reg (.gpr 8)) [.gpr 7] []) (.reg (.gpr 8))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (movR64R64Effect (π.pc code 40) 8 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.exec (π.pc code 41) (ForAllInputs (DataStorePre (π.pc code 41) (fun s => AddrMode.addr (.sib 7 (some 2) 0 (.d8 0xf8)) s ((π.pc code 41) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 41) 0 (.sib 7 (some 2) 0 (.d8 0xf8))) (Reg.operands [.gpr 0, .gpr 7, .gpr 2] [])) #v[0, 7, 2]
    (.letOp (n := 60) (.out (π.pc code 42) (movR64R64Effect (π.pc code 42) 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 61) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (movR64R64Effect (π.pc code 42) 1 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 62) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 62) ⟨.local 13, RegMap.args [(0, 0), (1, 60), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 60), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 37) (movR64R64Effect (π.pc code 37) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (movR64R64Effect (π.pc code 37) 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 38) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 38) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 38) (ForAllInputs (DataRetPre (π.pc code 38))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 29) (ForAllInputs (DataStorePre (π.pc code 29) (fun s => AddrMode.addr (.base 7 (.d8 0x1f)) s ((π.pc code 29) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 29) 0 (.base 7 (.d8 0x1f))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.letOp (n := 56) (.exec (π.pc code 30) (ForAllInputs (DataStorePre (π.pc code 30) (fun s => AddrMode.addr (.base 7 (.d8 0x27)) s ((π.pc code 30) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 30) 0 (.base 7 (.d8 0x27))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.letOp (n := 57) (.exec (π.pc code 31) (ForAllInputs (DataStorePre (π.pc code 31) (fun s => AddrMode.addr (.base 7 (.d8 0x2f)) s ((π.pc code 31) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 31) 0 (.base 7 (.d8 0x2f))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.letOp (n := 58) (.exec (π.pc code 32) (ForAllInputs (DataStorePre (π.pc code 32) (fun s => AddrMode.addr (.base 7 (.d8 0x37)) s ((π.pc code 32) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 32) 0 (.base 7 (.d8 0x37))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.letOp (n := 59) (.exec (π.pc code 33) (ForAllInputs (DataStorePre (π.pc code 33) (fun s => AddrMode.addr (.sib 7 (some 2) 0 (.d8 0xc1)) s ((π.pc code 33) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 33) 0 (.sib 7 (some 2) 0 (.d8 0xc1))) (Reg.operands [.gpr 0, .gpr 7, .gpr 2] [])) #v[0, 7, 2]
    (.letOp (n := 60) (.exec (π.pc code 34) (ForAllInputs (DataStorePre (π.pc code 34) (fun s => AddrMode.addr (.sib 7 (some 2) 0 (.d8 0xc9)) s ((π.pc code 34) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 34) 0 (.sib 7 (some 2) 0 (.d8 0xc9))) (Reg.operands [.gpr 0, .gpr 7, .gpr 2] [])) #v[0, 7, 2]
    (.letOp (n := 61) (.exec (π.pc code 35) (ForAllInputs (DataStorePre (π.pc code 35) (fun s => AddrMode.addr (.sib 7 (some 2) 0 (.d8 0xd1)) s ((π.pc code 35) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 35) 0 (.sib 7 (some 2) 0 (.d8 0xd1))) (Reg.operands [.gpr 0, .gpr 7, .gpr 2] [])) #v[0, 7, 2]
    (.letOp (n := 62) (.exec (π.pc code 36) (ForAllInputs (DataStorePre (π.pc code 36) (fun s => AddrMode.addr (.sib 7 (some 2) 0 (.d8 0xd9)) s ((π.pc code 36) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 36) 0 (.sib 7 (some 2) 0 (.d8 0xd9))) (Reg.operands [.gpr 0, .gpr 7, .gpr 2] [])) #v[0, 7, 2]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 23) (ForAllInputs (DataStorePre (π.pc code 23) (fun s => AddrMode.addr (.base 7 (.d8 0xf)) s ((π.pc code 23) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 23) 0 (.base 7 (.d8 0xf))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.letOp (n := 56) (.exec (π.pc code 24) (ForAllInputs (DataStorePre (π.pc code 24) (fun s => AddrMode.addr (.base 7 (.d8 0x17)) s ((π.pc code 24) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 24) 0 (.base 7 (.d8 0x17))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.letOp (n := 57) (.exec (π.pc code 25) (ForAllInputs (DataStorePre (π.pc code 25) (fun s => AddrMode.addr (.sib 7 (some 2) 0 (.d8 0xe1)) s ((π.pc code 25) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 25) 0 (.sib 7 (some 2) 0 (.d8 0xe1))) (Reg.operands [.gpr 0, .gpr 7, .gpr 2] [])) #v[0, 7, 2]
    (.letOp (n := 58) (.exec (π.pc code 26) (ForAllInputs (DataStorePre (π.pc code 26) (fun s => AddrMode.addr (.sib 7 (some 2) 0 (.d8 0xe9)) s ((π.pc code 26) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 26) 0 (.sib 7 (some 2) 0 (.d8 0xe9))) (Reg.operands [.gpr 0, .gpr 7, .gpr 2] [])) #v[0, 7, 2]
    (.letOp (n := 59) (.out (π.pc code 27) (cmpR32Imm8Effect (π.pc code 27) 3 2 0x3e) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[2]
    (.letOp (n := 60) (.out (π.pc code 27) (cmpR32Imm8Effect (π.pc code 27) 3 2 0x3e) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 61) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (cmpR32Imm8Effect (π.pc code 27) 3 2 0x3e) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 62) (.pure (condOp 6)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 19) (ForAllInputs (DataStorePre (π.pc code 19) (fun s => AddrMode.addr (.base 7 (.d8 0x7)) s ((π.pc code 19) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 19) 0 (.base 7 (.d8 0x7))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.letOp (n := 56) (.exec (π.pc code 20) (ForAllInputs (DataStorePre (π.pc code 20) (fun s => AddrMode.addr (.sib 7 (some 2) 0 (.d8 0xf1)) s ((π.pc code 20) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 20) 0 (.sib 7 (some 2) 0 (.d8 0xf1))) (Reg.operands [.gpr 0, .gpr 7, .gpr 2] [])) #v[0, 7, 2]
    (.letOp (n := 57) (.out (π.pc code 21) (cmpR32Imm8Effect (π.pc code 21) 3 2 0x1e) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[2]
    (.letOp (n := 58) (.out (π.pc code 21) (cmpR32Imm8Effect (π.pc code 21) 3 2 0x1e) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (cmpR32Imm8Effect (π.pc code 21) 3 2 0x1e) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 60) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 15) (ForAllInputs (DataStorePre (π.pc code 15) (fun s => AddrMode.addr (.base 7 (.d8 0x3)) s ((π.pc code 15) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 15) 0 (.base 7 (.d8 0x3))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.letOp (n := 56) (.exec (π.pc code 16) (ForAllInputs (DataStorePre (π.pc code 16) (fun s => AddrMode.addr (.sib 7 (some 2) 0 (.d8 0xf9)) s ((π.pc code 16) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 16) 0 (.sib 7 (some 2) 0 (.d8 0xf9))) (Reg.operands [.gpr 0, .gpr 7, .gpr 2] [])) #v[0, 7, 2]
    (.letOp (n := 57) (.out (π.pc code 17) (cmpR32Imm8Effect (π.pc code 17) 3 2 0xe) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[2]
    (.letOp (n := 58) (.out (π.pc code 17) (cmpR32Imm8Effect (π.pc code 17) 3 2 0xe) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (cmpR32Imm8Effect (π.pc code 17) 3 2 0xe) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 60) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 11) (ForAllInputs (DataStorePre (π.pc code 11) (fun s => AddrMode.addr (.base 7 (.d8 0x1)) s ((π.pc code 11) + BitVec.ofNat 64 4)) 2)) (movM16R16Effect (π.pc code 11) 4 0 (.base 7 (.d8 0x1))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.letOp (n := 56) (.exec (π.pc code 12) (ForAllInputs (DataStorePre (π.pc code 12) (fun s => AddrMode.addr (.sib 7 (some 2) 0 (.d8 0xfd)) s ((π.pc code 12) + BitVec.ofNat 64 5)) 2)) (movM16R16Effect (π.pc code 12) 5 0 (.sib 7 (some 2) 0 (.d8 0xfd))) (Reg.operands [.gpr 0, .gpr 7, .gpr 2] [])) #v[0, 7, 2]
    (.letOp (n := 57) (.out (π.pc code 13) (cmpR32Imm8Effect (π.pc code 13) 3 2 0x6) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[2]
    (.letOp (n := 58) (.out (π.pc code 13) (cmpR32Imm8Effect (π.pc code 13) 3 2 0x6) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (cmpR32Imm8Effect (π.pc code 13) 3 2 0x6) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 60) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 7) (ForAllInputs (DataStorePre (π.pc code 7) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 7) + BitVec.ofNat 64 3)) 1)) (movM8R8Effect (π.pc code 7) 3 6 (.base 7 .none)) (Reg.operands [.gpr 6, .gpr 7] [])) #v[6, 7]
    (.letOp (n := 56) (.exec (π.pc code 8) (ForAllInputs (DataStorePre (π.pc code 8) (fun s => AddrMode.addr (.sib 7 (some 2) 0 (.d8 0xff)) s ((π.pc code 8) + BitVec.ofNat 64 5)) 1)) (movM8R8Effect (π.pc code 8) 5 6 (.sib 7 (some 2) 0 (.d8 0xff))) (Reg.operands [.gpr 6, .gpr 7, .gpr 2] [])) #v[6, 7, 2]
    (.letOp (n := 57) (.out (π.pc code 9) (cmpR32Imm8Effect (π.pc code 9) 3 2 0x2) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[2]
    (.letOp (n := 58) (.out (π.pc code 9) (cmpR32Imm8Effect (π.pc code 9) 3 2 0x2) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (cmpR32Imm8Effect (π.pc code 9) 3 2 0x2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 60) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 5) (testR32R32Effect (π.pc code 5) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 56) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (testR32R32Effect (π.pc code 5) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movzxR32R8Effect (π.pc code 0) 4 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movzxR32R8Effect (π.pc code 0) 4 0 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64Imm64Effect (π.pc code 1) 8 0x101010101010101) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64Imm64Effect (π.pc code 1) 8 0x101010101010101) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 2) (imulR64R64Effect (π.pc code 2) 4 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 8] []) (.reg (.gpr 0))) #v[55, 57]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (imulR64R64Effect (π.pc code 2) 4 0 8) (Reg.operands [.gpr 0, .gpr 8] [])) #v[55, 57]
    (.letOp (n := 61) (.out (π.pc code 3) (cmpR64Imm8Effect (π.pc code 3) 2 0x7e) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[2]
    (.letOp (n := 62) (.out (π.pc code 3) (cmpR64Imm8Effect (π.pc code 3) 2 0x7e) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 63) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (cmpR64Imm8Effect (π.pc code 3) 2 0x7e) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 64) (.pure (condOp 7)) #v[61, 62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 9, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 1, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) (.node (b11 π) .nil .nil))
    (.node (b5 π) (.node (b9 π) .nil .nil) (.node (b13 π) .nil .nil))) (.node (b2 π) (.node (b4 π)
    (.node (b8 π) .nil .nil) (.node (b12 π) .nil .nil)) (.node (b6 π) (.node
    (b10 π) .nil .nil) .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"memset", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40c4cc : Nat := 0
noncomputable abbrev block_0x40c4e4 : Nat := 1
noncomputable abbrev block_0x40c4e8 : Nat := 2
noncomputable abbrev block_0x40c4f5 : Nat := 3
noncomputable abbrev block_0x40c503 : Nat := 4
noncomputable abbrev block_0x40c50f : Nat := 5
noncomputable abbrev block_0x40c51d : Nat := 6
noncomputable abbrev block_0x40c534 : Nat := 7
noncomputable abbrev block_0x40c558 : Nat := 8
noncomputable abbrev block_0x40c55c : Nat := 9
noncomputable abbrev block_0x40c56f : Nat := 10
noncomputable abbrev block_0x40c573 : Nat := 11
noncomputable abbrev block_0x40c576 : Nat := 12
noncomputable abbrev block_0x40c57a : Nat := 13

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 14 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 14 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.memset
