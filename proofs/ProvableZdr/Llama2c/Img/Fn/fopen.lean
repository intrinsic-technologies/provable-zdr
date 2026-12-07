/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movsx
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.fopen

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x55, 0x41, 0x54, 0x55, 0x48, 0x89, 0xFD, 0x48, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x53,
    0x48, 0x89, 0xF3, 0x48, 0x83, 0xEC, 0x08, 0x0F, 0xBE, 0x36, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x85, 0xC0, 0x74, 0x77, 0x48, 0x89, 0xDF, 0x41, 0xBC, 0x02, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x48, 0x89, 0xEF, 0xBA, 0xB6, 0x01, 0x00, 0x00, 0x89, 0xC6, 0x41, 0x89, 0xC5, 0x4C,
    0x89, 0xE0, 0x81, 0xCE, 0x00, 0x80, 0x00, 0x00, 0x48, 0x63, 0xF6, 0x0F, 0x05, 0x48, 0x89, 0xC7,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xC5, 0x41, 0x89, 0xC0, 0x85, 0xC0, 0x78, 0x47, 0x41,
    0x81, 0xE5, 0x00, 0x00, 0x08, 0x00, 0x74, 0x12, 0x48, 0x63, 0xF8, 0x4C, 0x89, 0xE6, 0xB8, 0x48,
    0x00, 0x00, 0x00, 0xBA, 0x01, 0x00, 0x00, 0x00, 0x0F, 0x05, 0x48, 0x89, 0xDE, 0x44, 0x89, 0xC7,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xC2, 0x48, 0x85, 0xC0, 0x74, 0x1D, 0x48, 0x83, 0xC4,
    0x08, 0x48, 0x89, 0xD0, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0xC3, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0xC7, 0x00, 0x16, 0x00, 0x00, 0x00, 0x31, 0xD2, 0xEB, 0xE3, 0x48, 0x63, 0xFD, 0xB8, 0x03, 0x00,
    0x00, 0x00, 0x0F, 0x05, 0xEB, 0xD7]
  instrs := [(0x0, 2), (0x2, 2), (0x4, 1), (0x5, 3), (0x8, 7), (0xf, 1), (0x10, 3), (0x13, 4),
    (0x17, 3), (0x1a, 5), (0x1f, 3), (0x22, 2), (0x24, 3), (0x27, 6), (0x2d, 5), (0x32, 3),
    (0x35, 5), (0x3a, 2), (0x3c, 3), (0x3f, 3), (0x42, 6), (0x48, 3), (0x4b, 2), (0x4d, 3),
    (0x50, 5), (0x55, 3), (0x58, 3), (0x5b, 2), (0x5d, 2), (0x5f, 7), (0x66, 2), (0x68, 3),
    (0x6b, 3), (0x6e, 5), (0x73, 5), (0x78, 2), (0x7a, 3), (0x7d, 3), (0x80, 5), (0x85, 3),
    (0x88, 3), (0x8b, 2), (0x8d, 4), (0x91, 3), (0x94, 1), (0x95, 1), (0x96, 2), (0x98, 2),
    (0x9a, 1), (0x9b, 5), (0xa0, 6), (0xa6, 2), (0xa8, 2), (0xaa, 3), (0xad, 5), (0xb2, 2),
    (0xb4, 2)]
  relocs := [⟨0xb, .pc32, ".rodata", 289⟩, ⟨0x1b, .plt32, "strchr", (-4)⟩,
    ⟨0x2e, .plt32, "__fmodeflags", (-4)⟩, ⟨0x51, .plt32, "__syscall_ret", (-4)⟩,
    ⟨0x81, .plt32, "__fdopen", (-4)⟩, ⟨0x9c, .plt32, "__errno_location", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x5 (.node 0x13 (.node 0x32 (.node 0x68 .nil .nil)
    (.node 0x98 .nil .nil)) (.node 0x4d (.node 0x85 .nil .nil) (.node 0xb2 .nil .nil)))
    (.node 0x22 (.node 0x3f (.node 0x78 .nil .nil) (.node 0xa6 .nil .nil)) (.node 0x5b
    (.node 0x91 .nil .nil) .nil))) (.node 0xf (.node 0x1a (.node 0x3a (.node 0x6e .nil .nil)
    (.node 0x9b .nil .nil)) (.node 0x55 (.node 0x8b .nil .nil) .nil)) (.node 0x27 (.node 0x48
    (.node 0x7d .nil .nil) (.node 0xaa .nil .nil)) (.node 0x5f (.node 0x95 .nil .nil) .nil))))
    (.node 0x4 (.node 0x8 (.node 0x17 (.node 0x35 (.node 0x6b .nil .nil) (.node 0x9a .nil .nil))
    (.node 0x50 (.node 0x88 .nil .nil) (.node 0xb4 .nil .nil))) (.node 0x24 (.node 0x42
    (.node 0x7a .nil .nil) (.node 0xa8 .nil .nil)) (.node 0x5d (.node 0x94 .nil .nil) .nil)))
    (.node 0x10 (.node 0x1f (.node 0x3c (.node 0x73 .nil .nil) (.node 0xa0 .nil .nil)) (.node 0x58
    (.node 0x8d .nil .nil) .nil)) (.node 0x2d (.node 0x4b (.node 0x80 .nil .nil)
    (.node 0xad .nil .nil)) (.node 0x66 (.node 0x96 .nil .nil) .nil)))))
  firsts := (.node 0x0 (.node 0xa (.node 0xf (.node 0x1d (.node 0x33 .nil .nil) .nil)
    (.node 0x27 .nil .nil)) (.node 0x17 (.node 0x23 (.node 0x37 .nil .nil) .nil)
    (.node 0x31 .nil .nil))) (.node 0xc (.node 0x16 (.node 0x1f (.node 0x35 .nil .nil) .nil)
    (.node 0x2a .nil .nil)) (.node 0x19 (.node 0x24 (.node 0x38 .nil .nil) .nil)
    (.node 0x32 .nil .nil))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (.node [2, 1] (.node [2, 2, 2, 2, 2, 2, 2] (.node [3, 1]
    (.node [2, 0] .nil .nil) .nil) (.node [2, 2, 1] .nil .nil)) (.node [2, 3] (.node [0]
    (.node [0] .nil .nil) .nil) (.node [3] .nil .nil))) (.node [2, 2, 3] (.node [0]
    (.node [2, 2, 2, 2] (.node [2, 2] .nil .nil) .nil) (.node [2, 2, 3, 3, 3, 3, 3] .nil .nil))
    (.node [2, 2, 2, 1] (.node [2, 2, 3] (.node [0] .nil .nil) .nil) (.node [1] .nil .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff (.node 0x6c00807fc0d339 (.node 0x6dff81ffc0ff3f
    (.node 0x6dff81ffc0cfd2 .nil .nil) .nil) (.node 0x6dff81ffc0cff3 .nil .nil))
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0f7fd (.node 0x6dff81ffc0c7d5 .nil .nil) .nil)
    (.node 0x6dff81ffc0ffff .nil .nil))) (.node 0x6dff81ffc0ef7f (.node 0x6c00807fc0f3fd
    (.node 0x6dff81ffc0f739 (.node 0x6dff81ffc0c774 .nil .nil) .nil)
    (.node 0x6dff81ffc0cfd6 .nil .nil)) (.node 0x6dff81ffc0fedf (.node 0x6dff81ffc0ff3f
    (.node 0x6dff81ffc0cfd6 .nil .nil) .nil) (.node 0x6dff81ffc0cfd3 .nil .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b18 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 12, RegMap.args (entryMap (live 18)) 55⟩)

@[cfg_block] noncomputable def b17 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 17)) 55⟩ { target := .local 18, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (movsxdR64R32Effect (π.pc code 53) 3 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (movsxdR64R32Effect (π.pc code 53) 3 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 54) (movR32Imm32Effect (π.pc code 54) 5 0 0x3) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (movR32Imm32Effect (π.pc code 54) 5 0 0x3) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 17, RegMap.args [(0, 57), (2, 2), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 51) (xorR32R32Effect (π.pc code 51) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (xorR32R32Effect (π.pc code 51) 2 2 2) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 12, RegMap.args [(1, 1), (2, 55), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 50) (ForAllInputs (DataStorePre (π.pc code 50) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 50) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 50) 6 (.base 0 .none) 0x16) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 0), (1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 49) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 50)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 49) (ForAllInputs (DataPushPre (π.pc code 49))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 50)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 50⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 14, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 42) (addR64Imm8Effect (π.pc code 42) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (addR64Imm8Effect (π.pc code 42) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 43) (movR64R64Effect (π.pc code 43) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (movR64R64Effect (π.pc code 43) 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 44) (popR64Effect (π.pc code 44) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 44) (popR64Effect (π.pc code 44) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 44) (ForAllInputs (DataPopPre (π.pc code 44))) (popR64Effect (π.pc code 44) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 62) (.out (π.pc code 45) (popR64Effect (π.pc code 45) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 45) (popR64Effect (π.pc code 45) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 45) (ForAllInputs (DataPopPre (π.pc code 45))) (popR64Effect (π.pc code 45) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 46) (popR64Effect (π.pc code 46) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[63]
    (.letOp (n := 66) (.out (π.pc code 46) (popR64Effect (π.pc code 46) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 46) (ForAllInputs (DataPopPre (π.pc code 46))) (popR64Effect (π.pc code 46) 2 12) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 68) (.out (π.pc code 47) (popR64Effect (π.pc code 47) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[66]
    (.letOp (n := 69) (.out (π.pc code 47) (popR64Effect (π.pc code 47) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 47) (ForAllInputs (DataPopPre (π.pc code 47))) (popR64Effect (π.pc code 47) 2 13) (Reg.operands [.gpr 4] [])) #v[66]
    (.letOp (n := 71) (.out (π.pc code 48) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[69]
    (.letOp (n := 72) (.out (π.pc code 48) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 73) (.exec (π.pc code 48) (ForAllInputs (DataRetPre (π.pc code 48))) (retEffect) (Reg.operands [.gpr 4] [])) #v[69]
    (.terminate (.ret (RegMap.args [(0, 57), (1, 1), (2, 2), (3, 59), (4, 72), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74) (some ⟨71, by decide⟩)))))))))))))))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (movR64R64Effect (π.pc code 39) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (movR64R64Effect (π.pc code 39) 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 40) (testR64R64Effect (π.pc code 40) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (testR64R64Effect (π.pc code 40) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 36) (movR64R64Effect (π.pc code 36) 6 3) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (movR64R64Effect (π.pc code 36) 6 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 37) (movR32R32Effect (π.pc code 37) 3 7 8) (EffectPart.reads (.reg (.gpr 7)) [.gpr 8] []) (.reg (.gpr 7))) #v[8]
    (.letOp (n := 58) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (movR32R32Effect (π.pc code 37) 3 7 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 59) (.out (π.pc code 38) (callEffect (fun _ => (π.sym "__fdopen")) (π.pc code 39)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 38) (ForAllInputs (DataPushPre (π.pc code 38))) (callEffect (fun _ => (π.sym "__fdopen")) (π.pc code 39)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 39⟩) #v[]
    (.terminate (.call ⟨.fn "__fdopen", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 11, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b9 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 9)) 55⟩ { target := .local 10, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (movsxdR64R32Effect (π.pc code 31) 3 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (movsxdR64R32Effect (π.pc code 31) 3 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 32) (movR64R64Effect (π.pc code 32) 6 12) (EffectPart.reads (.reg (.gpr 6)) [.gpr 12] []) (.reg (.gpr 6))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (movR64R64Effect (π.pc code 32) 6 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 33) (movR32Imm32Effect (π.pc code 33) 5 0 0x48) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movR32Imm32Effect (π.pc code 33) 5 0 0x48) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 34) (movR32Imm32Effect (π.pc code 34) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (movR32Imm32Effect (π.pc code 34) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 9, RegMap.args [(0, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 29) (andR32Imm32Effect (π.pc code 29) 7 13 0x80000) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 56) (.out (π.pc code 29) (andR32Imm32Effect (π.pc code 29) 7 13 0x80000) (EffectPart.reads (.flag .ZF) [.gpr 13] []) (.flag .ZF)) #v[13]
    (.letOp (n := 57) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (andR32Imm32Effect (π.pc code 29) 7 13 0x80000) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 58) (.pure (condOp 4)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (movR64R64Effect (π.pc code 25) 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 0] []) (.reg (.gpr 5))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (movR64R64Effect (π.pc code 25) 5 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 26) (movR32R32Effect (π.pc code 26) 3 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (movR32R32Effect (π.pc code 26) 3 8 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 27) (testR32R32Effect (π.pc code 27) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 60) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (testR32R32Effect (π.pc code 27) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 61) (.pure (condOp 8)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 23) (movR64R64Effect (π.pc code 23) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (movR64R64Effect (π.pc code 23) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 24) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 25)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 24) (ForAllInputs (DataPushPre (π.pc code 24))) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 25)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 25⟩) #v[]
    (.terminate (.call ⟨.fn "__syscall_ret", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b4 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 4)) 55⟩ { target := .local 5, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 15) (movR64R64Effect (π.pc code 15) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR64R64Effect (π.pc code 15) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 16) (movR32Imm32Effect (π.pc code 16) 5 2 0x1b6) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (movR32Imm32Effect (π.pc code 16) 5 2 0x1b6) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 17) (movR32R32Effect (π.pc code 17) 2 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (movR32R32Effect (π.pc code 17) 2 6 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.out (π.pc code 18) (movR32R32Effect (π.pc code 18) 3 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 0] []) (.reg (.gpr 13))) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (movR32R32Effect (π.pc code 18) 3 13 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.out (π.pc code 19) (movR64R64Effect (π.pc code 19) 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 64) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR64R64Effect (π.pc code 19) 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 65) (.out (π.pc code 20) (orR32Imm32Effect (π.pc code 20) 6 6 0x8000) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[59]
    (.letOp (n := 66) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (orR32Imm32Effect (π.pc code 20) 6 6 0x8000) (Reg.operands [.gpr 6] [])) #v[59]
    (.letOp (n := 67) (.out (π.pc code 21) (movsxdR64R32Effect (π.pc code 21) 3 6 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movsxdR64R32Effect (π.pc code 21) 3 6 6) (Reg.operands [.gpr 6] [])) #v[65]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 63), (2, 57), (3, 3), (4, 4), (5, 5), (6, 67), (7, 55), (8, 8), (9, 9), (12, 12), (13, 61), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (movR64R64Effect (π.pc code 12) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movR64R64Effect (π.pc code 12) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 13) (movR32Imm32Effect (π.pc code 13) 6 12 0x2) (EffectPart.reads (.reg (.gpr 12)) [] []) (.reg (.gpr 12))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movR32Imm32Effect (π.pc code 13) 6 12 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 14) (callEffect (fun _ => (π.sym "__fmodeflags")) (π.pc code 15)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 14) (ForAllInputs (DataPushPre (π.pc code 14))) (callEffect (fun _ => (π.sym "__fmodeflags")) (π.pc code 15)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 15⟩) #v[]
    (.terminate (.call ⟨.fn "__fmodeflags", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (testR64R64Effect (π.pc code 10) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (testR64R64Effect (π.pc code 10) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[4, 13]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[4, 13]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[55, 12]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[55, 12]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[57, 5]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[57, 5]
    (.letOp (n := 61) (.out (π.pc code 3) (movR64R64Effect (π.pc code 3) 5 7) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7] []) (.reg (.gpr 5))) #v[7]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR64R64Effect (π.pc code 3) 5 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 63) (.out (π.pc code 4) (leaR64Effect (π.pc code 4) 7 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (leaR64Effect (π.pc code 4) 7 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[59, 3]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[59, 3]
    (.letOp (n := 67) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 3 6) (EffectPart.reads (.reg (.gpr 3)) [.gpr 6] []) (.reg (.gpr 3))) #v[6]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 3 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 69) (.out (π.pc code 7) (subR64Imm8Effect (π.pc code 7) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[65]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (subR64Imm8Effect (π.pc code 7) 4 0x8) (Reg.operands [.gpr 4] [])) #v[65]
    (.letOp (n := 71) (.out (π.pc code 8) (movsxR32M8Effect (π.pc code 8) 3 6 (.base 6 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 72) (.exec (π.pc code 8) (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 8) + BitVec.ofNat 64 3)) 1)) (movsxR32M8Effect (π.pc code 8) 3 6 (.base 6 .none)) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 73) (.out (π.pc code 9) (callEffect (fun _ => (π.sym "strchr")) (π.pc code 10)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 74) (.exec (π.pc code 9) (ForAllInputs (DataPushPre (π.pc code 9))) (callEffect (fun _ => (π.sym "strchr")) (π.pc code 10)) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 75) (.const ⟨64, π.pc code 10⟩) #v[]
    (.terminate (.call ⟨.fn "strchr", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 67), (4, 73), (5, 61), (6, 71), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 75) }))))))))))))))))))))))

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

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"fopen", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x4087b9 : Nat := 0
noncomputable abbrev block_0x4087d8 : Nat := 1
noncomputable abbrev block_0x4087dd : Nat := 2
noncomputable abbrev block_0x4087eb : Nat := 3
noncomputable abbrev block_0x408804 : Nat := 4
noncomputable abbrev block_0x408806 : Nat := 5
noncomputable abbrev block_0x40880e : Nat := 6
noncomputable abbrev block_0x408818 : Nat := 7
noncomputable abbrev block_0x408821 : Nat := 8
noncomputable abbrev block_0x408831 : Nat := 9
noncomputable abbrev block_0x408833 : Nat := 10
noncomputable abbrev block_0x40883e : Nat := 11
noncomputable abbrev block_0x408846 : Nat := 12
noncomputable abbrev block_0x408854 : Nat := 13
noncomputable abbrev block_0x408859 : Nat := 14
noncomputable abbrev block_0x40885f : Nat := 15
noncomputable abbrev block_0x408863 : Nat := 16
noncomputable abbrev block_0x40886b : Nat := 17
noncomputable abbrev block_0x40886d : Nat := 18

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 19 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 19 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.fopen
