/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.error_usage

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x53, 0xBA, 0x24, 0x00, 0x00, 0x00, 0xBE, 0x01, 0x00, 0x00, 0x00, 0xBF, 0x00, 0x32, 0x41, 0x00,
    0x48, 0x8B, 0x1D, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xD9, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x89, 0xD9, 0xBA, 0x34, 0x00, 0x00, 0x00, 0xBE, 0x01, 0x00, 0x00, 0x00, 0xBF, 0x28, 0x32, 0x41,
    0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xD9, 0xBA, 0x09, 0x00, 0x00, 0x00, 0xBE, 0x01,
    0x00, 0x00, 0x00, 0xBF, 0xC7, 0x30, 0x41, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xD9,
    0xBA, 0x32, 0x00, 0x00, 0x00, 0xBE, 0x01, 0x00, 0x00, 0x00, 0xBF, 0x60, 0x32, 0x41, 0x00, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xD9, 0xBA, 0x47, 0x00, 0x00, 0x00, 0xBE, 0x01, 0x00, 0x00,
    0x00, 0xBF, 0x98, 0x32, 0x41, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xD9, 0xBA, 0x2E,
    0x00, 0x00, 0x00, 0xBE, 0x01, 0x00, 0x00, 0x00, 0xBF, 0xE0, 0x32, 0x41, 0x00, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x48, 0x89, 0xD9, 0xBA, 0x47, 0x00, 0x00, 0x00, 0xBE, 0x01, 0x00, 0x00, 0x00, 0xBF,
    0x10, 0x33, 0x41, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xD9, 0xBA, 0x1B, 0x00, 0x00,
    0x00, 0xBE, 0x01, 0x00, 0x00, 0x00, 0xBF, 0xD1, 0x30, 0x41, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x89, 0xD9, 0xBA, 0x30, 0x00, 0x00, 0x00, 0xBE, 0x01, 0x00, 0x00, 0x00, 0xBF, 0x58, 0x33,
    0x41, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xD9, 0xBA, 0x35, 0x00, 0x00, 0x00, 0xBE,
    0x01, 0x00, 0x00, 0x00, 0xBF, 0x90, 0x33, 0x41, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xBF, 0xC8,
    0x33, 0x41, 0x00, 0x48, 0x89, 0xD9, 0xBA, 0x34, 0x00, 0x00, 0x00, 0xBE, 0x01, 0x00, 0x00, 0x00,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0xBF, 0x01, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xC3]
  instrs := [(0x0, 1), (0x1, 5), (0x6, 5), (0xb, 5), (0x10, 7), (0x17, 3), (0x1a, 5), (0x1f, 3),
    (0x22, 5), (0x27, 5), (0x2c, 5), (0x31, 5), (0x36, 3), (0x39, 5), (0x3e, 5), (0x43, 5),
    (0x48, 5), (0x4d, 3), (0x50, 5), (0x55, 5), (0x5a, 5), (0x5f, 5), (0x64, 3), (0x67, 5),
    (0x6c, 5), (0x71, 5), (0x76, 5), (0x7b, 3), (0x7e, 5), (0x83, 5), (0x88, 5), (0x8d, 5),
    (0x92, 3), (0x95, 5), (0x9a, 5), (0x9f, 5), (0xa4, 5), (0xa9, 3), (0xac, 5), (0xb1, 5),
    (0xb6, 5), (0xbb, 5), (0xc0, 3), (0xc3, 5), (0xc8, 5), (0xcd, 5), (0xd2, 5), (0xd7, 3),
    (0xda, 5), (0xdf, 5), (0xe4, 5), (0xe9, 5), (0xee, 5), (0xf3, 3), (0xf6, 5), (0xfb, 5),
    (0x100, 5), (0x105, 5), (0x10a, 5), (0x10f, 1)]
  relocs := [⟨0x13, .pc32, "stderr", (-4)⟩, ⟨0x1b, .plt32, "fwrite", (-4)⟩,
    ⟨0x32, .plt32, "fwrite", (-4)⟩, ⟨0x49, .plt32, "fwrite", (-4)⟩, ⟨0x60, .plt32, "fwrite", (-4)⟩,
    ⟨0x77, .plt32, "fwrite", (-4)⟩, ⟨0x8e, .plt32, "fwrite", (-4)⟩, ⟨0xa5, .plt32, "fwrite", (-4)⟩,
    ⟨0xbc, .plt32, "fwrite", (-4)⟩, ⟨0xd3, .plt32, "fwrite", (-4)⟩, ⟨0xea, .plt32, "fwrite", (-4)⟩,
    ⟨0x101, .plt32, "fwrite", (-4)⟩, ⟨0x10b, .plt32, "exit", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0xb (.node 0x1f (.node 0x43 (.node 0x8d .nil .nil)
    (.node 0xd7 .nil .nil)) (.node 0x67 (.node 0xb1 .nil .nil) (.node 0xfb .nil .nil)))
    (.node 0x31 (.node 0x55 (.node 0x9f .nil .nil) (.node 0xe9 .nil .nil)) (.node 0x7b
    (.node 0xc3 .nil .nil) (.node 0x10f .nil .nil)))) (.node 0x17 (.node 0x27 (.node 0x4d
    (.node 0x95 .nil .nil) (.node 0xdf .nil .nil)) (.node 0x71 (.node 0xbb .nil .nil)
    (.node 0x105 .nil .nil))) (.node 0x39 (.node 0x5f (.node 0xa9 .nil .nil)
    (.node 0xf3 .nil .nil)) (.node 0x83 (.node 0xcd .nil .nil) .nil)))) (.node 0x6 (.node 0x10
    (.node 0x22 (.node 0x48 (.node 0x92 .nil .nil) (.node 0xda .nil .nil)) (.node 0x6c
    (.node 0xb6 .nil .nil) (.node 0x100 .nil .nil))) (.node 0x36 (.node 0x5a
    (.node 0xa4 .nil .nil) (.node 0xee .nil .nil)) (.node 0x7e (.node 0xc8 .nil .nil) .nil)))
    (.node 0x1a (.node 0x2c (.node 0x50 (.node 0x9a .nil .nil) (.node 0xe4 .nil .nil)) (.node 0x76
    (.node 0xc0 .nil .nil) (.node 0x10a .nil .nil))) (.node 0x3e (.node 0x64
    (.node 0xac .nil .nil) (.node 0xf6 .nil .nil)) (.node 0x88 (.node 0xd2 .nil .nil) .nil)))))
  firsts := (.node 0x0 (.node 0x7 (.node 0x11 (.node 0x25 .nil .nil) (.node 0x39 .nil .nil))
    (.node 0x1b (.node 0x2f .nil .nil) .nil)) (.node 0xc (.node 0x16 (.node 0x2a .nil .nil)
    (.node 0x3b .nil .nil)) (.node 0x20 (.node 0x34 .nil .nil) .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 3] (.node [2, 2, 2, 2, 3] (.node [2, 2, 2, 2, 3]
    (.node [2, 2, 2, 2, 3] .nil .nil) (.node [2, 3] .nil .nil)) (.node [2, 2, 2, 2, 3]
    (.node [2, 2, 2, 2, 3] .nil .nil) .nil)) (.node [2, 2, 2, 2, 3] (.node [2, 2, 2, 2, 3]
    (.node [2, 2, 2, 2, 3] .nil .nil) (.node [1] .nil .nil)) (.node [2, 2, 2, 2, 3]
    (.node [2, 2, 2, 2, 3] .nil .nil) .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ff39 (.node 0x6dff81ffc0ff39 (.node 0x6dff81ffc0ff39
    (.node 0x6dff81ffc0ff39 .nil .nil) (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc0ff39
    (.node 0x6dff81ffc0ff39 .nil .nil) .nil)) (.node 0x6dff81ffc0ff39 (.node 0x6dff81ffc0ff39
    (.node 0x6dff81ffc0ff39 .nil .nil) (.node 0x0 .nil .nil)) (.node 0x6dff81ffc0ff39
    (.node 0x6dff81ffc0ff39 .nil .nil) .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 59)

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 57) (movR32Imm32Effect (π.pc code 57) 5 7 0x1) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (movR32Imm32Effect (π.pc code 57) 5 7 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 58) (callEffect (fun _ => (π.sym "exit")) (π.pc code 59)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 58) (ForAllInputs (DataPushPre (π.pc code 58))) (callEffect (fun _ => (π.sym "exit")) (π.pc code 59)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 59⟩) #v[]
    (.terminate (.call ⟨.fn "exit", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 12, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 52) (movR32Imm32Effect (π.pc code 52) 5 7 0x4133c8) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (movR32Imm32Effect (π.pc code 52) 5 7 0x4133c8) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 53) (movR64R64Effect (π.pc code 53) 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (movR64R64Effect (π.pc code 53) 1 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 54) (movR32Imm32Effect (π.pc code 54) 5 2 0x34) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (movR32Imm32Effect (π.pc code 54) 5 2 0x34) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 55) (movR32Imm32Effect (π.pc code 55) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (movR32Imm32Effect (π.pc code 55) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 56) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 57)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 56) (ForAllInputs (DataPushPre (π.pc code 56))) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 57)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 57⟩) #v[]
    (.terminate (.call ⟨.fn "fwrite", RegMap.args [(0, 0), (1, 57), (2, 59), (3, 3), (4, 63), (5, 5), (6, 61), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 11, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 47) (movR64R64Effect (π.pc code 47) 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (movR64R64Effect (π.pc code 47) 1 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 48) (movR32Imm32Effect (π.pc code 48) 5 2 0x35) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (movR32Imm32Effect (π.pc code 48) 5 2 0x35) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 49) (movR32Imm32Effect (π.pc code 49) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (movR32Imm32Effect (π.pc code 49) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 50) (movR32Imm32Effect (π.pc code 50) 5 7 0x413390) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (movR32Imm32Effect (π.pc code 50) 5 7 0x413390) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 51) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 52)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 51) (ForAllInputs (DataPushPre (π.pc code 51))) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 52)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 52⟩) #v[]
    (.terminate (.call ⟨.fn "fwrite", RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 10, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 42) (movR64R64Effect (π.pc code 42) 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (movR64R64Effect (π.pc code 42) 1 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 43) (movR32Imm32Effect (π.pc code 43) 5 2 0x30) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (movR32Imm32Effect (π.pc code 43) 5 2 0x30) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 44) (movR32Imm32Effect (π.pc code 44) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (movR32Imm32Effect (π.pc code 44) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 45) (movR32Imm32Effect (π.pc code 45) 5 7 0x413358) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (movR32Imm32Effect (π.pc code 45) 5 7 0x413358) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 46) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 47)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 46) (ForAllInputs (DataPushPre (π.pc code 46))) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 47)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 47⟩) #v[]
    (.terminate (.call ⟨.fn "fwrite", RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 9, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 37) (movR64R64Effect (π.pc code 37) 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (movR64R64Effect (π.pc code 37) 1 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 38) (movR32Imm32Effect (π.pc code 38) 5 2 0x1b) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (movR32Imm32Effect (π.pc code 38) 5 2 0x1b) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 39) (movR32Imm32Effect (π.pc code 39) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (movR32Imm32Effect (π.pc code 39) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 40) (movR32Imm32Effect (π.pc code 40) 5 7 0x4130d1) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (movR32Imm32Effect (π.pc code 40) 5 7 0x4130d1) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 41) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 42)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 41) (ForAllInputs (DataPushPre (π.pc code 41))) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 42)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 42⟩) #v[]
    (.terminate (.call ⟨.fn "fwrite", RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 8, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 32) (movR64R64Effect (π.pc code 32) 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (movR64R64Effect (π.pc code 32) 1 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 33) (movR32Imm32Effect (π.pc code 33) 5 2 0x47) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movR32Imm32Effect (π.pc code 33) 5 2 0x47) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 34) (movR32Imm32Effect (π.pc code 34) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (movR32Imm32Effect (π.pc code 34) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 35) (movR32Imm32Effect (π.pc code 35) 5 7 0x413310) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (movR32Imm32Effect (π.pc code 35) 5 7 0x413310) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 36) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 37)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 36) (ForAllInputs (DataPushPre (π.pc code 36))) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 37)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 37⟩) #v[]
    (.terminate (.call ⟨.fn "fwrite", RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 7, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (movR64R64Effect (π.pc code 27) 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (movR64R64Effect (π.pc code 27) 1 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 28) (movR32Imm32Effect (π.pc code 28) 5 2 0x2e) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (movR32Imm32Effect (π.pc code 28) 5 2 0x2e) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 29) (movR32Imm32Effect (π.pc code 29) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (movR32Imm32Effect (π.pc code 29) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 30) (movR32Imm32Effect (π.pc code 30) 5 7 0x4132e0) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (movR32Imm32Effect (π.pc code 30) 5 7 0x4132e0) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 31) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 32)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 31) (ForAllInputs (DataPushPre (π.pc code 31))) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 32)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 32⟩) #v[]
    (.terminate (.call ⟨.fn "fwrite", RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 22) (movR64R64Effect (π.pc code 22) 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR64R64Effect (π.pc code 22) 1 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 23) (movR32Imm32Effect (π.pc code 23) 5 2 0x47) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (movR32Imm32Effect (π.pc code 23) 5 2 0x47) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 24) (movR32Imm32Effect (π.pc code 24) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (movR32Imm32Effect (π.pc code 24) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 25) (movR32Imm32Effect (π.pc code 25) 5 7 0x413298) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (movR32Imm32Effect (π.pc code 25) 5 7 0x413298) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 26) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 27)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 26) (ForAllInputs (DataPushPre (π.pc code 26))) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 27)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 27⟩) #v[]
    (.terminate (.call ⟨.fn "fwrite", RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 5, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (movR64R64Effect (π.pc code 17) 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (movR64R64Effect (π.pc code 17) 1 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 18) (movR32Imm32Effect (π.pc code 18) 5 2 0x32) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (movR32Imm32Effect (π.pc code 18) 5 2 0x32) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 19) (movR32Imm32Effect (π.pc code 19) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR32Imm32Effect (π.pc code 19) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 20) (movR32Imm32Effect (π.pc code 20) 5 7 0x413260) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR32Imm32Effect (π.pc code 20) 5 7 0x413260) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 21) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 22)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 21) (ForAllInputs (DataPushPre (π.pc code 21))) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 22)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 22⟩) #v[]
    (.terminate (.call ⟨.fn "fwrite", RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 4, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (movR64R64Effect (π.pc code 12) 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movR64R64Effect (π.pc code 12) 1 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 13) (movR32Imm32Effect (π.pc code 13) 5 2 0x9) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movR32Imm32Effect (π.pc code 13) 5 2 0x9) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 14) (movR32Imm32Effect (π.pc code 14) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (movR32Imm32Effect (π.pc code 14) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 15) (movR32Imm32Effect (π.pc code 15) 5 7 0x4130c7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR32Imm32Effect (π.pc code 15) 5 7 0x4130c7) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 16) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 17)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 16) (ForAllInputs (DataPushPre (π.pc code 16))) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 17)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 17⟩) #v[]
    (.terminate (.call ⟨.fn "fwrite", RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 7) (movR64R64Effect (π.pc code 7) 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR64R64Effect (π.pc code 7) 1 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 8) (movR32Imm32Effect (π.pc code 8) 5 2 0x34) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR32Imm32Effect (π.pc code 8) 5 2 0x34) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 9) (movR32Imm32Effect (π.pc code 9) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR32Imm32Effect (π.pc code 9) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 10) (movR32Imm32Effect (π.pc code 10) 5 7 0x413228) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (movR32Imm32Effect (π.pc code 10) 5 7 0x413228) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 11) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 12)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 11) (ForAllInputs (DataPushPre (π.pc code 11))) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 12)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 12⟩) #v[]
    (.terminate (.call ⟨.fn "fwrite", RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 57) (.out (π.pc code 1) (movR32Imm32Effect (π.pc code 1) 5 2 0x24) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR32Imm32Effect (π.pc code 1) 5 2 0x24) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 2) (movR32Imm32Effect (π.pc code 2) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR32Imm32Effect (π.pc code 2) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 3) (movR32Imm32Effect (π.pc code 3) 5 7 0x413200) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR32Imm32Effect (π.pc code 3) 5 7 0x413200) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64M64Effect (π.pc code 4) 3 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataLoadPre (π.pc code 4) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 4) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 4) 3 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 5) (movR64R64Effect (π.pc code 5) 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR64R64Effect (π.pc code 5) 1 3) (Reg.operands [.gpr 3] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 6) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 7)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 7)) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 69) (.const ⟨64, π.pc code 7⟩) #v[]
    (.terminate (.call ⟨.fn "fwrite", RegMap.args [(0, 0), (1, 65), (2, 57), (3, 63), (4, 67), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 69) }))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) (.node (b11 π) .nil .nil))
    (.node (b5 π) (.node (b9 π) .nil .nil) .nil)) (.node (b2 π) (.node (b4 π) (.node
    (b8 π) .nil .nil) (.node (b12 π) .nil .nil)) (.node (b6 π) (.node (b10 π) .nil .nil) .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"error_usage", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x405ba0 : Nat := 0
noncomputable abbrev block_0x405bbf : Nat := 1
noncomputable abbrev block_0x405bd6 : Nat := 2
noncomputable abbrev block_0x405bed : Nat := 3
noncomputable abbrev block_0x405c04 : Nat := 4
noncomputable abbrev block_0x405c1b : Nat := 5
noncomputable abbrev block_0x405c32 : Nat := 6
noncomputable abbrev block_0x405c49 : Nat := 7
noncomputable abbrev block_0x405c60 : Nat := 8
noncomputable abbrev block_0x405c77 : Nat := 9
noncomputable abbrev block_0x405c8e : Nat := 10
noncomputable abbrev block_0x405ca5 : Nat := 11
noncomputable abbrev block_0x405caf : Nat := 12

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 13 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 13 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.error_usage
