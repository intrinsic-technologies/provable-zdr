/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Div
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.fwrite

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x57, 0x31, 0xC0, 0x41, 0x56, 0x49, 0x89, 0xF6, 0x41, 0x55, 0x4C, 0x0F, 0xAF, 0xF2, 0x49,
    0x89, 0xFD, 0x41, 0x54, 0x49, 0x89, 0xCC, 0x55, 0x48, 0x89, 0xF5, 0x53, 0x48, 0x83, 0xEC, 0x08,
    0x48, 0x85, 0xF6, 0x48, 0x0F, 0x45, 0xC2, 0x48, 0x89, 0xC3, 0x8B, 0x81, 0x8C, 0x00, 0x00, 0x00,
    0x85, 0xC0, 0x79, 0x30, 0x48, 0x89, 0xCA, 0x4C, 0x89, 0xF6, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x49,
    0x89, 0xC5, 0x4D, 0x39, 0xEE, 0x74, 0x0B, 0x4C, 0x89, 0xE8, 0x31, 0xD2, 0x48, 0xF7, 0xF5, 0x48,
    0x89, 0xC3, 0x48, 0x83, 0xC4, 0x08, 0x48, 0x89, 0xD8, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41,
    0x5E, 0x41, 0x5F, 0xC3, 0x48, 0x89, 0xCF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xEF, 0x4C,
    0x89, 0xE2, 0x4C, 0x89, 0xF6, 0x41, 0x89, 0xC7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x49, 0x89, 0xC5,
    0x45, 0x85, 0xFF, 0x74, 0xBD, 0x4C, 0x89, 0xE7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xEB, 0xB3]
  instrs := [(0x0, 2), (0x2, 2), (0x4, 2), (0x6, 3), (0x9, 2), (0xb, 4), (0xf, 3), (0x12, 2),
    (0x14, 3), (0x17, 1), (0x18, 3), (0x1b, 1), (0x1c, 4), (0x20, 3), (0x23, 4), (0x27, 3),
    (0x2a, 6), (0x30, 2), (0x32, 2), (0x34, 3), (0x37, 3), (0x3a, 5), (0x3f, 3), (0x42, 3),
    (0x45, 2), (0x47, 3), (0x4a, 2), (0x4c, 3), (0x4f, 3), (0x52, 4), (0x56, 3), (0x59, 1),
    (0x5a, 1), (0x5b, 2), (0x5d, 2), (0x5f, 2), (0x61, 2), (0x63, 1), (0x64, 3), (0x67, 5),
    (0x6c, 3), (0x6f, 3), (0x72, 3), (0x75, 3), (0x78, 5), (0x7d, 3), (0x80, 3), (0x83, 2),
    (0x85, 3), (0x88, 5), (0x8d, 2)]
  relocs := [⟨0x3b, .plt32, "__fwritex", (-4)⟩, ⟨0x68, .plt32, "__lockfile", (-4)⟩,
    ⟨0x79, .plt32, "__fwritex", (-4)⟩, ⟨0x89, .plt32, "__unlockfile", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x6 (.node 0x12 (.node 0x27 (.node 0x59 .nil .nil)
    (.node 0x83 .nil .nil)) (.node 0x42 (.node 0x67 .nil .nil) .nil)) (.node 0x1b (.node 0x34
    (.node 0x5f .nil .nil) .nil) (.node 0x4c (.node 0x75 .nil .nil) .nil))) (.node 0xb (.node 0x17
    (.node 0x30 (.node 0x5b .nil .nil) (.node 0x88 .nil .nil)) (.node 0x47
    (.node 0x6f .nil .nil) .nil)) (.node 0x20 (.node 0x3a (.node 0x63 .nil .nil) .nil) (.node 0x52
    (.node 0x7d .nil .nil) .nil)))) (.node 0x4 (.node 0x9 (.node 0x14 (.node 0x2a
    (.node 0x5a .nil .nil) (.node 0x85 .nil .nil)) (.node 0x45 (.node 0x6c .nil .nil) .nil))
    (.node 0x1c (.node 0x37 (.node 0x61 .nil .nil) .nil) (.node 0x4f
    (.node 0x78 .nil .nil) .nil))) (.node 0xf (.node 0x18 (.node 0x32 (.node 0x5d .nil .nil)
    (.node 0x8d .nil .nil)) (.node 0x4a (.node 0x72 .nil .nil) .nil)) (.node 0x23 (.node 0x3f
    (.node 0x64 .nil .nil) .nil) (.node 0x56 (.node 0x80 .nil .nil) .nil)))))
  firsts := (.node 0x0 (.node 0xa (.node 0x16 (.node 0x26 .nil .nil) (.node 0x32 .nil .nil))
    (.node 0x19 (.node 0x2d .nil .nil) .nil)) (.node 0x13 (.node 0x17 (.node 0x28 .nil .nil) .nil)
    (.node 0x1d (.node 0x30 .nil .nil) .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (.node [2, 2, 2, 2, 2, 2, 2, 2, 1] (.node [2]
    (.node [2, 3] .nil .nil) (.node [0] .nil .nil)) (.node [2, 2, 3, 2]
    (.node [2, 2, 1] .nil .nil) .nil)) (.node [2, 2, 3] (.node [2, 1]
    (.node [2, 2, 2, 2, 3] .nil .nil) .nil) (.node [2, 2, 3, 3, 3, 3, 3, 3, 3]
    (.node [2, 3] .nil .nil) .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ffdf (.node 0x6dff81ffc04fff
    (.node 0x6dff81ffc0ff7f .nil .nil) (.node 0x6dff81ffc06ffe .nil .nil)) (.node 0x6dff81ffc02ff2
    (.node 0x6dff81ffc0dfff .nil .nil) .nil)) (.node 0x6dff81ffc0ffbb (.node 0x6dff81ffc06ffe
    (.node 0x6dff81ffc07f3b .nil .nil) .nil) (.node 0x6dff81ffc00fde
    (.node 0x6dff81ffc0ff7f .nil .nil) .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b11 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 4, RegMap.args (entryMap (live 11)) 55⟩)

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 48) (movR64R64Effect (π.pc code 48) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (movR64R64Effect (π.pc code 48) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 49) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 50)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 49) (ForAllInputs (DataPushPre (π.pc code 49))) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 50)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 50⟩) #v[]
    (.terminate (.call ⟨.fn "__unlockfile", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 11, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 45) (movR64R64Effect (π.pc code 45) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 0] []) (.reg (.gpr 13))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (movR64R64Effect (π.pc code 45) 13 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 46) (testR32R32Effect (π.pc code 46) 3 15 15) (EffectPart.reads (.flag .ZF) [.gpr 15, .gpr 15] []) (.flag .ZF)) #v[15, 15]
    (.letOp (n := 58) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (testR32R32Effect (π.pc code 46) 3 15 15) (Reg.operands [.gpr 15, .gpr 15] [])) #v[15, 15]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 40) (movR64R64Effect (π.pc code 40) 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (movR64R64Effect (π.pc code 40) 7 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 41) (movR64R64Effect (π.pc code 41) 2 12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (movR64R64Effect (π.pc code 41) 2 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 42) (movR64R64Effect (π.pc code 42) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (movR64R64Effect (π.pc code 42) 6 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 61) (.out (π.pc code 43) (movR32R32Effect (π.pc code 43) 3 15 0) (EffectPart.reads (.reg (.gpr 15)) [.gpr 0] []) (.reg (.gpr 15))) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (movR32R32Effect (π.pc code 43) 3 15 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.out (π.pc code 44) (callEffect (fun _ => (π.sym "__fwritex")) (π.pc code 45)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 44) (ForAllInputs (DataPushPre (π.pc code 44))) (callEffect (fun _ => (π.sym "__fwritex")) (π.pc code 45)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 45⟩) #v[]
    (.terminate (.call ⟨.fn "__fwritex", RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 9, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 38) (movR64R64Effect (π.pc code 38) 7 1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 1] []) (.reg (.gpr 7))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (movR64R64Effect (π.pc code 38) 7 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 39) (callEffect (fun _ => (π.sym "__lockfile")) (π.pc code 40)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 39) (ForAllInputs (DataPushPre (π.pc code 39))) (callEffect (fun _ => (π.sym "__lockfile")) (π.pc code 40)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 40⟩) #v[]
    (.terminate (.call ⟨.fn "__lockfile", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 8, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 29) (addR64Imm8Effect (π.pc code 29) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (addR64Imm8Effect (π.pc code 29) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 30) (movR64R64Effect (π.pc code 30) 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (movR64R64Effect (π.pc code 30) 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 31) (popR64Effect (π.pc code 31) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 31) (popR64Effect (π.pc code 31) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 31) (ForAllInputs (DataPopPre (π.pc code 31))) (popR64Effect (π.pc code 31) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 62) (.out (π.pc code 32) (popR64Effect (π.pc code 32) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 32) (popR64Effect (π.pc code 32) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 32) (ForAllInputs (DataPopPre (π.pc code 32))) (popR64Effect (π.pc code 32) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 33) (popR64Effect (π.pc code 33) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[63]
    (.letOp (n := 66) (.out (π.pc code 33) (popR64Effect (π.pc code 33) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 33) (ForAllInputs (DataPopPre (π.pc code 33))) (popR64Effect (π.pc code 33) 2 12) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 68) (.out (π.pc code 34) (popR64Effect (π.pc code 34) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[66]
    (.letOp (n := 69) (.out (π.pc code 34) (popR64Effect (π.pc code 34) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 34) (ForAllInputs (DataPopPre (π.pc code 34))) (popR64Effect (π.pc code 34) 2 13) (Reg.operands [.gpr 4] [])) #v[66]
    (.letOp (n := 71) (.out (π.pc code 35) (popR64Effect (π.pc code 35) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[69]
    (.letOp (n := 72) (.out (π.pc code 35) (popR64Effect (π.pc code 35) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 73) (.exec (π.pc code 35) (ForAllInputs (DataPopPre (π.pc code 35))) (popR64Effect (π.pc code 35) 2 14) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 74) (.out (π.pc code 36) (popR64Effect (π.pc code 36) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[72]
    (.letOp (n := 75) (.out (π.pc code 36) (popR64Effect (π.pc code 36) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[72]
    (.letOp (n := 76) (.exec (π.pc code 36) (ForAllInputs (DataPopPre (π.pc code 36))) (popR64Effect (π.pc code 36) 2 15) (Reg.operands [.gpr 4] [])) #v[72]
    (.letOp (n := 77) (.out (π.pc code 37) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[75]
    (.letOp (n := 78) (.out (π.pc code 37) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[75]
    (.letOp (n := 79) (.exec (π.pc code 37) (ForAllInputs (DataRetPre (π.pc code 37))) (retEffect) (Reg.operands [.gpr 4] [])) #v[75]
    (.terminate (.ret (RegMap.args [(0, 57), (1, 1), (2, 2), (3, 59), (4, 78), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80) (some ⟨77, by decide⟩)))))))))))))))))))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (movR64R64Effect (π.pc code 25) 0 13) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (movR64R64Effect (π.pc code 25) 0 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 26) (xorR32R32Effect (π.pc code 26) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (xorR32R32Effect (π.pc code 26) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 27) (divR64Effect (π.pc code 27) 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5, .gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[5, 57, 55]
    (.letOp (n := 60) (.out (π.pc code 27) (divR64Effect (π.pc code 27) 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[5, 57, 55]
    (.letOp (n := 61) (.exec (π.pc code 27) (DivPre (fun s => s.RIP = (π.pc code 27)) (fun s => DivDefined ((Operand.reg 2 : Operand 64).read s ++ (Operand.reg 0 : Operand 64).read s) ((Operand.reg 5 : Operand 64).read s))) (divR64Effect (π.pc code 27) 5) (Reg.operands [.gpr 5, .gpr 2, .gpr 0] [])) #v[5, 57, 55]
    (.letOp (n := 62) (.out (π.pc code 28) (movR64R64Effect (π.pc code 28) 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[60]
    (.letOp (n := 63) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (movR64R64Effect (π.pc code 28) 3 0) (Reg.operands [.gpr 0] [])) #v[60]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 60), (1, 1), (2, 59), (3, 62), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 23) (cmpR64R64Effect (π.pc code 23) 14 13) (EffectPart.reads (.flag .ZF) [.gpr 14, .gpr 13] []) (.flag .ZF)) #v[14, 13]
    (.letOp (n := 56) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (cmpR64R64Effect (π.pc code 23) 14 13) (Reg.operands [.gpr 14, .gpr 13] [])) #v[14, 13]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 6, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 5, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 22) (movR64R64Effect (π.pc code 22) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 0] []) (.reg (.gpr 13))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR64R64Effect (π.pc code 22) 13 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 55), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (movR64R64Effect (π.pc code 19) 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR64R64Effect (π.pc code 19) 2 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 20) (movR64R64Effect (π.pc code 20) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR64R64Effect (π.pc code 20) 6 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 21) (callEffect (fun _ => (π.sym "__fwritex")) (π.pc code 22)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 21) (ForAllInputs (DataPushPre (π.pc code 21))) (callEffect (fun _ => (π.sym "__fwritex")) (π.pc code 22)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 22⟩) #v[]
    (.terminate (.call ⟨.fn "__fwritex", RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 59), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (movR64R64Effect (π.pc code 10) 5 6) (EffectPart.reads (.reg (.gpr 5)) [.gpr 6] []) (.reg (.gpr 5))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (movR64R64Effect (π.pc code 10) 5 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 11) (pushR64Effect (π.pc code 11) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 58) (.exec (π.pc code 11) (ForAllInputs (DataPushPre (π.pc code 11))) (pushR64Effect (π.pc code 11) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 59) (.out (π.pc code 12) (subR64Imm8Effect (π.pc code 12) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (subR64Imm8Effect (π.pc code 12) 4 0x8) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 13) (testR64R64Effect (π.pc code 13) 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 62) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (testR64R64Effect (π.pc code 13) 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.letOp (n := 63) (.out (π.pc code 14) (atFlags (condHolds 5) (cmovR64R64Effect (π.pc code 14) 4 0 2)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 0))) #v[0, 2, 61]
    (.letOp (n := 64) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (atFlags (condHolds 5) (cmovR64R64Effect (π.pc code 14) 4 0 2)) (Reg.operands [.gpr 0, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[0, 2, 61]
    (.letOp (n := 65) (.out (π.pc code 15) (movR64R64Effect (π.pc code 15) 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR64R64Effect (π.pc code 15) 3 0) (Reg.operands [.gpr 0] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 16) (movR32M32LowEffect (π.pc code 16) 0 (.base 1 (.d32 0x8c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 68) (.exec (π.pc code 16) (ForAllInputs (DataLoadPre (π.pc code 16) (fun s => AddrMode.addr (.base 1 (.d32 0x8c)) s ((π.pc code 16) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 16) 0 (.base 1 (.d32 0x8c))) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 69) (.out (π.pc code 17) (testR32R32Effect (π.pc code 17) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[67, 67]
    (.letOp (n := 70) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (testR32R32Effect (π.pc code 17) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[67, 67]
    (.letOp (n := 71) (.pure (condOp 9)) #v[69]
    (.terminate (.condBr (Fin.last 71) ⟨.local 7, RegMap.args [(0, 67), (1, 1), (2, 2), (3, 65), (4, 59), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ ⟨.local 2, RegMap.args [(0, 67), (1, 1), (2, 2), (3, 65), (4, 59), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩))))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (xorR32R32Effect (π.pc code 1) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (xorR32R32Effect (π.pc code 1) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 61) (.out (π.pc code 3) (movR64R64Effect (π.pc code 3) 14 6) (EffectPart.reads (.reg (.gpr 14)) [.gpr 6] []) (.reg (.gpr 14))) #v[6]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR64R64Effect (π.pc code 3) 14 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[59, 13]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[59, 13]
    (.letOp (n := 65) (.out (π.pc code 5) (imulR64R64Effect (π.pc code 5) 4 14 2) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 2] []) (.reg (.gpr 14))) #v[61, 2]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (imulR64R64Effect (π.pc code 5) 4 14 2) (Reg.operands [.gpr 14, .gpr 2] [])) #v[61, 2]
    (.letOp (n := 67) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 13 7) (EffectPart.reads (.reg (.gpr 13)) [.gpr 7] []) (.reg (.gpr 13))) #v[7]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 13 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 69) (.out (π.pc code 7) (pushR64Effect (π.pc code 7) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[63, 12]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (pushR64Effect (π.pc code 7) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[63, 12]
    (.letOp (n := 71) (.out (π.pc code 8) (movR64R64Effect (π.pc code 8) 12 1) (EffectPart.reads (.reg (.gpr 12)) [.gpr 1] []) (.reg (.gpr 12))) #v[1]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR64R64Effect (π.pc code 8) 12 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 73) (.out (π.pc code 9) (pushR64Effect (π.pc code 9) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[69, 5]
    (.letOp (n := 74) (.exec (π.pc code 9) (ForAllInputs (DataPushPre (π.pc code 9))) (pushR64Effect (π.pc code 9) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[69, 5]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 73), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 71), (13, 67), (14, 65), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩)))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) (.node (b11 π) .nil .nil))
    (.node (b5 π) (.node (b9 π) .nil .nil) .nil)) (.node (b2 π) (.node (b4 π) (.node
    (b8 π) .nil .nil) .nil) (.node (b6 π) (.node (b10 π) .nil .nil) .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"fwrite", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x408cda : Nat := 0
noncomputable abbrev block_0x408cf2 : Nat := 1
noncomputable abbrev block_0x408d0e : Nat := 2
noncomputable abbrev block_0x408d19 : Nat := 3
noncomputable abbrev block_0x408d1c : Nat := 4
noncomputable abbrev block_0x408d21 : Nat := 5
noncomputable abbrev block_0x408d2c : Nat := 6
noncomputable abbrev block_0x408d3e : Nat := 7
noncomputable abbrev block_0x408d46 : Nat := 8
noncomputable abbrev block_0x408d57 : Nat := 9
noncomputable abbrev block_0x408d5f : Nat := 10
noncomputable abbrev block_0x408d67 : Nat := 11

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 12 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 12 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.fwrite
