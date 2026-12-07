/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movsx
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.pad_part_0

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x55, 0x29, 0xCA, 0x40, 0x0F, 0xBE, 0xF6, 0x41, 0x54, 0x4C, 0x63, 0xE2, 0xBA, 0x00, 0x01,
    0x00, 0x00, 0x55, 0x48, 0x89, 0xFD, 0x53, 0x44, 0x89, 0xE3, 0x48, 0x81, 0xEC, 0x08, 0x01, 0x00,
    0x00, 0x41, 0x39, 0xD4, 0x49, 0x0F, 0x4E, 0xD4, 0x48, 0x89, 0xE7, 0x49, 0x89, 0xE5, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x8B, 0x55, 0x00, 0xEB, 0x0E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x81, 0xEB, 0x00, 0x01, 0x00, 0x00, 0x89, 0xD0, 0x83, 0xE0, 0x20, 0x81, 0xFB, 0xFF, 0x00, 0x00,
    0x00, 0x76, 0x19, 0x85, 0xC0, 0x75, 0xE9, 0x48, 0x89, 0xEA, 0xBE, 0x00, 0x01, 0x00, 0x00, 0x4C,
    0x89, 0xEF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x8B, 0x55, 0x00, 0xEB, 0xD4, 0x85, 0xC0, 0x74, 0x0E,
    0x48, 0x81, 0xC4, 0x08, 0x01, 0x00, 0x00, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0xC3, 0x41, 0x0F,
    0xB6, 0xF4, 0x48, 0x89, 0xEA, 0x4C, 0x89, 0xEF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xEB, 0xE1]
  instrs := [(0x0, 2), (0x2, 2), (0x4, 4), (0x8, 2), (0xa, 3), (0xd, 5), (0x12, 1), (0x13, 3),
    (0x16, 1), (0x17, 3), (0x1a, 7), (0x21, 3), (0x24, 4), (0x28, 3), (0x2b, 3), (0x2e, 5),
    (0x33, 3), (0x36, 2), (0x40, 6), (0x46, 2), (0x48, 3), (0x4b, 6), (0x51, 2), (0x53, 2),
    (0x55, 2), (0x57, 3), (0x5a, 5), (0x5f, 3), (0x62, 5), (0x67, 3), (0x6a, 2), (0x6c, 2),
    (0x6e, 2), (0x70, 7), (0x77, 1), (0x78, 1), (0x79, 2), (0x7b, 2), (0x7d, 1), (0x7e, 4),
    (0x82, 3), (0x85, 3), (0x88, 5), (0x8d, 2)]
  relocs := [⟨0x2f, .plt32, "memset", (-4)⟩, ⟨0x63, .plt32, "__fwritex", (-4)⟩,
    ⟨0x89, .plt32, "__fwritex", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x8 (.node 0x13 (.node 0x2e (.node 0x6c .nil .nil) .nil)
    (.node 0x53 (.node 0x7e .nil .nil) .nil)) (.node 0x21 (.node 0x46 (.node 0x78 .nil .nil) .nil)
    (.node 0x5f (.node 0x8d .nil .nil) .nil))) (.node 0xd (.node 0x17 (.node 0x36
    (.node 0x70 .nil .nil) .nil) (.node 0x57 (.node 0x85 .nil .nil) .nil)) (.node 0x28 (.node 0x4b
    (.node 0x7b .nil .nil) .nil) (.node 0x67 .nil .nil)))) (.node 0x4 (.node 0xa (.node 0x16
    (.node 0x33 (.node 0x6e .nil .nil) .nil) (.node 0x55 (.node 0x82 .nil .nil) .nil)) (.node 0x24
    (.node 0x48 (.node 0x79 .nil .nil) .nil) (.node 0x62 .nil .nil))) (.node 0x12 (.node 0x1a
    (.node 0x40 (.node 0x77 .nil .nil) .nil) (.node 0x5a (.node 0x88 .nil .nil) .nil)) (.node 0x2b
    (.node 0x51 (.node 0x7d .nil .nil) .nil) (.node 0x6a .nil .nil)))))
  firsts := (.node 0x0 (.node 0x10 (.node 0x13 (.node 0x1f .nil .nil) .nil) (.node 0x19
    (.node 0x27 .nil .nil) .nil)) (.node 0x12 (.node 0x17 (.node 0x21 .nil .nil) .nil) (.node 0x1d
    (.node 0x2b .nil .nil) .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 3] (.node [2, 0] (.node [2, 2, 3, 1]
    (.node [2, 1] .nil .nil) .nil) (.node [2, 2, 2, 3] (.node [2, 2, 2, 3] .nil .nil) .nil))
    (.node [2] (.node [2, 1] (.node [2, 3, 3, 3, 3, 3] .nil .nil) .nil) (.node [2, 0]
    (.node [0] .nil .nil) .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fffa (.node 0x6dff81ffc0fffe
    (.node 0x6dff81ffc0ffff .nil .nil) .nil) (.node 0x6dff81ffc0ff3b
    (.node 0x6dff81ffc0ff3b .nil .nil) .nil)) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0cfd7 .nil .nil) .nil) (.node 0x6dff81ffc0fffa
    (.node 0x6dff81ffc0cfd7 .nil .nil) .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b10 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 8, RegMap.args (entryMap (live 10)) 55⟩)

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (movzxR32R8Effect (π.pc code 39) 4 6 12) (EffectPart.reads (.reg (.gpr 6)) [.gpr 12] []) (.reg (.gpr 6))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (movzxR32R8Effect (π.pc code 39) 4 6 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 40) (movR64R64Effect (π.pc code 40) 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (movR64R64Effect (π.pc code 40) 2 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 41) (movR64R64Effect (π.pc code 41) 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 60) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (movR64R64Effect (π.pc code 41) 7 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 61) (.out (π.pc code 42) (callEffect (fun _ => (π.sym "__fwritex")) (π.pc code 43)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 42) (ForAllInputs (DataPushPre (π.pc code 42))) (callEffect (fun _ => (π.sym "__fwritex")) (π.pc code 43)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 43⟩) #v[]
    (.terminate (.call ⟨.fn "__fwritex", RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 61), (5, 5), (6, 55), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 10, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 33) (addR64Imm32Effect (π.pc code 33) 4 0x108) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (addR64Imm32Effect (π.pc code 33) 4 0x108) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 34) (popR64Effect (π.pc code 34) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 34) (popR64Effect (π.pc code 34) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 34) (ForAllInputs (DataPopPre (π.pc code 34))) (popR64Effect (π.pc code 34) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 35) (popR64Effect (π.pc code 35) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 35) (popR64Effect (π.pc code 35) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 35) (ForAllInputs (DataPopPre (π.pc code 35))) (popR64Effect (π.pc code 35) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 36) (popR64Effect (π.pc code 36) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 36) (popR64Effect (π.pc code 36) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 36) (ForAllInputs (DataPopPre (π.pc code 36))) (popR64Effect (π.pc code 36) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 37) (popR64Effect (π.pc code 37) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 37) (popR64Effect (π.pc code 37) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 37) (ForAllInputs (DataPopPre (π.pc code 37))) (popR64Effect (π.pc code 37) 2 13) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 38) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[67]
    (.letOp (n := 70) (.out (π.pc code 38) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 38) (ForAllInputs (DataRetPre (π.pc code 38))) (retEffect) (Reg.operands [.gpr 4] [])) #v[67]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 70), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72) (some ⟨69, by decide⟩)))))))))))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (testR32R32Effect (π.pc code 31) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (testR32R32Effect (π.pc code 31) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 29) (movR32M32LowEffect (π.pc code 29) 2 (.base 5 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 29) (ForAllInputs (DataLoadPre (π.pc code 29) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 29) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 29) 2 (.base 5 (.d8 0x0))) (Reg.operands [.gpr 5] [])) #v[5]
    (.terminate (.br ⟨.local 2, RegMap.args [(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (movR64R64Effect (π.pc code 25) 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (movR64R64Effect (π.pc code 25) 2 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 26) (movR32Imm32Effect (π.pc code 26) 5 6 0x100) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (movR32Imm32Effect (π.pc code 26) 5 6 0x100) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 27) (movR64R64Effect (π.pc code 27) 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 60) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (movR64R64Effect (π.pc code 27) 7 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 61) (.out (π.pc code 28) (callEffect (fun _ => (π.sym "__fwritex")) (π.pc code 29)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 28) (ForAllInputs (DataPushPre (π.pc code 28))) (callEffect (fun _ => (π.sym "__fwritex")) (π.pc code 29)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 29⟩) #v[]
    (.terminate (.call ⟨.fn "__fwritex", RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 61), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 23) (testR32R32Effect (π.pc code 23) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (testR32R32Effect (π.pc code 23) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (movR32R32Effect (π.pc code 19) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR32R32Effect (π.pc code 19) 2 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 20) (andR32Imm8Effect (π.pc code 20) 3 0 0x20) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (andR32Imm8Effect (π.pc code 20) 3 0 0x20) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 21) (cmpR32Imm32Effect (π.pc code 21) 6 3 0xff) (EffectPart.reads (.flag .CF) [.gpr 3] []) (.flag .CF)) #v[3]
    (.letOp (n := 60) (.out (π.pc code 21) (cmpR32Imm32Effect (π.pc code 21) 6 3 0xff) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 61) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (cmpR32Imm32Effect (π.pc code 21) 6 3 0xff) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 62) (.pure (condOp 6)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 7, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 4, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 18) (subR32Imm32Effect (π.pc code 18) 6 3 0x100) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (subR32Imm32Effect (π.pc code 18) 6 3 0x100) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 3, RegMap.args [(1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 16) (movR32M32LowEffect (π.pc code 16) 2 (.base 5 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 16) (ForAllInputs (DataLoadPre (π.pc code 16) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 16) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 16) 2 (.base 5 (.d8 0x0))) (Reg.operands [.gpr 5] [])) #v[5]
    (.terminate (.br ⟨.local 3, RegMap.args [(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[4, 13]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[4, 13]
    (.letOp (n := 57) (.out (π.pc code 1) (subR32R32Effect (π.pc code 1) 2 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1] []) (.reg (.gpr 2))) #v[2, 1]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (subR32R32Effect (π.pc code 1) 2 2 1) (Reg.operands [.gpr 2, .gpr 1] [])) #v[2, 1]
    (.letOp (n := 59) (.out (π.pc code 2) (movsxR32R8Effect (π.pc code 2) 4 6 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movsxR32R8Effect (π.pc code 2) 4 6 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[55, 12]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[55, 12]
    (.letOp (n := 63) (.out (π.pc code 4) (movsxdR64R32Effect (π.pc code 4) 3 12 2) (EffectPart.reads (.reg (.gpr 12)) [.gpr 2] []) (.reg (.gpr 12))) #v[57]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movsxdR64R32Effect (π.pc code 4) 3 12 2) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 65) (.out (π.pc code 5) (movR32Imm32Effect (π.pc code 5) 5 2 0x100) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR32Imm32Effect (π.pc code 5) 5 2 0x100) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[61, 5]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[61, 5]
    (.letOp (n := 69) (.out (π.pc code 7) (movR64R64Effect (π.pc code 7) 5 7) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7] []) (.reg (.gpr 5))) #v[7]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR64R64Effect (π.pc code 7) 5 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 71) (.out (π.pc code 8) (pushR64Effect (π.pc code 8) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[67, 3]
    (.letOp (n := 72) (.exec (π.pc code 8) (ForAllInputs (DataPushPre (π.pc code 8))) (pushR64Effect (π.pc code 8) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[67, 3]
    (.letOp (n := 73) (.out (π.pc code 9) (movR32R32Effect (π.pc code 9) 3 3 12) (EffectPart.reads (.reg (.gpr 3)) [.gpr 12] []) (.reg (.gpr 3))) #v[63]
    (.letOp (n := 74) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR32R32Effect (π.pc code 9) 3 3 12) (Reg.operands [.gpr 12] [])) #v[63]
    (.letOp (n := 75) (.out (π.pc code 10) (subR64Imm32Effect (π.pc code 10) 4 0x108) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[71]
    (.letOp (n := 76) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (subR64Imm32Effect (π.pc code 10) 4 0x108) (Reg.operands [.gpr 4] [])) #v[71]
    (.letOp (n := 77) (.out (π.pc code 11) (cmpR32R32Effect (π.pc code 11) 3 12 2) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 2] []) (.flag .ZF)) #v[63, 65]
    (.letOp (n := 78) (.out (π.pc code 11) (cmpR32R32Effect (π.pc code 11) 3 12 2) (EffectPart.reads (.flag .SF) [.gpr 12, .gpr 2] []) (.flag .SF)) #v[63, 65]
    (.letOp (n := 79) (.out (π.pc code 11) (cmpR32R32Effect (π.pc code 11) 3 12 2) (EffectPart.reads (.flag .OF) [.gpr 12, .gpr 2] []) (.flag .OF)) #v[63, 65]
    (.letOp (n := 80) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (cmpR32R32Effect (π.pc code 11) 3 12 2) (Reg.operands [.gpr 12, .gpr 2] [])) #v[63, 65]
    (.letOp (n := 81) (.out (π.pc code 12) (atFlags (condHolds 14) (cmovR64R64Effect (π.pc code 12) 4 2 12)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF]) (.reg (.gpr 2))) #v[65, 63, 77, 78, 79]
    (.letOp (n := 82) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (atFlags (condHolds 14) (cmovR64R64Effect (π.pc code 12) 4 2 12)) (Reg.operands [.gpr 2, .gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF])) #v[65, 63, 77, 78, 79]
    (.letOp (n := 83) (.out (π.pc code 13) (movR64R64Effect (π.pc code 13) 7 4) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[75]
    (.letOp (n := 84) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movR64R64Effect (π.pc code 13) 7 4) (Reg.operands [.gpr 4] [])) #v[75]
    (.letOp (n := 85) (.out (π.pc code 14) (movR64R64Effect (π.pc code 14) 13 4) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[75]
    (.letOp (n := 86) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (movR64R64Effect (π.pc code 14) 13 4) (Reg.operands [.gpr 4] [])) #v[75]
    (.letOp (n := 87) (.out (π.pc code 15) (callEffect (fun _ => (π.sym "memset")) (π.pc code 16)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[75]
    (.letOp (n := 88) (.exec (π.pc code 15) (ForAllInputs (DataPushPre (π.pc code 15))) (callEffect (fun _ => (π.sym "memset")) (π.pc code 16)) (Reg.operands [.gpr 4] [])) #v[75]
    (.letOp (n := 89) (.const ⟨64, π.pc code 16⟩) #v[]
    (.terminate (.call ⟨.fn "memset", RegMap.args [(0, 0), (1, 1), (2, 81), (3, 73), (4, 87), (5, 69), (6, 59), (7, 83), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 85), (14, 14), (15, 15), (19, 77), (20, 78), (21, 79), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 90⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 89) }))))))))))))))))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node (b5 π) (.node
    (b9 π) .nil .nil) .nil)) (.node (b2 π) (.node (b4 π) (.node (b8 π) .nil .nil) .nil) (.node
    (b6 π) (.node (b10 π) .nil .nil) .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"pad.part.0", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x4091e0 : Nat := 0
noncomputable abbrev block_0x409213 : Nat := 1
noncomputable abbrev block_0x409220 : Nat := 2
noncomputable abbrev block_0x409226 : Nat := 3
noncomputable abbrev block_0x409233 : Nat := 4
noncomputable abbrev block_0x409237 : Nat := 5
noncomputable abbrev block_0x409247 : Nat := 6
noncomputable abbrev block_0x40924c : Nat := 7
noncomputable abbrev block_0x409250 : Nat := 8
noncomputable abbrev block_0x40925e : Nat := 9
noncomputable abbrev block_0x40926d : Nat := 10

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 11 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 11 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.pad_part_0
