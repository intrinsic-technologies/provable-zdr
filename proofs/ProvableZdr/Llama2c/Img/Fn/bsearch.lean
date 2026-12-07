/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.bsearch

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x57, 0x4D, 0x89, 0xC7, 0x41, 0x56, 0x41, 0x55, 0x49, 0x89, 0xCD, 0x41, 0x54, 0x49, 0x89,
    0xF4, 0x55, 0x53, 0x48, 0x89, 0xD3, 0x48, 0x83, 0xEC, 0x18, 0x48, 0x89, 0x7C, 0x24, 0x08, 0xEB,
    0x03, 0x4C, 0x89, 0xF3, 0x48, 0x85, 0xDB, 0x74, 0x2F, 0x49, 0x89, 0xDE, 0x48, 0x8B, 0x7C, 0x24,
    0x08, 0x49, 0xD1, 0xEE, 0x4C, 0x89, 0xF5, 0x49, 0x0F, 0xAF, 0xED, 0x4C, 0x01, 0xE5, 0x48, 0x89,
    0xEE, 0x41, 0xFF, 0xD7, 0x85, 0xC0, 0x78, 0xD9, 0x74, 0x10, 0x48, 0x83, 0xEB, 0x01, 0x4E, 0x8D,
    0x64, 0x2D, 0x00, 0x4C, 0x29, 0xF3, 0xEB, 0xCC, 0x31, 0xED, 0x48, 0x83, 0xC4, 0x18, 0x48, 0x89,
    0xE8, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F, 0xC3]
  instrs := [(0x0, 2), (0x2, 3), (0x5, 2), (0x7, 2), (0x9, 3), (0xc, 2), (0xe, 3), (0x11, 1),
    (0x12, 1), (0x13, 3), (0x16, 4), (0x1a, 5), (0x1f, 2), (0x21, 3), (0x24, 3), (0x27, 2),
    (0x29, 3), (0x2c, 5), (0x31, 3), (0x34, 3), (0x37, 4), (0x3b, 3), (0x3e, 3), (0x41, 3),
    (0x44, 2), (0x46, 2), (0x48, 2), (0x4a, 4), (0x4e, 5), (0x53, 3), (0x56, 2), (0x58, 2),
    (0x5a, 4), (0x5e, 3), (0x61, 1), (0x62, 1), (0x63, 2), (0x65, 2), (0x67, 2), (0x69, 2),
    (0x6b, 1)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x7 (.node 0x11 (.node 0x27 (.node 0x58 .nil .nil) .nil)
    (.node 0x41 (.node 0x69 .nil .nil) .nil)) (.node 0x1a (.node 0x34 (.node 0x62 .nil .nil) .nil)
    (.node 0x4a .nil .nil))) (.node 0xc (.node 0x13 (.node 0x2c (.node 0x5e .nil .nil) .nil)
    (.node 0x46 .nil .nil)) (.node 0x21 (.node 0x3b (.node 0x65 .nil .nil) .nil)
    (.node 0x53 .nil .nil)))) (.node 0x5 (.node 0x9 (.node 0x12 (.node 0x29
    (.node 0x5a .nil .nil) .nil) (.node 0x44 (.node 0x6b .nil .nil) .nil)) (.node 0x1f (.node 0x37
    (.node 0x63 .nil .nil) .nil) (.node 0x4e .nil .nil))) (.node 0xe (.node 0x16 (.node 0x31
    (.node 0x61 .nil .nil) .nil) (.node 0x48 .nil .nil)) (.node 0x24 (.node 0x3e
    (.node 0x67 .nil .nil) .nil) (.node 0x56 .nil .nil)))))
  firsts := (.node 0x0 (.node 0xd (.node 0x10 (.node 0x1f .nil .nil) .nil) (.node 0x1a .nil .nil))
    (.node 0xe (.node 0x18 (.node 0x20 .nil .nil) .nil) (.node 0x1b .nil .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 0] (.node [2] (.node [2, 2, 2, 2, 2, 2, 2, 4]
    (.node [2] .nil .nil) .nil) (.node [1] .nil .nil)) (.node [2, 1] (.node [3, 1]
    (.node [2, 2, 3, 3, 3, 3, 3, 3, 3] .nil .nil) .nil) (.node [2, 2, 2, 0] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffd7 (.node 0x6dff81ffc0bf1f
    (.node 0x6dff81ffc00fd6 .nil .nil) .nil) (.node 0x6dff81ffc8efff .nil .nil))
    (.node 0x6dff81ffc0bfdf (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc00ff6 .nil .nil) .nil)
    (.node 0x6dff81ffc0efff .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 32) (addR64Imm8Effect (π.pc code 32) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (addR64Imm8Effect (π.pc code 32) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 33) (movR64R64Effect (π.pc code 33) 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movR64R64Effect (π.pc code 33) 0 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 34) (popR64Effect (π.pc code 34) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 34) (popR64Effect (π.pc code 34) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 34) (ForAllInputs (DataPopPre (π.pc code 34))) (popR64Effect (π.pc code 34) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 62) (.out (π.pc code 35) (popR64Effect (π.pc code 35) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 35) (popR64Effect (π.pc code 35) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 35) (ForAllInputs (DataPopPre (π.pc code 35))) (popR64Effect (π.pc code 35) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 36) (popR64Effect (π.pc code 36) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[63]
    (.letOp (n := 66) (.out (π.pc code 36) (popR64Effect (π.pc code 36) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 36) (ForAllInputs (DataPopPre (π.pc code 36))) (popR64Effect (π.pc code 36) 2 12) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 68) (.out (π.pc code 37) (popR64Effect (π.pc code 37) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[66]
    (.letOp (n := 69) (.out (π.pc code 37) (popR64Effect (π.pc code 37) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 37) (ForAllInputs (DataPopPre (π.pc code 37))) (popR64Effect (π.pc code 37) 2 13) (Reg.operands [.gpr 4] [])) #v[66]
    (.letOp (n := 71) (.out (π.pc code 38) (popR64Effect (π.pc code 38) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[69]
    (.letOp (n := 72) (.out (π.pc code 38) (popR64Effect (π.pc code 38) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 73) (.exec (π.pc code 38) (ForAllInputs (DataPopPre (π.pc code 38))) (popR64Effect (π.pc code 38) 2 14) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 74) (.out (π.pc code 39) (popR64Effect (π.pc code 39) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[72]
    (.letOp (n := 75) (.out (π.pc code 39) (popR64Effect (π.pc code 39) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[72]
    (.letOp (n := 76) (.exec (π.pc code 39) (ForAllInputs (DataPopPre (π.pc code 39))) (popR64Effect (π.pc code 39) 2 15) (Reg.operands [.gpr 4] [])) #v[72]
    (.letOp (n := 77) (.out (π.pc code 40) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[75]
    (.letOp (n := 78) (.out (π.pc code 40) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[75]
    (.letOp (n := 79) (.exec (π.pc code 40) (ForAllInputs (DataRetPre (π.pc code 40))) (retEffect) (Reg.operands [.gpr 4] [])) #v[75]
    (.terminate (.ret (RegMap.args [(0, 57), (1, 1), (2, 2), (3, 59), (4, 78), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80) (some ⟨77, by decide⟩)))))))))))))))))))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (xorR32R32Effect (π.pc code 31) 2 5 5) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (xorR32R32Effect (π.pc code 31) 2 5 5) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 8, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (subR64Imm8Effect (π.pc code 27) 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (subR64Imm8Effect (π.pc code 27) 3 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 28) (leaR64Effect (π.pc code 28) 12 (.sib 5 (some 13) 0 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 5, .gpr 13] []) (.reg (.gpr 12))) #v[5, 13]
    (.letOp (n := 58) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (leaR64Effect (π.pc code 28) 12 (.sib 5 (some 13) 0 (.d8 0x0))) (Reg.operands [.gpr 5, .gpr 13] [])) #v[5, 13]
    (.letOp (n := 59) (.out (π.pc code 29) (subR64R64Effect (π.pc code 29) 3 14) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 14] []) (.reg (.gpr 3))) #v[55, 14]
    (.letOp (n := 60) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (subR64R64Effect (π.pc code 29) 3 14) (Reg.operands [.gpr 3, .gpr 14] [])) #v[55, 14]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b5 (_π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.pure (condOp 4)) #v[19]
    (.terminate (.condBr (Fin.last 55) ⟨.local 8, RegMap.args (entryMap (live 5)) 56⟩ ⟨.local 6, RegMap.args (entryMap (live 5)) 56⟩))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 24) (testR32R32Effect (π.pc code 24) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.out (π.pc code 24) (testR32R32Effect (π.pc code 24) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 57) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (testR32R32Effect (π.pc code 24) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 58) (.pure (condOp 8)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 16) (movR64R64Effect (π.pc code 16) 14 3) (EffectPart.reads (.reg (.gpr 14)) [.gpr 3] []) (.reg (.gpr 14))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (movR64R64Effect (π.pc code 16) 14 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 17) (movR64M64Effect (π.pc code 17) 7 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 17) (ForAllInputs (DataLoadPre (π.pc code 17) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 17) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 17) 7 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 18) (shrR64Effect (π.pc code 18) 3 14 1) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 14))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (shrR64Effect (π.pc code 18) 3 14 1) (Reg.operands [.gpr 14, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 19) (movR64R64Effect (π.pc code 19) 5 14) (EffectPart.reads (.reg (.gpr 5)) [.gpr 14] []) (.reg (.gpr 5))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR64R64Effect (π.pc code 19) 5 14) (Reg.operands [.gpr 14] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 20) (imulR64R64Effect (π.pc code 20) 4 5 13) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 13] []) (.reg (.gpr 5))) #v[61, 13]
    (.letOp (n := 64) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (imulR64R64Effect (π.pc code 20) 4 5 13) (Reg.operands [.gpr 5, .gpr 13] [])) #v[61, 13]
    (.letOp (n := 65) (.out (π.pc code 21) (addR64R64Effect (π.pc code 21) 5 12) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 12] []) (.reg (.gpr 5))) #v[63, 12]
    (.letOp (n := 66) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (addR64R64Effect (π.pc code 21) 5 12) (Reg.operands [.gpr 5, .gpr 12] [])) #v[63, 12]
    (.letOp (n := 67) (.out (π.pc code 22) (movR64R64Effect (π.pc code 22) 6 5) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR64R64Effect (π.pc code 22) 6 5) (Reg.operands [.gpr 5] [])) #v[65]
    (.letOp (n := 69) (.out (π.pc code 23) (callEffect (fun s => (Operand.reg 15 : Operand 64).read s) (π.pc code 24)) (EffectPart.reads (.target) [.gpr 4, .gpr 15] []) (.target)) #v[4, 15]
    (.letOp (n := 70) (.out (π.pc code 23) (callEffect (fun s => (Operand.reg 15 : Operand 64).read s) (π.pc code 24)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 71) (.exec (π.pc code 23) (ForAllInputs (DataCallPre (π.pc code 23) (fun s => (Operand.reg 15 : Operand 64).read s))) (callEffect (fun s => (Operand.reg 15 : Operand 64).read s) (π.pc code 24)) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 72) (.const ⟨64, π.pc code 24⟩) #v[]
    (.terminate (.switchCall ⟨69, by decide⟩ (VM.functionEdges π ["compare_tokens"] (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 70), (5, 65), (6, 67), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73)) { target := .local 4, kept := #v[], arity := rfl, guard := some (Fin.last 72) })))))))))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 14) (testR64R64Effect (π.pc code 14) 3 3) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 3] []) (.flag .ZF)) #v[3, 3]
    (.letOp (n := 56) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (testR64R64Effect (π.pc code 14) 3 3) (Reg.operands [.gpr 3, .gpr 3] [])) #v[3, 3]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (movR64R64Effect (π.pc code 13) 3 14) (EffectPart.reads (.reg (.gpr 3)) [.gpr 14] []) (.reg (.gpr 3))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movR64R64Effect (π.pc code 13) 3 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 15 8) (EffectPart.reads (.reg (.gpr 15)) [.gpr 8] []) (.reg (.gpr 15))) #v[8]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 15 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[59, 13]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[59, 13]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 13 1) (EffectPart.reads (.reg (.gpr 13)) [.gpr 1] []) (.reg (.gpr 13))) #v[1]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 13 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[61, 12]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[61, 12]
    (.letOp (n := 67) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 12 6) (EffectPart.reads (.reg (.gpr 12)) [.gpr 6] []) (.reg (.gpr 12))) #v[6]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 12 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 69) (.out (π.pc code 7) (pushR64Effect (π.pc code 7) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[65, 5]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (pushR64Effect (π.pc code 7) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[65, 5]
    (.letOp (n := 71) (.out (π.pc code 8) (pushR64Effect (π.pc code 8) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[69, 3]
    (.letOp (n := 72) (.exec (π.pc code 8) (ForAllInputs (DataPushPre (π.pc code 8))) (pushR64Effect (π.pc code 8) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[69, 3]
    (.letOp (n := 73) (.out (π.pc code 9) (movR64R64Effect (π.pc code 9) 3 2) (EffectPart.reads (.reg (.gpr 3)) [.gpr 2] []) (.reg (.gpr 3))) #v[2]
    (.letOp (n := 74) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR64R64Effect (π.pc code 9) 3 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 75) (.out (π.pc code 10) (subR64Imm8Effect (π.pc code 10) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[71]
    (.letOp (n := 76) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (subR64Imm8Effect (π.pc code 10) 4 0x18) (Reg.operands [.gpr 4] [])) #v[71]
    (.letOp (n := 77) (.exec (π.pc code 11) (ForAllInputs (DataStorePre (π.pc code 11) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 11) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 11) 7 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 75]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 73), (4, 75), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 67), (13, 63), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩))))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node
    (b5 π) .nil .nil)) (.node (b2 π) (.node (b4 π) (.node (b8 π) .nil .nil) .nil) (.node
    (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"bsearch", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40c020 : Nat := 0
noncomputable abbrev block_0x40c041 : Nat := 1
noncomputable abbrev block_0x40c044 : Nat := 2
noncomputable abbrev block_0x40c049 : Nat := 3
noncomputable abbrev block_0x40c064 : Nat := 4
noncomputable abbrev block_0x40c068 : Nat := 5
noncomputable abbrev block_0x40c06a : Nat := 6
noncomputable abbrev block_0x40c078 : Nat := 7
noncomputable abbrev block_0x40c07a : Nat := 8

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 9 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 9 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.bsearch
