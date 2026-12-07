/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Gate.Img.Fn.f_406520

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x57, 0x41, 0x56, 0x41, 0x54, 0x53, 0x50, 0x49, 0x89, 0xD6, 0x49, 0x89, 0xF7, 0x48, 0x89,
    0xFB, 0xBE, 0x02, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x3C, 0xFF, 0x74, 0x04, 0x31,
    0xC0, 0xEB, 0x29, 0x48, 0x8B, 0x7B, 0x10, 0x31, 0xC0, 0x49, 0x89, 0xFC, 0x4D, 0x01, 0xF4, 0x72,
    0x1B, 0x4C, 0x3B, 0x63, 0x08, 0x77, 0x15, 0x48, 0x03, 0x3B, 0x4C, 0x89, 0xFE, 0x4C, 0x89, 0xF2,
    0xFF, 0x15, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x89, 0x63, 0x10, 0xB0, 0xFF, 0x48, 0x83, 0xC4, 0x08,
    0x5B, 0x41, 0x5C, 0x41, 0x5E, 0x41, 0x5F, 0xC3]
  instrs := [(0x0, 2), (0x2, 2), (0x4, 2), (0x6, 1), (0x7, 1), (0x8, 3), (0xb, 3), (0xe, 3),
    (0x11, 5), (0x16, 5), (0x1b, 2), (0x1d, 2), (0x1f, 2), (0x21, 2), (0x23, 4), (0x27, 2),
    (0x29, 3), (0x2c, 3), (0x2f, 2), (0x31, 4), (0x35, 2), (0x37, 3), (0x3a, 3), (0x3d, 3),
    (0x40, 6), (0x46, 4), (0x4a, 2), (0x4c, 4), (0x50, 1), (0x51, 2), (0x53, 2), (0x55, 2),
    (0x57, 1)]
  relocs := [⟨0x17, .plt32, "f_406410", (-4)⟩, ⟨0x42, .pc32, "rodata", 740⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x6 (.node 0xe (.node 0x27 (.node 0x55 .nil .nil) .nil)
    (.node 0x3d .nil .nil)) (.node 0x1d (.node 0x31 .nil .nil) (.node 0x4c .nil .nil))) (.node 0x8
    (.node 0x16 (.node 0x2c .nil .nil) (.node 0x46 .nil .nil)) (.node 0x21 (.node 0x37 .nil .nil)
    (.node 0x51 .nil .nil)))) (.node 0x4 (.node 0x7 (.node 0x11 (.node 0x29
    (.node 0x57 .nil .nil) .nil) (.node 0x40 .nil .nil)) (.node 0x1f (.node 0x35 .nil .nil)
    (.node 0x50 .nil .nil))) (.node 0xb (.node 0x1b (.node 0x2f .nil .nil) (.node 0x4a .nil .nil))
    (.node 0x23 (.node 0x3a .nil .nil) (.node 0x53 .nil .nil)))))
  firsts := (.node 0x0 (.node 0xa (.node 0xe (.node 0x1b .nil .nil) .nil) (.node 0x15 .nil .nil))
    (.node 0xc (.node 0x13 .nil .nil) (.node 0x19 .nil .nil)))

noncomputable def sig : FnSig := ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (.node [2, 1] (.node [2, 2, 2, 3, 1]
    (.node [2, 3, 3, 3, 3, 3] .nil .nil) .nil) (.node [2, 2, 2, 3] .nil .nil)) (.node [2, 0]
    (.node [3, 1] .nil .nil) (.node [1, 2] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0ffff (.node 0x6c00807fc0efff (.node 0x6c00807fc0ef7e
    (.node 0x6c00807fc02ff7 .nil .nil) .nil) (.node 0x6c00807fc0ffbb .nil .nil))
    (.node 0x6c00807fc02ff6 (.node 0x6c00807fc0ffff .nil .nil) (.node 0x6c00807fc03fff .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (addR64Imm8Effect (π.pc code 27) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (addR64Imm8Effect (π.pc code 27) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 28) (popR64Effect (π.pc code 28) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 28) (popR64Effect (π.pc code 28) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 28) (ForAllInputs (DataPopPre (π.pc code 28))) (popR64Effect (π.pc code 28) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 29) (popR64Effect (π.pc code 29) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 29) (popR64Effect (π.pc code 29) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 29) (ForAllInputs (DataPopPre (π.pc code 29))) (popR64Effect (π.pc code 29) 2 12) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 30) (popR64Effect (π.pc code 30) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 30) (popR64Effect (π.pc code 30) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 30) (ForAllInputs (DataPopPre (π.pc code 30))) (popR64Effect (π.pc code 30) 2 14) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 31) (popR64Effect (π.pc code 31) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 31) (popR64Effect (π.pc code 31) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 31) (ForAllInputs (DataPopPre (π.pc code 31))) (popR64Effect (π.pc code 31) 2 15) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 32) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[67]
    (.letOp (n := 70) (.out (π.pc code 32) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 32) (ForAllInputs (DataRetPre (π.pc code 32))) (retEffect) (Reg.operands [.gpr 4] [])) #v[67]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 70), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 60), (13, 13), (14, 63), (15, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 72) (some ⟨69, by decide⟩)))))))))))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 25) (ForAllInputs (DataStorePre (π.pc code 25) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 25) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 25) 12 (.base 3 (.d8 0x10))) (Reg.operands [.gpr 12, .gpr 3] [])) #v[12, 3]
    (.letOp (n := 56) (.out (π.pc code 26) (movR8Imm8Effect (π.pc code 26) 2 0 0xff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (movR8Imm8Effect (π.pc code 26) 2 0 0xff) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 7, RegMap.args [(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 21) (addR64M64Effect (π.pc code 21) 7 (.base 3 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 3] []) (.reg (.gpr 7))) #v[7, 3]
    (.letOp (n := 56) (.exec (π.pc code 21) (ForAllInputs (DataLoadPre (π.pc code 21) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 21) + BitVec.ofNat 64 3)) 8)) (addR64M64Effect (π.pc code 21) 7 (.base 3 .none)) (Reg.operands [.gpr 7, .gpr 3] [])) #v[7, 3]
    (.letOp (n := 57) (.out (π.pc code 22) (movR64R64Effect (π.pc code 22) 6 15) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15] []) (.reg (.gpr 6))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR64R64Effect (π.pc code 22) 6 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 23) (movR64R64Effect (π.pc code 23) 2 14) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (movR64R64Effect (π.pc code 23) 2 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 61) (.out (π.pc code 24) (callEffect (callMemPtr (π.pc code 24) (.rip (π.rel32 code 1))) ((π.pc code 24) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 1))))) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 24) (GoesTo (ForAllInputs (DataCallMemPre (π.pc code 24) (.rip (π.rel32 code 1)))) (callEffect (callMemPtr (π.pc code 24) (.rip (π.rel32 code 1))) ((π.pc code 24) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 1))))) (π.sym "f_4067f0")) (callEffect (callMemPtr (π.pc code 24) (.rip (π.rel32 code 1))) ((π.pc code 24) + BitVec.ofNat 64 (callMemLen (.rip (π.rel32 code 1))))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 25⟩) #v[]
    (.terminate (.call ⟨.fn "f_4067f0", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (cmpR64M64Effect (π.pc code 19) 12 (.base 3 (.d8 0x8))) (EffectPart.reads (.flag .CF) [.gpr 12, .gpr 3] []) (.flag .CF)) #v[12, 3]
    (.letOp (n := 56) (.out (π.pc code 19) (cmpR64M64Effect (π.pc code 19) 12 (.base 3 (.d8 0x8))) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 3] []) (.flag .ZF)) #v[12, 3]
    (.letOp (n := 57) (.exec (π.pc code 19) (ForAllInputs (DataLoadPre (π.pc code 19) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 19) + BitVec.ofNat 64 4)) 8)) (cmpR64M64Effect (π.pc code 19) 12 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 12, .gpr 3] [])) #v[12, 3]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 14) (movR64M64Effect (π.pc code 14) 7 (.base 3 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 14) (ForAllInputs (DataLoadPre (π.pc code 14) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 14) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 14) 7 (.base 3 (.d8 0x10))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 15) (xorR32R32Effect (π.pc code 15) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (xorR32R32Effect (π.pc code 15) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 16) (movR64R64Effect (π.pc code 16) 12 7) (EffectPart.reads (.reg (.gpr 12)) [.gpr 7] []) (.reg (.gpr 12))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (movR64R64Effect (π.pc code 16) 12 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 17) (addR64R64Effect (π.pc code 17) 12 14) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 14] []) (.reg (.gpr 12))) #v[59, 14]
    (.letOp (n := 62) (.out (π.pc code 17) (addR64R64Effect (π.pc code 17) 12 14) (EffectPart.reads (.flag .CF) [.gpr 12, .gpr 14] []) (.flag .CF)) #v[59, 14]
    (.letOp (n := 63) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (addR64R64Effect (π.pc code 17) 12 14) (Reg.operands [.gpr 12, .gpr 14] [])) #v[59, 14]
    (.letOp (n := 64) (.pure (condOp 2)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 7, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 13), (14, 14), (15, 15), (16, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 4, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 13), (14, 14), (15, 15), (16, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (xorR32R32Effect (π.pc code 12) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (xorR32R32Effect (π.pc code 12) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 7, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (cmpAlImm8Effect (π.pc code 10) 0xff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (cmpAlImm8Effect (π.pc code 10) 0xff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[57, 12]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[57, 12]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[59, 3]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[59, 3]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 1 0) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 0] []) (.reg (.gpr 4))) #v[61, 0]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 1 0) (Reg.operands [.gpr 4, .gpr 0] [])) #v[61, 0]
    (.letOp (n := 65) (.out (π.pc code 5) (movR64R64Effect (π.pc code 5) 14 2) (EffectPart.reads (.reg (.gpr 14)) [.gpr 2] []) (.reg (.gpr 14))) #v[2]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR64R64Effect (π.pc code 5) 14 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 67) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 15 6) (EffectPart.reads (.reg (.gpr 15)) [.gpr 6] []) (.reg (.gpr 15))) #v[6]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 15 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 69) (.out (π.pc code 7) (movR64R64Effect (π.pc code 7) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR64R64Effect (π.pc code 7) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 71) (.out (π.pc code 8) (movR32Imm32Effect (π.pc code 8) 5 6 0x2) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR32Imm32Effect (π.pc code 8) 5 6 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 73) (.out (π.pc code 9) (callEffect (fun _ => (π.sym "f_406410")) (π.pc code 10)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 74) (.exec (π.pc code 9) (ForAllInputs (DataPushPre (π.pc code 9))) (callEffect (fun _ => (π.sym "f_406410")) (π.pc code 10)) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 75) (.const ⟨64, π.pc code 10⟩) #v[]
    (.terminate (.call ⟨.fn "f_406410", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 69), (4, 73), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (15, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 75) }))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node
    (b5 π) .nil .nil)) (.node (b2 π) (.node (b4 π) .nil .nil) (.node (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"f_406520", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x406520 : Nat := 0
noncomputable abbrev block_0x40653b : Nat := 1
noncomputable abbrev block_0x40653f : Nat := 2
noncomputable abbrev block_0x406543 : Nat := 3
noncomputable abbrev block_0x406551 : Nat := 4
noncomputable abbrev block_0x406557 : Nat := 5
noncomputable abbrev block_0x406566 : Nat := 6
noncomputable abbrev block_0x40656c : Nat := 7

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 8 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 8 (by kernel_decide)

end ProvableZdr.Gate.Img.Fn.f_406520
