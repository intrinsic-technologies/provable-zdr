/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__fseeko_unlocked

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x54, 0x55, 0x53, 0x83, 0xFA, 0x02, 0x77, 0x5A, 0x48, 0x89, 0xFB, 0x49, 0x89, 0xF4, 0x89,
    0xD5, 0x83, 0xFA, 0x01, 0x74, 0x5F, 0x48, 0x8B, 0x43, 0x38, 0x48, 0x39, 0x43, 0x28, 0x74, 0x11,
    0x31, 0xD2, 0x31, 0xF6, 0x48, 0x89, 0xDF, 0xFF, 0x53, 0x48, 0x48, 0x83, 0x7B, 0x28, 0x00, 0x74,
    0x3D, 0x66, 0x0F, 0xEF, 0xC0, 0x89, 0xEA, 0x4C, 0x89, 0xE6, 0x48, 0x89, 0xDF, 0x0F, 0x11, 0x43,
    0x20, 0x48, 0xC7, 0x43, 0x38, 0x00, 0x00, 0x00, 0x00, 0xFF, 0x53, 0x50, 0x66, 0x0F, 0xEF, 0xC0,
    0x48, 0x85, 0xC0, 0x78, 0x19, 0x83, 0x23, 0xEF, 0x31, 0xC0, 0x0F, 0x11, 0x43, 0x08, 0x5B, 0x5D,
    0x41, 0x5C, 0xC3, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xC7, 0x00, 0x16, 0x00, 0x00, 0x00, 0xB8, 0xFF,
    0xFF, 0xFF, 0xFF, 0xEB, 0xE9, 0x48, 0x8B, 0x47, 0x10, 0x48, 0x85, 0xC0, 0x74, 0x98, 0x48, 0x2B,
    0x47, 0x08, 0x49, 0x29, 0xC4, 0xEB, 0x8F]
  instrs := [(0x0, 2), (0x2, 1), (0x3, 1), (0x4, 3), (0x7, 2), (0x9, 3), (0xc, 3), (0xf, 2),
    (0x11, 3), (0x14, 2), (0x16, 4), (0x1a, 4), (0x1e, 2), (0x20, 2), (0x22, 2), (0x24, 3),
    (0x27, 3), (0x2a, 5), (0x2f, 2), (0x31, 4), (0x35, 2), (0x37, 3), (0x3a, 3), (0x3d, 4),
    (0x41, 8), (0x49, 3), (0x4c, 4), (0x50, 3), (0x53, 2), (0x55, 3), (0x58, 2), (0x5a, 4),
    (0x5e, 1), (0x5f, 1), (0x60, 2), (0x62, 1), (0x63, 5), (0x68, 6), (0x6e, 5), (0x73, 2),
    (0x75, 4), (0x79, 3), (0x7c, 2), (0x7e, 4), (0x82, 3), (0x85, 2)]
  relocs := [⟨0x64, .plt32, "__errno_location", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x4 (.node 0xf (.node 0x24 (.node 0x5a .nil .nil) .nil)
    (.node 0x3d (.node 0x73 .nil .nil) .nil)) (.node 0x1a (.node 0x31 (.node 0x62 .nil .nil) .nil)
    (.node 0x50 (.node 0x7e .nil .nil) .nil))) (.node 0x9 (.node 0x14 (.node 0x2a
    (.node 0x5f .nil .nil) .nil) (.node 0x49 (.node 0x79 .nil .nil) .nil)) (.node 0x20 (.node 0x37
    (.node 0x68 .nil .nil) .nil) (.node 0x55 (.node 0x85 .nil .nil) .nil)))) (.node 0x3 (.node 0x7
    (.node 0x11 (.node 0x27 (.node 0x5e .nil .nil) .nil) (.node 0x41 (.node 0x75 .nil .nil) .nil))
    (.node 0x1e (.node 0x35 (.node 0x63 .nil .nil) .nil) (.node 0x53
    (.node 0x82 .nil .nil) .nil))) (.node 0xc (.node 0x16 (.node 0x2f (.node 0x60 .nil .nil) .nil)
    (.node 0x4c (.node 0x7c .nil .nil) .nil)) (.node 0x22 (.node 0x3a (.node 0x6e .nil .nil) .nil)
    (.node 0x58 .nil .nil)))))
  firsts := (.node 0x0 (.node 0x5 (.node 0xd (.node 0x1d .nil .nil) (.node 0x26 .nil .nil))
    (.node 0x13 (.node 0x24 .nil .nil) (.node 0x2b .nil .nil))) (.node 0xa (.node 0x11
    (.node 0x20 .nil .nil) (.node 0x28 .nil .nil)) (.node 0x1a (.node 0x25 .nil .nil) .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 3, 1] (.node [2, 2, 2, 2, 1] (.node [2, 2, 2, 4] (.node [1, 2, 1] .nil .nil)
    (.node [2, 0] .nil .nil)) (.node [2, 2, 2, 2, 1, 1, 4] (.node [3] .nil .nil)
    (.node [2, 2, 0] .nil .nil))) (.node [2, 2, 1] (.node [2, 1] (.node [3, 3, 3, 3] .nil .nil)
    (.node [2, 2, 1] .nil .nil)) (.node [2, 2, 1] (.node [1] .nil .nil) .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0efd6 (.node 0x6dff81ffc0ff3b
    (.node 0x6dff81ffc0efde .nil .nil) (.node 0x6dff81ffc0efd6 .nil .nil)) (.node 0x6c00807fc0f33b
    (.node 0x6dff81ffc0ffff .nil .nil) (.node 0x6dff81ffc0ffbb .nil .nil)))
    (.node 0x6dff81ffc0ff3a (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0efd7 .nil .nil)
    (.node 0x6dff81ffc0ffba .nil .nil)) (.node 0x6dff81ffc0efdf
    (.node 0x6dff81ffc0efd7 .nil .nil) .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 43) (subR64M64Effect (π.pc code 43) 0 (.base 7 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[0, 7]
    (.letOp (n := 56) (.exec (π.pc code 43) (ForAllInputs (DataLoadPre (π.pc code 43) (fun s => AddrMode.addr (.base 7 (.d8 0x8)) s ((π.pc code 43) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 43) 0 (.base 7 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.letOp (n := 57) (.out (π.pc code 44) (subR64R64Effect (π.pc code 44) 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 0] []) (.reg (.gpr 12))) #v[12, 55]
    (.letOp (n := 58) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (subR64R64Effect (π.pc code 44) 12 0) (Reg.operands [.gpr 12, .gpr 0] [])) #v[12, 55]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 40) (movR64M64Effect (π.pc code 40) 0 (.base 7 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 40) (ForAllInputs (DataLoadPre (π.pc code 40) (fun s => AddrMode.addr (.base 7 (.d8 0x10)) s ((π.pc code 40) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 40) 0 (.base 7 (.d8 0x10))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 41) (testR64R64Effect (π.pc code 41) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (testR64R64Effect (π.pc code 41) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 2, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 13, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 38) (movR32Imm32Effect (π.pc code 38) 5 0 0xffffffff) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (movR32Imm32Effect (π.pc code 38) 5 0 0xffffffff) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 37) (ForAllInputs (DataStorePre (π.pc code 37) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 37) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 37) 6 (.base 0 .none) 0x16) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 36) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 37)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 36) (ForAllInputs (DataPushPre (π.pc code 36))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 37)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 37⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 10, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 32) (popR64Effect (π.pc code 32) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 56) (.out (π.pc code 32) (popR64Effect (π.pc code 32) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 32) (ForAllInputs (DataPopPre (π.pc code 32))) (popR64Effect (π.pc code 32) 1 3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 33) (popR64Effect (π.pc code 33) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[56]
    (.letOp (n := 59) (.out (π.pc code 33) (popR64Effect (π.pc code 33) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 33) (ForAllInputs (DataPopPre (π.pc code 33))) (popR64Effect (π.pc code 33) 1 5) (Reg.operands [.gpr 4] [])) #v[56]
    (.letOp (n := 61) (.out (π.pc code 34) (popR64Effect (π.pc code 34) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[59]
    (.letOp (n := 62) (.out (π.pc code 34) (popR64Effect (π.pc code 34) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 34) (ForAllInputs (DataPopPre (π.pc code 34))) (popR64Effect (π.pc code 34) 2 12) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 64) (.out (π.pc code 35) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[62]
    (.letOp (n := 65) (.out (π.pc code 35) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[62]
    (.letOp (n := 66) (.exec (π.pc code 35) (ForAllInputs (DataRetPre (π.pc code 35))) (retEffect) (Reg.operands [.gpr 4] [])) #v[62]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 65), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67) (some ⟨64, by decide⟩))))))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 29) (ForAllInputs (DataRmwPre (π.pc code 29) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 29) + BitVec.ofNat 64 3)) 4)) (andMImm8Effect (π.pc code 29) 3 32 (.base 3 .none) 0xef) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 56) (.out (π.pc code 30) (xorR32R32Effect (π.pc code 30) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (xorR32R32Effect (π.pc code 30) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.exec (π.pc code 31) (ForAllInputs (DataStorePre (π.pc code 31) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 31) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 31) 4 0 (.base 3 (.d8 0x8))) (Reg.operands [.xmm 0, .gpr 3] [])) #v[23, 3]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 26) (pxorXmmXmmEffect (π.pc code 26) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (pxorXmmXmmEffect (π.pc code 26) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.out (π.pc code 27) (testR64R64Effect (π.pc code 27) 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (testR64R64Effect (π.pc code 27) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 59) (.pure (condOp 8)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (pxorXmmXmmEffect (π.pc code 19) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (pxorXmmXmmEffect (π.pc code 19) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.out (π.pc code 20) (movR32R32Effect (π.pc code 20) 2 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR32R32Effect (π.pc code 20) 2 2 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 21) (movR64R64Effect (π.pc code 21) 6 12) (EffectPart.reads (.reg (.gpr 6)) [.gpr 12] []) (.reg (.gpr 6))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR64R64Effect (π.pc code 21) 6 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 61) (.out (π.pc code 22) (movR64R64Effect (π.pc code 22) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR64R64Effect (π.pc code 22) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 63) (.exec (π.pc code 23) (ForAllInputs (DataStorePre (π.pc code 23) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((π.pc code 23) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 23) 4 0 (.base 3 (.d8 0x20))) (Reg.operands [.xmm 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 64) (.exec (π.pc code 24) (ForAllInputs (DataStorePre (π.pc code 24) (fun s => AddrMode.addr (.base 3 (.d8 0x38)) s ((π.pc code 24) + BitVec.ofNat 64 8)) 8)) (movM64Imm32Effect (π.pc code 24) (.base 3 (.d8 0x38)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 65) (.out (π.pc code 25) (callEffect (callMemPtr (π.pc code 25) (.base 3 (.d8 0x50))) ((π.pc code 25) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x50))))) (EffectPart.reads (.target) [.gpr 4, .gpr 3] []) (.target)) #v[4, 3]
    (.letOp (n := 66) (.out (π.pc code 25) (callEffect (callMemPtr (π.pc code 25) (.base 3 (.d8 0x50))) ((π.pc code 25) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x50))))) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 67) (.exec (π.pc code 25) (ForAllInputs (DataCallMemPre (π.pc code 25) (.base 3 (.d8 0x50)))) (callEffect (callMemPtr (π.pc code 25) (.base 3 (.d8 0x50))) ((π.pc code 25) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x50))))) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 68) (.const ⟨64, π.pc code 26⟩) #v[]
    (.terminate (.switchCall ⟨65, by decide⟩ (VM.functionEdges π ["__stdio_seek"] (RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 66), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 69)) { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 68) })))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (cmpMImm8Effect (π.pc code 17) 5 64 (.base 3 (.d8 0x28)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 17) (ForAllInputs (DataLoadPre (π.pc code 17) (fun s => AddrMode.addr (.base 3 (.d8 0x28)) s ((π.pc code 17) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 17) 5 64 (.base 3 (.d8 0x28)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (xorR32R32Effect (π.pc code 13) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (xorR32R32Effect (π.pc code 13) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 14) (xorR32R32Effect (π.pc code 14) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (xorR32R32Effect (π.pc code 14) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 15) (movR64R64Effect (π.pc code 15) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR64R64Effect (π.pc code 15) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 16) (callEffect (callMemPtr (π.pc code 16) (.base 3 (.d8 0x48))) ((π.pc code 16) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x48))))) (EffectPart.reads (.target) [.gpr 4, .gpr 3] []) (.target)) #v[4, 3]
    (.letOp (n := 62) (.out (π.pc code 16) (callEffect (callMemPtr (π.pc code 16) (.base 3 (.d8 0x48))) ((π.pc code 16) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x48))))) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 63) (.exec (π.pc code 16) (ForAllInputs (DataCallMemPre (π.pc code 16) (.base 3 (.d8 0x48)))) (callEffect (callMemPtr (π.pc code 16) (.base 3 (.d8 0x48))) ((π.pc code 16) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x48))))) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 64) (.const ⟨64, π.pc code 17⟩) #v[]
    (.terminate (.switchCall ⟨61, by decide⟩ (VM.functionEdges π ["__stdio_write", "__stdout_write", "sn_write"] (RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 62), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65)) { target := .local 4, kept := #v[], arity := rfl, guard := some (Fin.last 64) })))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (movR64M64Effect (π.pc code 10) 0 (.base 3 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 10) (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.base 3 (.d8 0x38)) s ((π.pc code 10) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 10) 0 (.base 3 (.d8 0x38))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 11) (cmpMREffect (π.pc code 11) 4 64 0 (.base 3 (.d8 0x28))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 11) (ForAllInputs (DataLoadPre (π.pc code 11) (fun s => AddrMode.addr (.base 3 (.d8 0x28)) s ((π.pc code 11) + BitVec.ofNat 64 4)) 8)) (cmpMREffect (π.pc code 11) 4 64 0 (.base 3 (.d8 0x28))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 5, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 3, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 5) (movR64R64Effect (π.pc code 5) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR64R64Effect (π.pc code 5) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 12 6) (EffectPart.reads (.reg (.gpr 12)) [.gpr 6] []) (.reg (.gpr 12))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 12 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 7) (movR32R32Effect (π.pc code 7) 2 5 2) (EffectPart.reads (.reg (.gpr 5)) [.gpr 2] []) (.reg (.gpr 5))) #v[2]
    (.letOp (n := 60) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR32R32Effect (π.pc code 7) 2 5 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 61) (.out (π.pc code 8) (cmpR32Imm8Effect (π.pc code 8) 3 2 0x1) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 62) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (cmpR32Imm8Effect (π.pc code 8) 3 2 0x1) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 12, RegMap.args [(1, 1), (2, 2), (3, 55), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 2, RegMap.args [(1, 1), (2, 2), (3, 55), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[4, 12]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[4, 12]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[55, 5]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[57, 3]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[57, 3]
    (.letOp (n := 61) (.out (π.pc code 3) (cmpR32Imm8Effect (π.pc code 3) 3 2 0x2) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[2]
    (.letOp (n := 62) (.out (π.pc code 3) (cmpR32Imm8Effect (π.pc code 3) 3 2 0x2) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 63) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (cmpR32Imm8Effect (π.pc code 3) 3 2 0x2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 64) (.pure (condOp 7)) #v[61, 62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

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

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__fseeko_unlocked", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x4089fc : Nat := 0
noncomputable abbrev block_0x408a05 : Nat := 1
noncomputable abbrev block_0x408a12 : Nat := 2
noncomputable abbrev block_0x408a1c : Nat := 3
noncomputable abbrev block_0x408a26 : Nat := 4
noncomputable abbrev block_0x408a2d : Nat := 5
noncomputable abbrev block_0x408a48 : Nat := 6
noncomputable abbrev block_0x408a51 : Nat := 7
noncomputable abbrev block_0x408a5a : Nat := 8
noncomputable abbrev block_0x408a5f : Nat := 9
noncomputable abbrev block_0x408a64 : Nat := 10
noncomputable abbrev block_0x408a6a : Nat := 11
noncomputable abbrev block_0x408a71 : Nat := 12
noncomputable abbrev block_0x408a7a : Nat := 13

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 14 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 14 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__fseeko_unlocked
