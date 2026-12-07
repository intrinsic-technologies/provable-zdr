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
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.free_tokenizer

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x55, 0x48, 0x89, 0xFD, 0x53, 0x48, 0x83, 0xEC, 0x08, 0x8B, 0x47, 0x18, 0x85, 0xC0, 0x7E, 0x26,
    0x31, 0xDB, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x00,
    0x48, 0x8B, 0x45, 0x00, 0x48, 0x8B, 0x3C, 0xD8, 0x48, 0x83, 0xC3, 0x01, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x39, 0x5D, 0x18, 0x7F, 0xEA, 0x48, 0x8B, 0x7D, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x8B, 0x7D, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x7D, 0x10, 0x48, 0x83, 0xC4, 0x08,
    0x5B, 0x5D, 0xE9, 0x00, 0x00, 0x00, 0x00]
  instrs := [(0x0, 1), (0x1, 3), (0x4, 1), (0x5, 4), (0x9, 3), (0xc, 2), (0xe, 2), (0x10, 2),
    (0x12, 11), (0x1d, 3), (0x20, 4), (0x24, 4), (0x28, 4), (0x2c, 5), (0x31, 3), (0x34, 2),
    (0x36, 4), (0x3a, 5), (0x3f, 4), (0x43, 5), (0x48, 4), (0x4c, 4), (0x50, 1), (0x51, 1),
    (0x52, 5)]
  relocs := [⟨0x2d, .plt32, "free", (-4)⟩, ⟨0x3b, .plt32, "free", (-4)⟩,
    ⟨0x44, .plt32, "free", (-4)⟩, ⟨0x53, .plt32, "free", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x5 (.node 0x10 (.node 0x34 .nil .nil)
    (.node 0x51 .nil .nil)) (.node 0x24 (.node 0x43 .nil .nil) .nil)) (.node 0xc (.node 0x1d
    (.node 0x3a .nil .nil) .nil) (.node 0x2c (.node 0x4c .nil .nil) .nil))) (.node 0x4 (.node 0x9
    (.node 0x12 (.node 0x36 .nil .nil) (.node 0x52 .nil .nil)) (.node 0x28
    (.node 0x48 .nil .nil) .nil)) (.node 0xe (.node 0x20 (.node 0x3f .nil .nil) .nil) (.node 0x31
    (.node 0x50 .nil .nil) .nil))))
  firsts := (.node 0x0 (.node 0x7 (.node 0xe .nil .nil) (.node 0x12 .nil .nil)) (.node 0xa
    (.node 0x10 .nil .nil) (.node 0x14 .nil .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 4, 1] (.node [2, 1, 1] (.node [4, 1] .nil .nil) (.node [2, 3] .nil .nil))
    (.node [2, 2, 2, 3] (.node [2, 3] .nil .nil) (.node [2, 2, 3, 3, 0] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ff76 (.node 0x6dff81ffc0ff7f .nil .nil)
    (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc0ff7e (.node 0x6dff81ffc0ff7f .nil .nil)
    (.node 0x6dff81ffc0ff77 .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (movR64M64Effect (π.pc code 20) 7 (.base 5 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 20) (ForAllInputs (DataLoadPre (π.pc code 20) (fun s => AddrMode.addr (.base 5 (.d8 0x10)) s ((π.pc code 20) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 20) 7 (.base 5 (.d8 0x10))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 21) (addR64Imm8Effect (π.pc code 21) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (addR64Imm8Effect (π.pc code 21) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 22) (popR64Effect (π.pc code 22) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[57]
    (.letOp (n := 60) (.out (π.pc code 22) (popR64Effect (π.pc code 22) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 22) (ForAllInputs (DataPopPre (π.pc code 22))) (popR64Effect (π.pc code 22) 1 3) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 62) (.out (π.pc code 23) (popR64Effect (π.pc code 23) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 23) (popR64Effect (π.pc code 23) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 23) (ForAllInputs (DataPopPre (π.pc code 23))) (popR64Effect (π.pc code 23) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.terminate (.br ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 59), (4, 63), (5, 62), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 18) (movR64M64Effect (π.pc code 18) 7 (.base 5 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 18) (ForAllInputs (DataLoadPre (π.pc code 18) (fun s => AddrMode.addr (.base 5 (.d8 0x8)) s ((π.pc code 18) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 18) 7 (.base 5 (.d8 0x8))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 19) (callEffect (fun _ => (π.sym "free")) (π.pc code 20)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 19) (ForAllInputs (DataPushPre (π.pc code 19))) (callEffect (fun _ => (π.sym "free")) (π.pc code 20)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 20⟩) #v[]
    (.terminate (.call ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 16) (movR64M64Effect (π.pc code 16) 7 (.base 5 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 16) (ForAllInputs (DataLoadPre (π.pc code 16) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 16) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 16) 7 (.base 5 (.d8 0x0))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 17) (callEffect (fun _ => (π.sym "free")) (π.pc code 18)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 17) (ForAllInputs (DataPushPre (π.pc code 17))) (callEffect (fun _ => (π.sym "free")) (π.pc code 18)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 18⟩) #v[]
    (.terminate (.call ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 5, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 14) (cmpMREffect (π.pc code 14) 3 32 3 (.base 5 (.d8 0x18))) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 5] []) (.flag .ZF)) #v[3, 5]
    (.letOp (n := 56) (.out (π.pc code 14) (cmpMREffect (π.pc code 14) 3 32 3 (.base 5 (.d8 0x18))) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 5] []) (.flag .SF)) #v[3, 5]
    (.letOp (n := 57) (.out (π.pc code 14) (cmpMREffect (π.pc code 14) 3 32 3 (.base 5 (.d8 0x18))) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 5] []) (.flag .OF)) #v[3, 5]
    (.letOp (n := 58) (.exec (π.pc code 14) (ForAllInputs (DataLoadPre (π.pc code 14) (fun s => AddrMode.addr (.base 5 (.d8 0x18)) s ((π.pc code 14) + BitVec.ofNat 64 3)) 4)) (cmpMREffect (π.pc code 14) 3 32 3 (.base 5 (.d8 0x18))) (Reg.operands [.gpr 3, .gpr 5] [])) #v[3, 5]
    (.letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (movR64M64Effect (π.pc code 10) 0 (.base 5 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 10) (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 10) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 10) 0 (.base 5 (.d8 0x0))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 11) (movR64M64Effect (π.pc code 11) 7 (.sib 0 (some 3) 3 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0, .gpr 3] []) (.reg (.gpr 7))) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 11) (ForAllInputs (DataLoadPre (π.pc code 11) (fun s => AddrMode.addr (.sib 0 (some 3) 3 .none) s ((π.pc code 11) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 11) 7 (.sib 0 (some 3) 3 .none)) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.out (π.pc code 12) (addR64Imm8Effect (π.pc code 12) 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (addR64Imm8Effect (π.pc code 12) 3 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 13) (callEffect (fun _ => (π.sym "free")) (π.pc code 14)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 13) (ForAllInputs (DataPushPre (π.pc code 13))) (callEffect (fun _ => (π.sym "free")) (π.pc code 14)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 14⟩) #v[]
    (.terminate (.call ⟨.fn "free", RegMap.args [(0, 55), (1, 1), (2, 2), (3, 59), (4, 61), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 7) (xorR32R32Effect (π.pc code 7) 2 3 3) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (xorR32R32Effect (π.pc code 7) 2 3 3) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (fun _ => nopEffect (π.pc code 8) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (fun _ => nopEffect (π.pc code 9) 3) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 2, RegMap.args [(1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[4, 5]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[4, 5]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 5 7) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7] []) (.reg (.gpr 5))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 5 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[55, 3]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 61) (.out (π.pc code 3) (subR64Imm8Effect (π.pc code 3) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (subR64Imm8Effect (π.pc code 3) 4 0x8) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 4) (movR32M32LowEffect (π.pc code 4) 0 (.base 7 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataLoadPre (π.pc code 4) (fun s => AddrMode.addr (.base 7 (.d8 0x18)) s ((π.pc code 4) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 4) 0 (.base 7 (.d8 0x18))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 65) (.out (π.pc code 5) (testR32R32Effect (π.pc code 5) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[63, 63]
    (.letOp (n := 66) (.out (π.pc code 5) (testR32R32Effect (π.pc code 5) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[63, 63]
    (.letOp (n := 67) (.out (π.pc code 5) (testR32R32Effect (π.pc code 5) 2 0 0) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 0] []) (.flag .OF)) #v[63, 63]
    (.letOp (n := 68) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (testR32R32Effect (π.pc code 5) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[63, 63]
    (.letOp (n := 69) (.pure (condOp 14)) #v[65, 66, 67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 4, RegMap.args [(0, 63), (1, 1), (2, 2), (3, 3), (4, 61), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 1, RegMap.args [(0, 63), (1, 1), (2, 2), (3, 3), (4, 61), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) (.node (b5 π) .nil .nil)) (.node (b2 π)
    (.node (b4 π) .nil .nil) (.node (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"free_tokenizer", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x404530 : Nat := 0
noncomputable abbrev block_0x404540 : Nat := 1
noncomputable abbrev block_0x404550 : Nat := 2
noncomputable abbrev block_0x404561 : Nat := 3
noncomputable abbrev block_0x404566 : Nat := 4
noncomputable abbrev block_0x40456f : Nat := 5
noncomputable abbrev block_0x404578 : Nat := 6

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 7 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 7 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.free_tokenizer
