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
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__ftello_unlocked

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x53, 0xBA, 0x01, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x47, 0x50, 0x48, 0x89, 0xFB, 0xF6, 0x07, 0x80,
    0x74, 0x0F, 0x48, 0x8B, 0x77, 0x38, 0xBA, 0x02, 0x00, 0x00, 0x00, 0x48, 0x39, 0x77, 0x28, 0x74,
    0x21, 0x31, 0xF6, 0x48, 0x89, 0xDF, 0xFF, 0xD0, 0x48, 0x85, 0xC0, 0x78, 0x13, 0x48, 0x8B, 0x4B,
    0x10, 0x48, 0x85, 0xC9, 0x74, 0x13, 0x48, 0x8B, 0x53, 0x08, 0x48, 0x29, 0xCA, 0x48, 0x01, 0xD0,
    0x5B, 0xC3, 0xBA, 0x01, 0x00, 0x00, 0x00, 0xEB, 0xD8, 0x48, 0x8B, 0x4B, 0x38, 0x48, 0x85, 0xC9,
    0x74, 0xEE, 0x48, 0x8B, 0x53, 0x28, 0x48, 0x29, 0xCA, 0x48, 0x01, 0xD0, 0xEB, 0xE2]
  instrs := [(0x0, 1), (0x1, 5), (0x6, 4), (0xa, 3), (0xd, 3), (0x10, 2), (0x12, 4), (0x16, 5),
    (0x1b, 4), (0x1f, 2), (0x21, 2), (0x23, 3), (0x26, 2), (0x28, 3), (0x2b, 2), (0x2d, 4),
    (0x31, 3), (0x34, 2), (0x36, 4), (0x3a, 3), (0x3d, 3), (0x40, 1), (0x41, 1), (0x42, 5),
    (0x47, 2), (0x49, 4), (0x4d, 3), (0x50, 2), (0x52, 4), (0x56, 3), (0x59, 3), (0x5c, 2)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0xa (.node 0x16 (.node 0x2d (.node 0x5c .nil .nil) .nil)
    (.node 0x42 .nil .nil)) (.node 0x23 (.node 0x3a .nil .nil) (.node 0x50 .nil .nil)))
    (.node 0x10 (.node 0x1f (.node 0x34 .nil .nil) (.node 0x49 .nil .nil)) (.node 0x28
    (.node 0x40 .nil .nil) (.node 0x56 .nil .nil)))) (.node 0x6 (.node 0xd (.node 0x1b
    (.node 0x31 .nil .nil) (.node 0x47 .nil .nil)) (.node 0x26 (.node 0x3d .nil .nil)
    (.node 0x52 .nil .nil))) (.node 0x12 (.node 0x21 (.node 0x36 .nil .nil)
    (.node 0x4d .nil .nil)) (.node 0x2b (.node 0x41 .nil .nil) (.node 0x59 .nil .nil)))))
  firsts := (.node 0x0 (.node 0x6 (.node 0xd (.node 0x17 .nil .nil) .nil) (.node 0x12
    (.node 0x1c .nil .nil) .nil)) (.node 0xa (.node 0xf (.node 0x19 .nil .nil) .nil)
    (.node 0x15 .nil .nil)))

noncomputable def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 1] (.node [2, 2, 2, 1] (.node [2, 1] (.node [2, 0] .nil .nil) .nil)
    (.node [2, 2, 2] (.node [2, 2, 2, 0] .nil .nil) .nil)) (.node [2, 2, 4] (.node [2, 2, 1]
    (.node [2, 2, 1] .nil .nil) .nil) (.node [3, 3] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f3ba (.node 0x6c00807fc0f3bb (.node 0x6dff81ffc0ffff
    (.node 0x6c00807fc0f33b .nil .nil) .nil) (.node 0x6dff81ffc0fffb
    (.node 0x6dff81ffc0fffb .nil .nil) .nil)) (.node 0x6c00807fc0f33f (.node 0x6dff81ffc0fffd
    (.node 0x6dff81ffc0fffd .nil .nil) .nil) (.node 0x6dff81ffc0fff7 .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 28) (movR64M64Effect (π.pc code 28) 2 (.base 3 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 28) (ForAllInputs (DataLoadPre (π.pc code 28) (fun s => AddrMode.addr (.base 3 (.d8 0x28)) s ((π.pc code 28) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 28) 2 (.base 3 (.d8 0x28))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 29) (subR64R64Effect (π.pc code 29) 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1] []) (.reg (.gpr 2))) #v[55, 1]
    (.letOp (n := 58) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (subR64R64Effect (π.pc code 29) 2 1) (Reg.operands [.gpr 2, .gpr 1] [])) #v[55, 1]
    (.letOp (n := 59) (.out (π.pc code 30) (addR64R64Effect (π.pc code 30) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[0, 57]
    (.letOp (n := 60) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (addR64R64Effect (π.pc code 30) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 57]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 59), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (movR64M64Effect (π.pc code 25) 1 (.base 3 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 25) (ForAllInputs (DataLoadPre (π.pc code 25) (fun s => AddrMode.addr (.base 3 (.d8 0x38)) s ((π.pc code 25) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 25) 1 (.base 3 (.d8 0x38))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 26) (testR64R64Effect (π.pc code 26) 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (testR64R64Effect (π.pc code 26) 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 6, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 9, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 23) (movR32Imm32Effect (π.pc code 23) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (movR32Imm32Effect (π.pc code 23) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 21) (popR64Effect (π.pc code 21) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 56) (.out (π.pc code 21) (popR64Effect (π.pc code 21) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 21) (ForAllInputs (DataPopPre (π.pc code 21))) (popR64Effect (π.pc code 21) 1 3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 22) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[56]
    (.letOp (n := 59) (.out (π.pc code 22) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 22) (ForAllInputs (DataRetPre (π.pc code 22))) (retEffect) (Reg.operands [.gpr 4] [])) #v[56]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61) (some ⟨58, by decide⟩))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 18) (movR64M64Effect (π.pc code 18) 2 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 18) (ForAllInputs (DataLoadPre (π.pc code 18) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 18) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 18) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 19) (subR64R64Effect (π.pc code 19) 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1] []) (.reg (.gpr 2))) #v[55, 1]
    (.letOp (n := 58) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (subR64R64Effect (π.pc code 19) 2 1) (Reg.operands [.gpr 2, .gpr 1] [])) #v[55, 1]
    (.letOp (n := 59) (.out (π.pc code 20) (addR64R64Effect (π.pc code 20) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[0, 57]
    (.letOp (n := 60) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (addR64R64Effect (π.pc code 20) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 57]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 59), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 15) (movR64M64Effect (π.pc code 15) 1 (.base 3 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 15) (ForAllInputs (DataLoadPre (π.pc code 15) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 15) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 15) 1 (.base 3 (.d8 0x10))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 16) (testR64R64Effect (π.pc code 16) 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (testR64R64Effect (π.pc code 16) 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 8, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (testR64R64Effect (π.pc code 13) 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (testR64R64Effect (π.pc code 13) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (xorR32R32Effect (π.pc code 10) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (xorR32R32Effect (π.pc code 10) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 11) (movR64R64Effect (π.pc code 11) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR64R64Effect (π.pc code 11) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 12) (callEffect (fun s => (Operand.reg 0 : Operand 64).read s) (π.pc code 13)) (EffectPart.reads (.target) [.gpr 4, .gpr 0] []) (.target)) #v[4, 0]
    (.letOp (n := 60) (.out (π.pc code 12) (callEffect (fun s => (Operand.reg 0 : Operand 64).read s) (π.pc code 13)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 0] []) (.reg (.gpr 4))) #v[4, 0]
    (.letOp (n := 61) (.exec (π.pc code 12) (ForAllInputs (DataCallPre (π.pc code 12) (fun s => (Operand.reg 0 : Operand 64).read s))) (callEffect (fun s => (Operand.reg 0 : Operand 64).read s) (π.pc code 13)) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 0]
    (.letOp (n := 62) (.const ⟨64, π.pc code 13⟩) #v[]
    (.terminate (.switchCall ⟨59, by decide⟩ (VM.functionEdges π ["__stdio_seek"] (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 60), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63)) { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 62) })))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 6) (movR64M64Effect (π.pc code 6) 6 (.base 7 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 6) (ForAllInputs (DataLoadPre (π.pc code 6) (fun s => AddrMode.addr (.base 7 (.d8 0x38)) s ((π.pc code 6) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 6) 6 (.base 7 (.d8 0x38))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 7) (movR32Imm32Effect (π.pc code 7) 5 2 0x2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR32Imm32Effect (π.pc code 7) 5 2 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 8) (cmpMREffect (π.pc code 8) 4 64 6 (.base 7 (.d8 0x28))) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 7] []) (.flag .ZF)) #v[55, 7]
    (.letOp (n := 60) (.exec (π.pc code 8) (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.base 7 (.d8 0x28)) s ((π.pc code 8) + BitVec.ofNat 64 4)) 8)) (cmpMREffect (π.pc code 8) 4 64 6 (.base 7 (.d8 0x28))) (Reg.operands [.gpr 6, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 57) (.out (π.pc code 1) (movR32Imm32Effect (π.pc code 1) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR32Imm32Effect (π.pc code 1) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64M64Effect (π.pc code 2) 0 (.base 7 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataLoadPre (π.pc code 2) (fun s => AddrMode.addr (.base 7 (.d8 0x50)) s ((π.pc code 2) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 2) 0 (.base 7 (.d8 0x50))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.out (π.pc code 3) (movR64R64Effect (π.pc code 3) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR64R64Effect (π.pc code 3) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 63) (.out (π.pc code 4) (testM8Imm8Effect (π.pc code 4) 3 (.base 7 .none) 0x80) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataLoadPre (π.pc code 4) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 4) + BitVec.ofNat 64 3)) 1)) (testM8Imm8Effect (π.pc code 4) 3 (.base 7 .none) 0x80) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 65) (.pure (condOp 4)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 2, RegMap.args [(0, 59), (1, 1), (2, 57), (3, 61), (4, 55), (5, 5), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 1, RegMap.args [(0, 59), (1, 1), (2, 57), (3, 61), (4, 55), (5, 5), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node (b5 π) (.node
    (b9 π) .nil .nil) .nil)) (.node (b2 π) (.node (b4 π) (.node (b8 π) .nil .nil) .nil) (.node
    (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__ftello_unlocked", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x408b3b : Nat := 0
noncomputable abbrev block_0x408b4d : Nat := 1
noncomputable abbrev block_0x408b5c : Nat := 2
noncomputable abbrev block_0x408b63 : Nat := 3
noncomputable abbrev block_0x408b68 : Nat := 4
noncomputable abbrev block_0x408b71 : Nat := 5
noncomputable abbrev block_0x408b7b : Nat := 6
noncomputable abbrev block_0x408b7d : Nat := 7
noncomputable abbrev block_0x408b84 : Nat := 8
noncomputable abbrev block_0x408b8d : Nat := 9

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 10 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 10 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__ftello_unlocked
