/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movd
import X86Proofs.Lift.Generated.Footprints.Movdqu
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.arg_n

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0xF3, 0x0F, 0x6F, 0x07, 0x31, 0xC9, 0x0F, 0x11, 0x44, 0x24, 0xE0, 0x48, 0x8B, 0x47, 0x10, 0x66,
    0x0F, 0x7E, 0xC2, 0x48, 0x8B, 0x7C, 0x24, 0xE8, 0x48, 0x89, 0x44, 0x24, 0xF0, 0x89, 0xD0, 0xEB,
    0x2A, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F,
    0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x83, 0xC0, 0x08, 0x83, 0xEE, 0x01, 0xB9, 0x01, 0x00, 0x00, 0x00, 0x83, 0xFE, 0x01, 0x76, 0x31,
    0x83, 0xF8, 0x2F, 0x76, 0xEB, 0x44, 0x8D, 0x46, 0xFF, 0x40, 0xF6, 0xC6, 0x01, 0x75, 0x11, 0x48,
    0x83, 0xC7, 0x08, 0x44, 0x89, 0xC6, 0x41, 0x83, 0xF8, 0x01, 0x74, 0x10, 0x0F, 0x1F, 0x40, 0x00,
    0x83, 0xEE, 0x02, 0x48, 0x83, 0xC7, 0x10, 0x83, 0xFE, 0x01, 0x75, 0xF4, 0x48, 0x89, 0x7C, 0x24,
    0xE8, 0x84, 0xC9, 0x74, 0x06, 0x89, 0x44, 0x24, 0xE0, 0x89, 0xC2, 0x83, 0xFA, 0x2F, 0x77, 0x12,
    0x89, 0xD0, 0x83, 0xC2, 0x08, 0x48, 0x03, 0x44, 0x24, 0xF0, 0x89, 0x54, 0x24, 0xE0, 0x48, 0x8B,
    0x00, 0xC3, 0x48, 0x8B, 0x44, 0x24, 0xE8, 0x48, 0x8D, 0x50, 0x08, 0x48, 0x89, 0x54, 0x24, 0xE8,
    0xEB, 0xEC]
  instrs := [(0x0, 4), (0x4, 2), (0x6, 5), (0xb, 4), (0xf, 4), (0x13, 5), (0x18, 5), (0x1d, 2),
    (0x1f, 2), (0x40, 3), (0x43, 3), (0x46, 5), (0x4b, 3), (0x4e, 2), (0x50, 3), (0x53, 2),
    (0x55, 4), (0x59, 4), (0x5d, 2), (0x5f, 4), (0x63, 3), (0x66, 4), (0x6a, 2), (0x6c, 4),
    (0x70, 3), (0x73, 4), (0x77, 3), (0x7a, 2), (0x7c, 5), (0x81, 2), (0x83, 2), (0x85, 4),
    (0x89, 2), (0x8b, 3), (0x8e, 2), (0x90, 2), (0x92, 3), (0x95, 5), (0x9a, 4), (0x9e, 3),
    (0xa1, 1), (0xa2, 5), (0xa7, 4), (0xab, 5), (0xb0, 2)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x4 (.node 0xb (.node 0x1d (.node 0x53 (.node 0x85 .nil .nil) .nil)
    (.node 0x6c (.node 0x9e .nil .nil) .nil)) (.node 0x46 (.node 0x5f (.node 0x90 .nil .nil) .nil)
    (.node 0x7a (.node 0xab .nil .nil) .nil))) (.node 0x13 (.node 0x40 (.node 0x59
    (.node 0x8b .nil .nil) .nil) (.node 0x73 (.node 0xa2 .nil .nil) .nil)) (.node 0x4e (.node 0x66
    (.node 0x95 .nil .nil) .nil) (.node 0x81 .nil .nil)))) (.node 0x6 (.node 0xf (.node 0x1f
    (.node 0x55 (.node 0x89 .nil .nil) .nil) (.node 0x70 (.node 0xa1 .nil .nil) .nil)) (.node 0x4b
    (.node 0x63 (.node 0x92 .nil .nil) .nil) (.node 0x7c (.node 0xb0 .nil .nil) .nil)))
    (.node 0x18 (.node 0x43 (.node 0x5d (.node 0x8e .nil .nil) .nil) (.node 0x77
    (.node 0xa7 .nil .nil) .nil)) (.node 0x50 (.node 0x6a (.node 0x9a .nil .nil) .nil)
    (.node 0x83 .nil .nil)))))
  firsts := (.node 0x0 (.node 0x9 (.node 0xe (.node 0x18 .nil .nil) (.node 0x21 .nil .nil))
    (.node 0x13 (.node 0x1d .nil .nil) (.node 0x27 .nil .nil))) (.node 0xc (.node 0x10
    (.node 0x1c .nil .nil) (.node 0x23 .nil .nil)) (.node 0x17 (.node 0x1f .nil .nil)
    (.node 0x29 .nil .nil))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 1, 2, 2, 2, 1, 2, 0] (.node [2, 2, 2] (.node [3, 1] (.node [2, 2, 2, 1] .nil .nil)
    (.node [3, 1] .nil .nil)) (.node [2, 2, 2, 1] (.node [2, 1] .nil .nil)
    (.node [2, 3] .nil .nil))) (.node [3, 1] (.node [2, 2, 1] (.node [1] .nil .nil)
    (.node [2, 2, 2, 1] .nil .nil)) (.node [1] (.node [1, 2] .nil .nil)
    (.node [2, 2, 1, 0] .nil .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ff40fff8 (.node 0x6dff81ffc0fffd (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffff .nil .nil) (.node 0x6dff81ffc0fffe .nil .nil)) (.node 0x6dff81ffc0ffbf
    (.node 0x6dff81ffc0ffff .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil)))
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0feff (.node 0x6dff81ffc0ffff .nil .nil)
    (.node 0x6dff81ffc0fffe .nil .nil)) (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fffb .nil .nil)
    (.node 0x6dff81ffc0fffa .nil .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 41) (movR64M64Effect (π.pc code 41) 0 (.sib 4 none 0 (.d8 0xe8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 41) (ForAllInputs (DataLoadPre (π.pc code 41) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xe8)) s ((π.pc code 41) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 41) 0 (.sib 4 none 0 (.d8 0xe8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 42) (leaR64Effect (π.pc code 42) 2 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (leaR64Effect (π.pc code 42) 2 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 43) (ForAllInputs (DataStorePre (π.pc code 43) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xe8)) s ((π.pc code 43) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 43) 2 (.sib 4 none 0 (.d8 0xe8))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[57, 4]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (movR64M64Effect (π.pc code 39) 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 39) (ForAllInputs (DataLoadPre (π.pc code 39) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 39) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 39) 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 40) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 40) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 40) (ForAllInputs (DataRetPre (π.pc code 40))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 35) (movR32R32Effect (π.pc code 35) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (movR32R32Effect (π.pc code 35) 2 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 36) (addR32Imm8Effect (π.pc code 36) 3 2 0x8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (addR32Imm8Effect (π.pc code 36) 3 2 0x8) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 37) (addR64M64Effect (π.pc code 37) 0 (.sib 4 none 0 (.d8 0xf0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 4] []) (.reg (.gpr 0))) #v[55, 4]
    (.letOp (n := 60) (.exec (π.pc code 37) (ForAllInputs (DataLoadPre (π.pc code 37) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xf0)) s ((π.pc code 37) + BitVec.ofNat 64 5)) 8)) (addR64M64Effect (π.pc code 37) 0 (.sib 4 none 0 (.d8 0xf0))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 61) (.exec (π.pc code 38) (ForAllInputs (DataStorePre (π.pc code 38) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xe0)) s ((π.pc code 38) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 38) 2 (.sib 4 none 0 (.d8 0xe0))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[57, 4]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 59), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 33) (cmpR32Imm8Effect (π.pc code 33) 3 2 0x2f) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[2]
    (.letOp (n := 56) (.out (π.pc code 33) (cmpR32Imm8Effect (π.pc code 33) 3 2 0x2f) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (cmpR32Imm8Effect (π.pc code 33) 3 2 0x2f) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 14, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 12, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 31) (ForAllInputs (DataStorePre (π.pc code 31) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xe0)) s ((π.pc code 31) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 31) 0 (.sib 4 none 0 (.d8 0xe0))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 56) (.out (π.pc code 32) (movR32R32Effect (π.pc code 32) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (movR32R32Effect (π.pc code 32) 2 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 56), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 29) (testR8R8Effect (π.pc code 29) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[1, 1]
    (.letOp (n := 56) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (testR8R8Effect (π.pc code 29) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 28) (ForAllInputs (DataStorePre (π.pc code 28) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xe8)) s ((π.pc code 28) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 28) 7 (.sib 4 none 0 (.d8 0xe8))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 4]
    (.terminate (.br ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 24) (subR32Imm8Effect (π.pc code 24) 3 6 0x2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (subR32Imm8Effect (π.pc code 24) 3 6 0x2) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 25) (addR64Imm8Effect (π.pc code 25) 7 0x10) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (addR64Imm8Effect (π.pc code 25) 7 0x10) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 26) (cmpR32Imm8Effect (π.pc code 26) 3 6 0x1) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (cmpR32Imm8Effect (π.pc code 26) 3 6 0x1) (Reg.operands [.gpr 6] [])) #v[55]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (fun _ => nopEffect (π.pc code 23) 4) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (addR64Imm8Effect (π.pc code 19) 7 0x8) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (addR64Imm8Effect (π.pc code 19) 7 0x8) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 20) (movR32R32Effect (π.pc code 20) 3 6 8) (EffectPart.reads (.reg (.gpr 6)) [.gpr 8] []) (.reg (.gpr 6))) #v[8]
    (.letOp (n := 58) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR32R32Effect (π.pc code 20) 3 6 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 59) (.out (π.pc code 21) (cmpR32Imm8Effect (π.pc code 21) 4 8 0x1) (EffectPart.reads (.flag .ZF) [.gpr 8] []) (.flag .ZF)) #v[8]
    (.letOp (n := 60) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (cmpR32Imm8Effect (π.pc code 21) 4 8 0x1) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 16) (leaR32Effect (π.pc code 16) 4 8 (.base 6 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 6] []) (.reg (.gpr 8))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (leaR32Effect (π.pc code 16) 4 8 (.base 6 (.d8 0xff))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 17) (testR8Imm8Effect (π.pc code 17) 6 0x1) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (testR8Imm8Effect (π.pc code 17) 6 0x1) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 14) (cmpR32Imm8Effect (π.pc code 14) 3 0 0x2f) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 14) (cmpR32Imm8Effect (π.pc code 14) 3 0 0x2f) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (cmpR32Imm8Effect (π.pc code 14) 3 0 0x2f) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (cmpR32Imm8Effect (π.pc code 12) 3 6 0x1) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[6]
    (.letOp (n := 56) (.out (π.pc code 12) (cmpR32Imm8Effect (π.pc code 12) 3 6 0x1) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 57) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (cmpR32Imm8Effect (π.pc code 12) 3 6 0x1) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (addR32Imm8Effect (π.pc code 9) 3 0 0x8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (addR32Imm8Effect (π.pc code 9) 3 0 0x8) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 10) (subR32Imm8Effect (π.pc code 10) 3 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (subR32Imm8Effect (π.pc code 10) 3 6 0x1) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 11) (movR32Imm32Effect (π.pc code 11) 5 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR32Imm32Effect (π.pc code 11) 5 1 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 55), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movdquXmmM128Effect (π.pc code 0) 4 0 (.base 7 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 7] []) (.reg (.xmm 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataLoadPre (π.pc code 0) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 0) + BitVec.ofNat 64 4)) 16)) (movdquXmmM128Effect (π.pc code 0) 4 0 (.base 7 .none)) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 1) (xorR32R32Effect (π.pc code 1) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (xorR32R32Effect (π.pc code 1) 2 1 1) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.exec (π.pc code 2) (ForAllInputs (DataStorePre (π.pc code 2) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xe0)) s ((π.pc code 2) + BitVec.ofNat 64 5)) 16)) (movupsM128XmmEffect (π.pc code 2) 5 0 (.sib 4 none 0 (.d8 0xe0))) (Reg.operands [.xmm 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 60) (.out (π.pc code 3) (movR64M64Effect (π.pc code 3) 0 (.base 7 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 61) (.exec (π.pc code 3) (ForAllInputs (DataLoadPre (π.pc code 3) (fun s => AddrMode.addr (.base 7 (.d8 0x10)) s ((π.pc code 3) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 3) 0 (.base 7 (.d8 0x10))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 62) (.out (π.pc code 4) (movdR32XmmEffect (π.pc code 4) 4 2 0) (EffectPart.reads (.reg (.gpr 2)) [.xmm 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movdR32XmmEffect (π.pc code 4) 4 2 0) (Reg.operands [.xmm 0] [])) #v[55]
    (.letOp (n := 64) (.out (π.pc code 5) (movR64M64Effect (π.pc code 5) 7 (.sib 4 none 0 (.d8 0xe8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 5) (ForAllInputs (DataLoadPre (π.pc code 5) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xe8)) s ((π.pc code 5) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 5) 7 (.sib 4 none 0 (.d8 0xe8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 6) (ForAllInputs (DataStorePre (π.pc code 6) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xf0)) s ((π.pc code 6) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 6) 0 (.sib 4 none 0 (.d8 0xf0))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[60, 4]
    (.letOp (n := 67) (.out (π.pc code 7) (movR32R32Effect (π.pc code 7) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[62]
    (.letOp (n := 68) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR32R32Effect (π.pc code 7) 2 0 2) (Reg.operands [.gpr 2] [])) #v[62]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 67), (1, 57), (2, 62), (3, 3), (4, 4), (5, 5), (6, 6), (7, 64), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) (.node (b11 π) .nil .nil))
    (.node (b5 π) (.node (b9 π) .nil .nil) (.node (b13 π) .nil .nil))) (.node (b2 π) (.node (b4 π)
    (.node (b8 π) .nil .nil) (.node (b12 π) .nil .nil)) (.node (b6 π) (.node (b10 π) .nil .nil)
    (.node (b14 π) .nil .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"arg_n", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40f280 : Nat := 0
noncomputable abbrev block_0x40f2c0 : Nat := 1
noncomputable abbrev block_0x40f2cb : Nat := 2
noncomputable abbrev block_0x40f2d0 : Nat := 3
noncomputable abbrev block_0x40f2d5 : Nat := 4
noncomputable abbrev block_0x40f2df : Nat := 5
noncomputable abbrev block_0x40f2ec : Nat := 6
noncomputable abbrev block_0x40f2f0 : Nat := 7
noncomputable abbrev block_0x40f2fc : Nat := 8
noncomputable abbrev block_0x40f301 : Nat := 9
noncomputable abbrev block_0x40f305 : Nat := 10
noncomputable abbrev block_0x40f30b : Nat := 11
noncomputable abbrev block_0x40f310 : Nat := 12
noncomputable abbrev block_0x40f31e : Nat := 13
noncomputable abbrev block_0x40f322 : Nat := 14

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 15 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 15 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.arg_n
