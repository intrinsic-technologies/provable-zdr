/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Bt
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Not
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.get_meta

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x40, 0xF6, 0xC7, 0x0F, 0x74, 0x01, 0xF4, 0x0F, 0xB6, 0x57, 0xFD, 0x0F, 0xB7, 0x77, 0xFE, 0x41,
    0x89, 0xD0, 0x83, 0xE2, 0x1F, 0x41, 0x83, 0xE0, 0x1F, 0x80, 0x7F, 0xFC, 0x00, 0x74, 0x11, 0x85,
    0xF6, 0x74, 0x01, 0xF4, 0x8B, 0x77, 0xF8, 0x81, 0xFE, 0xFF, 0xFF, 0x00, 0x00, 0x7F, 0x01, 0xF4,
    0x89, 0xF0, 0xC1, 0xE0, 0x04, 0x48, 0x98, 0x48, 0x29, 0xC7, 0x48, 0x8B, 0x47, 0xF0, 0x48, 0x8D,
    0x4F, 0xF0, 0x48, 0x39, 0x48, 0x10, 0x74, 0x01, 0xF4, 0x0F, 0xB6, 0x48, 0x20, 0x83, 0xE1, 0x1F,
    0x39, 0xD1, 0x7D, 0x01, 0xF4, 0x8B, 0x48, 0x18, 0x44, 0x0F, 0xA3, 0xC1, 0x73, 0x01, 0xF4, 0x8B,
    0x48, 0x1C, 0x44, 0x0F, 0xA3, 0xC1, 0x73, 0x01, 0xF4, 0x48, 0x89, 0xC1, 0x48, 0x8B, 0x3D, 0x00,
    0x00, 0x00, 0x00, 0x48, 0x81, 0xE1, 0x00, 0xF0, 0xFF, 0xFF, 0x48, 0x39, 0x39, 0x74, 0x01, 0xF4,
    0x0F, 0xB7, 0x78, 0x20, 0x89, 0xF9, 0x66, 0xC1, 0xE9, 0x06, 0x83, 0xE1, 0x3F, 0x80, 0xF9, 0x2F,
    0x77, 0x36, 0x48, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x83, 0xE1, 0x3F, 0x0F, 0xB7, 0x0C, 0x4F,
    0x41, 0x89, 0xC8, 0x44, 0x0F, 0xAF, 0xC2, 0x41, 0x39, 0xF0, 0x7E, 0x10, 0xF4, 0x0F, 0xB7, 0x48,
    0x20, 0x66, 0xC1, 0xE9, 0x06, 0x83, 0xE1, 0x3F, 0x0F, 0xB7, 0x0C, 0x4F, 0x83, 0xC2, 0x01, 0x0F,
    0xAF, 0xD1, 0x39, 0xF2, 0x7F, 0x0C, 0xEB, 0x09, 0xF7, 0xD7, 0x66, 0xF7, 0xC7, 0xC0, 0x0F, 0x74,
    0x01, 0xF4, 0x48, 0x81, 0x78, 0x20, 0xFF, 0x0F, 0x00, 0x00, 0x76, 0x1C, 0x48, 0x8B, 0x48, 0x20,
    0x48, 0x63, 0xD6, 0x48, 0x81, 0xE1, 0x00, 0xF0, 0xFF, 0xFF, 0x48, 0xC1, 0xE9, 0x04, 0x48, 0x83,
    0xE9, 0x01, 0x48, 0x39, 0xD1, 0x73, 0x01, 0xF4, 0xC3]
  instrs := [(0x0, 4), (0x4, 2), (0x6, 1), (0x7, 4), (0xb, 4), (0xf, 3), (0x12, 3), (0x15, 4),
    (0x19, 4), (0x1d, 2), (0x1f, 2), (0x21, 2), (0x23, 1), (0x24, 3), (0x27, 6), (0x2d, 2),
    (0x2f, 1), (0x30, 2), (0x32, 3), (0x35, 2), (0x37, 3), (0x3a, 4), (0x3e, 4), (0x42, 4),
    (0x46, 2), (0x48, 1), (0x49, 4), (0x4d, 3), (0x50, 2), (0x52, 2), (0x54, 1), (0x55, 3),
    (0x58, 4), (0x5c, 2), (0x5e, 1), (0x5f, 3), (0x62, 4), (0x66, 2), (0x68, 1), (0x69, 3),
    (0x6c, 7), (0x73, 7), (0x7a, 3), (0x7d, 2), (0x7f, 1), (0x80, 4), (0x84, 2), (0x86, 4),
    (0x8a, 3), (0x8d, 3), (0x90, 2), (0x92, 7), (0x99, 3), (0x9c, 4), (0xa0, 3), (0xa3, 4),
    (0xa7, 3), (0xaa, 2), (0xac, 1), (0xbc, 3), (0xbf, 3), (0xc2, 2), (0xc4, 2), (0xc6, 2),
    (0xc8, 2), (0xca, 5), (0xcf, 2), (0xd1, 1), (0xd2, 8), (0xda, 2), (0xdc, 4), (0xe0, 3),
    (0xe3, 7), (0xea, 4), (0xee, 4), (0xf2, 3), (0xf5, 2), (0xf7, 1), (0xf8, 1)]
  relocs := [⟨0x6f, .pc32, "__malloc_context", (-4)⟩, ⟨0x95, .pc32, "__malloc_size_classes", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x4 (.node 0x7 (.node 0x15 (.node 0x2d (.node 0x55
    (.node 0xc6 .nil .nil) .nil) (.node 0x86 .nil .nil)) (.node 0x42 (.node 0x69
    (.node 0xe0 .nil .nil) .nil) (.node 0xa3 .nil .nil))) (.node 0x21 (.node 0x35 (.node 0x5f
    (.node 0xd1 .nil .nil) .nil) (.node 0x92 .nil .nil)) (.node 0x4d (.node 0x7d
    (.node 0xf2 .nil .nil) .nil) (.node 0xbc .nil .nil)))) (.node 0xf (.node 0x1d (.node 0x30
    (.node 0x5c (.node 0xca .nil .nil) .nil) (.node 0x8d .nil .nil)) (.node 0x48 (.node 0x73
    (.node 0xea .nil .nil) .nil) (.node 0xaa .nil .nil))) (.node 0x24 (.node 0x3a (.node 0x66
    (.node 0xda .nil .nil) .nil) (.node 0x9c .nil .nil)) (.node 0x52 (.node 0x80
    (.node 0xf7 .nil .nil) .nil) (.node 0xc2 .nil .nil))))) (.node 0x6 (.node 0xb (.node 0x19
    (.node 0x2f (.node 0x58 (.node 0xc8 .nil .nil) .nil) (.node 0x8a .nil .nil)) (.node 0x46
    (.node 0x6c (.node 0xe3 .nil .nil) .nil) (.node 0xa7 .nil .nil))) (.node 0x23 (.node 0x37
    (.node 0x62 (.node 0xd2 .nil .nil) .nil) (.node 0x99 .nil .nil)) (.node 0x50 (.node 0x7f
    (.node 0xf5 .nil .nil) .nil) (.node 0xbf .nil .nil)))) (.node 0x12 (.node 0x1f (.node 0x32
    (.node 0x5e (.node 0xcf .nil .nil) .nil) (.node 0x90 .nil .nil)) (.node 0x49 (.node 0x7a
    (.node 0xee .nil .nil) .nil) (.node 0xac .nil .nil))) (.node 0x27 (.node 0x3e (.node 0x68
    (.node 0xdc .nil .nil) .nil) (.node 0xa0 .nil .nil)) (.node 0x54 (.node 0x84
    (.node 0xf8 .nil .nil) .nil) (.node 0xc4 .nil .nil))))))
  firsts := (.node 0x0 (.node 0x2 (.node 0xa (.node 0x11 (.node 0x27 .nil .nil)
    (.node 0x43 .nil .nil)) (.node 0x1f (.node 0x3a .nil .nil) (.node 0x4e .nil .nil))) (.node 0xd
    (.node 0x1a (.node 0x2d .nil .nil) (.node 0x46 .nil .nil)) (.node 0x23
    (.node 0x3f .nil .nil) .nil))) (.node 0x3 (.node 0xc (.node 0x19 (.node 0x2c .nil .nil)
    (.node 0x44 .nil .nil)) (.node 0x22 (.node 0x3b .nil .nil) .nil)) (.node 0x10 (.node 0x1e
    (.node 0x33 .nil .nil) (.node 0x4d .nil .nil)) (.node 0x26 (.node 0x40 .nil .nil) .nil))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 1] (.node [0] (.node [2, 1] (.node [2, 2, 2, 2, 2, 2, 2, 1]
    (.node [2, 2, 2, 2, 1] .nil .nil) (.node [0] .nil .nil)) (.node [2, 2, 1]
    (.node [0] .nil .nil) (.node [3] .nil .nil))) (.node [2, 4, 1] (.node [2, 2, 3, 1]
    (.node [2, 2, 2, 2, 3, 1] .nil .nil) (.node [2, 2, 2, 2, 2, 2, 1] .nil .nil)) (.node [2, 2, 1]
    (.node [0] .nil .nil) .nil))) (.node [2, 2, 2, 2, 2, 2, 1] (.node [0] (.node [0]
    (.node [0] .nil .nil) (.node [3, 1] .nil .nil)) (.node [0]
    (.node [2, 2, 4, 1] .nil .nil) .nil)) (.node [0] (.node [0]
    (.node [2, 2, 2, 2, 2, 4, 1] .nil .nil) (.node [0] .nil .nil)) (.node [0]
    (.node [2, 2, 1] .nil .nil) .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0feb8 (.node 0x0 (.node 0x6dff81ffc0fffc (.node 0x6dff81ffc0fffc
    (.node 0x6dff81ffc0ff7d .nil .nil) (.node 0x0 .nil .nil)) (.node 0x6dff81ffc0ff7d
    (.node 0x0 .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil))) (.node 0x6dff81ffc0ffbc
    (.node 0x6dff81ffc0ff7d (.node 0x6dff81ffc0ff7d .nil .nil) (.node 0x6dff81ffc0fff9 .nil .nil))
    (.node 0x6dff81ffc0ff7d (.node 0x0 .nil .nil) .nil))) (.node 0x6dff81ffc0feb8 (.node 0x0
    (.node 0x0 (.node 0x0 .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x0
    (.node 0x6dff81ffc0ffff .nil .nil) .nil)) (.node 0x0 (.node 0x0
    (.node 0x6dff81ffc0fe7f .nil .nil) (.node 0x0 .nil .nil)) (.node 0x0
    (.node 0x6dff81ffc0ffff .nil .nil) .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 78) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 78) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 78) (ForAllInputs (DataRetPre (π.pc code 78))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b26 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 26)) 55⟩ { target := .local 26, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 70) (movR64M64Effect (π.pc code 70) 1 (.base 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 70) (ForAllInputs (DataLoadPre (π.pc code 70) (fun s => AddrMode.addr (.base 0 (.d8 0x20)) s ((π.pc code 70) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 70) 1 (.base 0 (.d8 0x20))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 71) (movsxdR64R32Effect (π.pc code 71) 3 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 71) (fun s => s.RIP = (π.pc code 71)) (movsxdR64R32Effect (π.pc code 71) 3 2 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 72) (andR64Imm32Effect (π.pc code 72) 1 0xfffff000) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (andR64Imm32Effect (π.pc code 72) 1 0xfffff000) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 73) (shrR64Effect (π.pc code 73) 4 1 4) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (shrR64Effect (π.pc code 73) 4 1 4) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 74) (subR64Imm8Effect (π.pc code 74) 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (subR64Imm8Effect (π.pc code 74) 1 0x1) (Reg.operands [.gpr 1] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 75) (cmpR64R64Effect (π.pc code 75) 1 2) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 2] []) (.flag .CF)) #v[63, 57]
    (.letOp (n := 66) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (cmpR64R64Effect (π.pc code 75) 1 2) (Reg.operands [.gpr 1, .gpr 2] [])) #v[63, 57]
    (.letOp (n := 67) (.pure (condOp 3)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 27, RegMap.args [(0, 0), (1, 63), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 26, RegMap.args [(0, 0), (1, 63), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 68) (cmpMImm32Effect (π.pc code 68) 8 64 (.base 0 (.d8 0x20)) 0xfff) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 68) (cmpMImm32Effect (π.pc code 68) 8 64 (.base 0 (.d8 0x20)) 0xfff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 68) (ForAllInputs (DataLoadPre (π.pc code 68) (fun s => AddrMode.addr (.base 0 (.d8 0x20)) s ((π.pc code 68) + BitVec.ofNat 64 8)) 8)) (cmpMImm32Effect (π.pc code 68) 8 64 (.base 0 (.d8 0x20)) 0xfff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 27, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 25, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b23 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 23)) 55⟩ { target := .local 23, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (notR32Effect (π.pc code 64) 2 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (notR32Effect (π.pc code 64) 2 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 65) (testR16Imm16Effect (π.pc code 65) 5 7 0xfc0) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (testR16Imm16Effect (π.pc code 65) 5 7 0xfc0) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b21 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 23, RegMap.args (entryMap (live 21)) 55⟩)

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 59) (addR32Imm8Effect (π.pc code 59) 3 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (addR32Imm8Effect (π.pc code 59) 3 2 0x1) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 60) (imulR32R32Effect (π.pc code 60) 3 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1] []) (.reg (.gpr 2))) #v[55, 1]
    (.letOp (n := 58) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (imulR32R32Effect (π.pc code 60) 3 2 1) (Reg.operands [.gpr 2, .gpr 1] [])) #v[55, 1]
    (.letOp (n := 59) (.out (π.pc code 61) (cmpR32R32Effect (π.pc code 61) 2 2 6) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 6] []) (.flag .ZF)) #v[57, 6]
    (.letOp (n := 60) (.out (π.pc code 61) (cmpR32R32Effect (π.pc code 61) 2 2 6) (EffectPart.reads (.flag .SF) [.gpr 2, .gpr 6] []) (.flag .SF)) #v[57, 6]
    (.letOp (n := 61) (.out (π.pc code 61) (cmpR32R32Effect (π.pc code 61) 2 2 6) (EffectPart.reads (.flag .OF) [.gpr 2, .gpr 6] []) (.flag .OF)) #v[57, 6]
    (.letOp (n := 62) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (cmpR32R32Effect (π.pc code 61) 2 2 6) (Reg.operands [.gpr 2, .gpr 6] [])) #v[57, 6]
    (.letOp (n := 63) (.pure (condOp 15)) #v[59, 60, 61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b19 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 19)) 55⟩ { target := .local 19, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 51) (leaR64Effect (π.pc code 51) 7 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (leaR64Effect (π.pc code 51) 7 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 52) (andR32Imm8Effect (π.pc code 52) 3 1 0x3f) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (andR32Imm8Effect (π.pc code 52) 3 1 0x3f) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.out (π.pc code 53) (movzxR32M16Effect (π.pc code 53) 4 1 (.sib 7 (some 1) 1 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7, .gpr 1] []) (.reg (.gpr 1))) #v[55, 57]
    (.letOp (n := 60) (.exec (π.pc code 53) (ForAllInputs (DataLoadPre (π.pc code 53) (fun s => AddrMode.addr (.sib 7 (some 1) 1 .none) s ((π.pc code 53) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 53) 4 1 (.sib 7 (some 1) 1 .none)) (Reg.operands [.gpr 7, .gpr 1] [])) #v[55, 57]
    (.letOp (n := 61) (.out (π.pc code 54) (movR32R32Effect (π.pc code 54) 3 8 1) (EffectPart.reads (.reg (.gpr 8)) [.gpr 1] []) (.reg (.gpr 8))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (movR32R32Effect (π.pc code 54) 3 8 1) (Reg.operands [.gpr 1] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 55) (imulR32R32Effect (π.pc code 55) 4 8 2) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .gpr 2] []) (.reg (.gpr 8))) #v[61, 2]
    (.letOp (n := 64) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (imulR32R32Effect (π.pc code 55) 4 8 2) (Reg.operands [.gpr 8, .gpr 2] [])) #v[61, 2]
    (.letOp (n := 65) (.out (π.pc code 56) (cmpR32R32Effect (π.pc code 56) 3 8 6) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 6] []) (.flag .ZF)) #v[63, 6]
    (.letOp (n := 66) (.out (π.pc code 56) (cmpR32R32Effect (π.pc code 56) 3 8 6) (EffectPart.reads (.flag .SF) [.gpr 8, .gpr 6] []) (.flag .SF)) #v[63, 6]
    (.letOp (n := 67) (.out (π.pc code 56) (cmpR32R32Effect (π.pc code 56) 3 8 6) (EffectPart.reads (.flag .OF) [.gpr 8, .gpr 6] []) (.flag .OF)) #v[63, 6]
    (.letOp (n := 68) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (cmpR32R32Effect (π.pc code 56) 3 8 6) (Reg.operands [.gpr 8, .gpr 6] [])) #v[63, 6]
    (.letOp (n := 69) (.pure (condOp 14)) #v[65, 66, 67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 20, RegMap.args [(0, 0), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 19, RegMap.args [(0, 0), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 45) (movzxR32M16Effect (π.pc code 45) 4 7 (.base 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 45) (ForAllInputs (DataLoadPre (π.pc code 45) (fun s => AddrMode.addr (.base 0 (.d8 0x20)) s ((π.pc code 45) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 45) 4 7 (.base 0 (.d8 0x20))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 46) (movR32R32Effect (π.pc code 46) 2 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (movR32R32Effect (π.pc code 46) 2 1 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 47) (shrR16Effect (π.pc code 47) 4 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (shrR16Effect (π.pc code 47) 4 1 6) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 48) (andR32Imm8Effect (π.pc code 48) 3 1 0x3f) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (andR32Imm8Effect (π.pc code 48) 3 1 0x3f) (Reg.operands [.gpr 1] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 49) (cmpR8Imm8Effect (π.pc code 49) 3 1 0x2f) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[61]
    (.letOp (n := 64) (.out (π.pc code 49) (cmpR8Imm8Effect (π.pc code 49) 3 1 0x2f) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (cmpR8Imm8Effect (π.pc code 49) 3 1 0x2f) (Reg.operands [.gpr 1] [])) #v[61]
    (.letOp (n := 66) (.pure (condOp 7)) #v[63, 64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 22, RegMap.args [(0, 0), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 18, RegMap.args [(0, 0), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b16 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 16)) 55⟩ { target := .local 16, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (movR64R64Effect (π.pc code 39) 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (movR64R64Effect (π.pc code 39) 1 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 40) (movR64M64Effect (π.pc code 40) 7 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 40) (ForAllInputs (DataLoadPre (π.pc code 40) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 40) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 40) 7 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 41) (andR64Imm32Effect (π.pc code 41) 1 0xfffff000) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (andR64Imm32Effect (π.pc code 41) 1 0xfffff000) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 42) (cmpMREffect (π.pc code 42) 3 64 7 (.base 1 .none)) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 1] []) (.flag .ZF)) #v[57, 59]
    (.letOp (n := 62) (.exec (π.pc code 42) (ForAllInputs (DataLoadPre (π.pc code 42) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 42) + BitVec.ofNat 64 3)) 8)) (cmpMREffect (π.pc code 42) 3 64 7 (.base 1 .none)) (Reg.operands [.gpr 7, .gpr 1] [])) #v[57, 59]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 17, RegMap.args [(0, 0), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 16, RegMap.args [(0, 0), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b14 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 14)) 55⟩ { target := .local 14, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 35) (movR32M32LowEffect (π.pc code 35) 1 (.base 0 (.d8 0x1c))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 35) (ForAllInputs (DataLoadPre (π.pc code 35) (fun s => AddrMode.addr (.base 0 (.d8 0x1c)) s ((π.pc code 35) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 35) 1 (.base 0 (.d8 0x1c))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 36) (btR32R32Effect (π.pc code 36) 4 1 8) (Reg.operands [.gpr 1, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.flag .CF)) #v[55, 8]
    (.letOp (n := 58) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (btR32R32Effect (π.pc code 36) 4 1 8) (Reg.operands [.gpr 1, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55, 8]
    (.letOp (n := 59) (.pure (condOp 3)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 15, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 14, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b12 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 12)) 55⟩ { target := .local 12, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (movR32M32LowEffect (π.pc code 31) 1 (.base 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 31) (ForAllInputs (DataLoadPre (π.pc code 31) (fun s => AddrMode.addr (.base 0 (.d8 0x18)) s ((π.pc code 31) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 31) 1 (.base 0 (.d8 0x18))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 32) (btR32R32Effect (π.pc code 32) 4 1 8) (Reg.operands [.gpr 1, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.flag .CF)) #v[55, 8]
    (.letOp (n := 58) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (btR32R32Effect (π.pc code 32) 4 1 8) (Reg.operands [.gpr 1, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55, 8]
    (.letOp (n := 59) (.pure (condOp 3)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 13, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b10 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 10)) 55⟩ { target := .local 10, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 26) (movzxR32M8Effect (π.pc code 26) 4 1 (.base 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 26) (ForAllInputs (DataLoadPre (π.pc code 26) (fun s => AddrMode.addr (.base 0 (.d8 0x20)) s ((π.pc code 26) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 26) 4 1 (.base 0 (.d8 0x20))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 27) (andR32Imm8Effect (π.pc code 27) 3 1 0x1f) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (andR32Imm8Effect (π.pc code 27) 3 1 0x1f) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 28) (cmpR32R32Effect (π.pc code 28) 2 1 2) (EffectPart.reads (.flag .SF) [.gpr 1, .gpr 2] []) (.flag .SF)) #v[57, 2]
    (.letOp (n := 60) (.out (π.pc code 28) (cmpR32R32Effect (π.pc code 28) 2 1 2) (EffectPart.reads (.flag .OF) [.gpr 1, .gpr 2] []) (.flag .OF)) #v[57, 2]
    (.letOp (n := 61) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (cmpR32R32Effect (π.pc code 28) 2 1 2) (Reg.operands [.gpr 1, .gpr 2] [])) #v[57, 2]
    (.letOp (n := 62) (.pure (condOp 13)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 11, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 59), (21, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 59), (21, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b8 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 8)) 55⟩ { target := .local 8, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (movR32R32Effect (π.pc code 17) 2 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (movR32R32Effect (π.pc code 17) 2 0 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 18) (shlR32Effect (π.pc code 18) 3 0 4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (shlR32Effect (π.pc code 18) 3 0 4) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 19) (cdqeEffect (π.pc code 19) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (cdqeEffect (π.pc code 19) 2) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 20) (subR64R64Effect (π.pc code 20) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 0] []) (.reg (.gpr 7))) #v[7, 59]
    (.letOp (n := 62) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (subR64R64Effect (π.pc code 20) 7 0) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 59]
    (.letOp (n := 63) (.out (π.pc code 21) (movR64M64Effect (π.pc code 21) 0 (.base 7 (.d8 0xf0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 21) (ForAllInputs (DataLoadPre (π.pc code 21) (fun s => AddrMode.addr (.base 7 (.d8 0xf0)) s ((π.pc code 21) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 21) 0 (.base 7 (.d8 0xf0))) (Reg.operands [.gpr 7] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 22) (leaR64Effect (π.pc code 22) 1 (.base 7 (.d8 0xf0))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (leaR64Effect (π.pc code 22) 1 (.base 7 (.d8 0xf0))) (Reg.operands [.gpr 7] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 23) (cmpMREffect (π.pc code 23) 4 64 1 (.base 0 (.d8 0x10))) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 0] []) (.flag .ZF)) #v[65, 63]
    (.letOp (n := 68) (.exec (π.pc code 23) (ForAllInputs (DataLoadPre (π.pc code 23) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 23) + BitVec.ofNat 64 4)) 8)) (cmpMREffect (π.pc code 23) 4 64 1 (.base 0 (.d8 0x10))) (Reg.operands [.gpr 1, .gpr 0] [])) #v[65, 63]
    (.letOp (n := 69) (.pure (condOp 4)) #v[67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 9, RegMap.args [(0, 63), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 8, RegMap.args [(0, 63), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b6 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 6)) 55⟩ { target := .local 6, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (movR32M32LowEffect (π.pc code 13) 6 (.base 7 (.d8 0xf8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 13) (ForAllInputs (DataLoadPre (π.pc code 13) (fun s => AddrMode.addr (.base 7 (.d8 0xf8)) s ((π.pc code 13) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 13) 6 (.base 7 (.d8 0xf8))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 14) (cmpR32Imm32Effect (π.pc code 14) 6 6 0xffff) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 14) (cmpR32Imm32Effect (π.pc code 14) 6 6 0xffff) (EffectPart.reads (.flag .SF) [.gpr 6] []) (.flag .SF)) #v[55]
    (.letOp (n := 59) (.out (π.pc code 14) (cmpR32Imm32Effect (π.pc code 14) 6 6 0xffff) (EffectPart.reads (.flag .OF) [.gpr 6] []) (.flag .OF)) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (cmpR32Imm32Effect (π.pc code 14) 6 6 0xffff) (Reg.operands [.gpr 6] [])) #v[55]
    (.letOp (n := 61) (.pure (condOp 15)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 7, RegMap.args [(2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 6, RegMap.args [(2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b4 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 4)) 55⟩ { target := .local 4, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (testR32R32Effect (π.pc code 10) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 56) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (testR32R32Effect (π.pc code 10) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 5, RegMap.args [(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 4, RegMap.args [(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 3) (movzxR32M8Effect (π.pc code 3) 4 2 (.base 7 (.d8 0xfd))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 3) (ForAllInputs (DataLoadPre (π.pc code 3) (fun s => AddrMode.addr (.base 7 (.d8 0xfd)) s ((π.pc code 3) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 3) 4 2 (.base 7 (.d8 0xfd))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 4) (movzxR32M16Effect (π.pc code 4) 4 6 (.base 7 (.d8 0xfe))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 4) (ForAllInputs (DataLoadPre (π.pc code 4) (fun s => AddrMode.addr (.base 7 (.d8 0xfe)) s ((π.pc code 4) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 4) 4 6 (.base 7 (.d8 0xfe))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 5) (movR32R32Effect (π.pc code 5) 3 8 2) (EffectPart.reads (.reg (.gpr 8)) [.gpr 2] []) (.reg (.gpr 8))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR32R32Effect (π.pc code 5) 3 8 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 6) (andR32Imm8Effect (π.pc code 6) 3 2 0x1f) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (andR32Imm8Effect (π.pc code 6) 3 2 0x1f) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 7) (andR32Imm8Effect (π.pc code 7) 4 8 0x1f) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (andR32Imm8Effect (π.pc code 7) 4 8 0x1f) (Reg.operands [.gpr 8] [])) #v[59]
    (.letOp (n := 65) (.out (π.pc code 8) (cmpM8Imm8Effect (π.pc code 8) 4 (.base 7 (.d8 0xfc)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 66) (.exec (π.pc code 8) (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.base 7 (.d8 0xfc)) s ((π.pc code 8) + BitVec.ofNat 64 4)) 1)) (cmpM8Imm8Effect (π.pc code 8) 4 (.base 7 (.d8 0xfc)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 67) (.pure (condOp 4)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 7, RegMap.args [(2, 61), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 3, RegMap.args [(2, 61), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b1 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 1)) 55⟩ { target := .local 1, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (testR8Imm8Effect (π.pc code 0) 7 0xf) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (testR8Imm8Effect (π.pc code 0) 7 0xf) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 2, RegMap.args [(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 1, RegMap.args [(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) .nil .nil) (.node
    (b23 π) .nil .nil)) (.node (b11 π) (.node (b19 π) .nil .nil) (.node (b27 π) .nil .nil)))
    (.node (b5 π) (.node (b9 π) (.node (b17 π) .nil .nil) (.node (b25 π) .nil .nil)) (.node
    (b13 π) (.node (b21 π) .nil .nil) .nil))) (.node (b2 π) (.node (b4 π) (.node (b8 π) (.node
    (b16 π) .nil .nil) (.node (b24 π) .nil .nil)) (.node (b12 π) (.node (b20 π) .nil .nil) .nil))
    (.node (b6 π) (.node (b10 π) (.node (b18 π) .nil .nil) (.node (b26 π) .nil .nil)) (.node
    (b14 π) (.node (b22 π) .nil .nil) .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"get_meta", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x4063a2 : Nat := 0
noncomputable abbrev block_0x4063a8 : Nat := 1
noncomputable abbrev block_0x4063a9 : Nat := 2
noncomputable abbrev block_0x4063c1 : Nat := 3
noncomputable abbrev block_0x4063c5 : Nat := 4
noncomputable abbrev block_0x4063c6 : Nat := 5
noncomputable abbrev block_0x4063d1 : Nat := 6
noncomputable abbrev block_0x4063d2 : Nat := 7
noncomputable abbrev block_0x4063ea : Nat := 8
noncomputable abbrev block_0x4063eb : Nat := 9
noncomputable abbrev block_0x4063f6 : Nat := 10
noncomputable abbrev block_0x4063f7 : Nat := 11
noncomputable abbrev block_0x406400 : Nat := 12
noncomputable abbrev block_0x406401 : Nat := 13
noncomputable abbrev block_0x40640a : Nat := 14
noncomputable abbrev block_0x40640b : Nat := 15
noncomputable abbrev block_0x406421 : Nat := 16
noncomputable abbrev block_0x406422 : Nat := 17
noncomputable abbrev block_0x406434 : Nat := 18
noncomputable abbrev block_0x40644e : Nat := 19
noncomputable abbrev block_0x40645e : Nat := 20
noncomputable abbrev block_0x406468 : Nat := 21
noncomputable abbrev block_0x40646a : Nat := 22
noncomputable abbrev block_0x406473 : Nat := 23
noncomputable abbrev block_0x406474 : Nat := 24
noncomputable abbrev block_0x40647e : Nat := 25
noncomputable abbrev block_0x406499 : Nat := 26
noncomputable abbrev block_0x40649a : Nat := 27

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 28 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 28 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.get_meta
