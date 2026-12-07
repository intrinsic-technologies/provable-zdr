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
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.fread

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x57, 0x49, 0x89, 0xF7, 0x31, 0xC0, 0x41, 0x56, 0x4C, 0x0F, 0xAF, 0xFA, 0x49, 0x89, 0xF6,
    0x41, 0x55, 0x49, 0x89, 0xD5, 0x41, 0x54, 0x49, 0x89, 0xFC, 0x55, 0x48, 0x89, 0xCD, 0x53, 0x48,
    0x83, 0xEC, 0x18, 0x48, 0x85, 0xF6, 0x4C, 0x0F, 0x44, 0xE8, 0x8B, 0x81, 0x8C, 0x00, 0x00, 0x00,
    0xC7, 0x44, 0x24, 0x04, 0x00, 0x00, 0x00, 0x00, 0x85, 0xC0, 0x79, 0x49, 0x8B, 0x95, 0x88, 0x00,
    0x00, 0x00, 0x48, 0x8B, 0x75, 0x08, 0x4C, 0x89, 0xFB, 0x8D, 0x42, 0xFF, 0x09, 0xD0, 0x48, 0x8B,
    0x55, 0x10, 0x89, 0x85, 0x88, 0x00, 0x00, 0x00, 0x48, 0x39, 0xD6, 0x74, 0x46, 0x48, 0x29, 0xF2,
    0x4C, 0x89, 0xE7, 0x4C, 0x39, 0xFA, 0x49, 0x0F, 0x47, 0xD7, 0x48, 0x89, 0x54, 0x24, 0x08, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x54, 0x24, 0x08, 0x48, 0x01, 0x55, 0x08, 0x49, 0x01, 0xD4,
    0x48, 0x29, 0xD3, 0xEB, 0x1E, 0x48, 0x89, 0xCF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x89, 0x44, 0x24,
    0x04, 0xEB, 0xA9, 0x48, 0x89, 0xEF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xEB, 0x30, 0x48, 0x29, 0xC3,
    0x49, 0x01, 0xC4, 0x48, 0x85, 0xDB, 0x74, 0x3F, 0x48, 0x89, 0xEF, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x85, 0xC0, 0x75, 0x11, 0x48, 0x89, 0xDA, 0x4C, 0x89, 0xE6, 0x48, 0x89, 0xEF, 0xFF, 0x55, 0x40,
    0x48, 0x85, 0xC0, 0x75, 0xD8, 0x8B, 0x54, 0x24, 0x04, 0x85, 0xD2, 0x75, 0xC6, 0x4C, 0x89, 0xF8,
    0x31, 0xD2, 0x48, 0x29, 0xD8, 0x49, 0xF7, 0xF6, 0x48, 0x83, 0xC4, 0x18, 0x5B, 0x5D, 0x41, 0x5C,
    0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F, 0xC3, 0x8B, 0x44, 0x24, 0x04, 0x85, 0xC0, 0x75, 0x05, 0x4C,
    0x89, 0xE8, 0xEB, 0xE4, 0x48, 0x89, 0xEF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xEB, 0xF1]
  instrs := [(0x0, 2), (0x2, 3), (0x5, 2), (0x7, 2), (0x9, 4), (0xd, 3), (0x10, 2), (0x12, 3),
    (0x15, 2), (0x17, 3), (0x1a, 1), (0x1b, 3), (0x1e, 1), (0x1f, 4), (0x23, 3), (0x26, 4),
    (0x2a, 6), (0x30, 8), (0x38, 2), (0x3a, 2), (0x3c, 6), (0x42, 4), (0x46, 3), (0x49, 3),
    (0x4c, 2), (0x4e, 4), (0x52, 6), (0x58, 3), (0x5b, 2), (0x5d, 3), (0x60, 3), (0x63, 3),
    (0x66, 4), (0x6a, 5), (0x6f, 5), (0x74, 5), (0x79, 4), (0x7d, 3), (0x80, 3), (0x83, 2),
    (0x85, 3), (0x88, 5), (0x8d, 4), (0x91, 2), (0x93, 3), (0x96, 5), (0x9b, 2), (0x9d, 3),
    (0xa0, 3), (0xa3, 3), (0xa6, 2), (0xa8, 3), (0xab, 5), (0xb0, 2), (0xb2, 2), (0xb4, 3),
    (0xb7, 3), (0xba, 3), (0xbd, 3), (0xc0, 3), (0xc3, 2), (0xc5, 4), (0xc9, 2), (0xcb, 2),
    (0xcd, 3), (0xd0, 2), (0xd2, 3), (0xd5, 3), (0xd8, 4), (0xdc, 1), (0xdd, 1), (0xde, 2),
    (0xe0, 2), (0xe2, 2), (0xe4, 2), (0xe6, 1), (0xe7, 4), (0xeb, 2), (0xed, 2), (0xef, 3),
    (0xf2, 2), (0xf4, 3), (0xf7, 5), (0xfc, 2)]
  relocs := [⟨0x70, .plt32, "memcpy", (-4)⟩, ⟨0x89, .plt32, "__lockfile", (-4)⟩,
    ⟨0x97, .plt32, "__unlockfile", (-4)⟩, ⟨0xac, .plt32, "__toread", (-4)⟩,
    ⟨0xf8, .plt32, "__unlockfile", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x7 (.node 0x12 (.node 0x26 (.node 0x63
    (.node 0xcb .nil .nil) .nil) (.node 0x9d (.node 0xef .nil .nil) .nil)) (.node 0x49 (.node 0x83
    (.node 0xde .nil .nil) .nil) (.node 0xb4 .nil .nil))) (.node 0x1b (.node 0x3a (.node 0x74
    (.node 0xd5 .nil .nil) .nil) (.node 0xa8 (.node 0xfc .nil .nil) .nil)) (.node 0x58 (.node 0x91
    (.node 0xe6 .nil .nil) .nil) (.node 0xc0 .nil .nil)))) (.node 0xd (.node 0x17 (.node 0x30
    (.node 0x6a (.node 0xd0 .nil .nil) .nil) (.node 0xa3 (.node 0xf4 .nil .nil) .nil)) (.node 0x4e
    (.node 0x88 (.node 0xe2 .nil .nil) .nil) (.node 0xba .nil .nil))) (.node 0x1f (.node 0x42
    (.node 0x7d (.node 0xdc .nil .nil) .nil) (.node 0xb0 .nil .nil)) (.node 0x5d (.node 0x96
    (.node 0xeb .nil .nil) .nil) (.node 0xc5 .nil .nil))))) (.node 0x5 (.node 0x9 (.node 0x15
    (.node 0x2a (.node 0x66 (.node 0xcd .nil .nil) .nil) (.node 0xa0 (.node 0xf2 .nil .nil) .nil))
    (.node 0x4c (.node 0x85 (.node 0xe0 .nil .nil) .nil) (.node 0xb7 .nil .nil))) (.node 0x1e
    (.node 0x3c (.node 0x79 (.node 0xd8 .nil .nil) .nil) (.node 0xab .nil .nil)) (.node 0x5b
    (.node 0x93 (.node 0xe7 .nil .nil) .nil) (.node 0xc3 .nil .nil)))) (.node 0x10 (.node 0x1a
    (.node 0x38 (.node 0x6f (.node 0xd2 .nil .nil) .nil) (.node 0xa6 (.node 0xf7 .nil .nil) .nil))
    (.node 0x52 (.node 0x8d (.node 0xe4 .nil .nil) .nil) (.node 0xbd .nil .nil))) (.node 0x23
    (.node 0x46 (.node 0x80 (.node 0xdd .nil .nil) .nil) (.node 0xb2 .nil .nil)) (.node 0x60
    (.node 0x9b (.node 0xed .nil .nil) .nil) (.node 0xc9 .nil .nil))))))
  firsts := (.node 0x0 (.node 0xa (.node 0x1d (.node 0x2c (.node 0x3d .nil .nil) .nil) (.node 0x33
    (.node 0x4f .nil .nil) .nil)) (.node 0x28 (.node 0x2f (.node 0x44 .nil .nil) .nil) (.node 0x37
    (.node 0x53 .nil .nil) .nil))) (.node 0x14 (.node 0x23 (.node 0x2e
    (.node 0x40 .nil .nil) .nil) (.node 0x35 (.node 0x51 .nil .nil) .nil)) (.node 0x2a (.node 0x31
    (.node 0x4c .nil .nil) .nil) (.node 0x3b .nil .nil))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (.node [2, 2, 2, 2, 2, 2, 2, 1, 2, 1]
    (.node [2, 2, 3, 2, 1, 3] (.node [2, 3] (.node [2, 2, 1] .nil .nil) .nil) (.node [2, 3]
    (.node [2, 0] .nil .nil) .nil)) (.node [2, 3] (.node [2, 2]
    (.node [2, 3, 3, 3, 3, 3, 3, 3] .nil .nil) .nil) (.node [2, 2, 2, 4]
    (.node [0] .nil .nil) .nil))) (.node [2, 2, 2, 2, 2, 2, 1, 2, 1] (.node [2, 1, 2, 2, 0]
    (.node [0] (.node [2, 2, 2, 3] .nil .nil) .nil) (.node [2, 1] (.node [2, 3] .nil .nil) .nil))
    (.node [1, 0] (.node [2, 1] (.node [2, 2, 1] .nil .nil) .nil) (.node [2, 1] .nil .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0fffb .nil .nil) .nil) (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc02fd6 .nil .nil) .nil)) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc00fd7 .nil .nil) .nil) (.node 0x6dff81ffc0ff3b
    (.node 0x6dff81ffc02fd6 .nil .nil) .nil))) (.node 0x6dff81ffc0ffb2 (.node 0x6dff81ffc0fffb
    (.node 0x6dff81ffc0cfda (.node 0x6dff81ffc0cfda .nil .nil) .nil) (.node 0x6dff81ffc0fffb
    (.node 0x6dff81ffc0ff7f .nil .nil) .nil)) (.node 0x6dff81ffc0ffb3 (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0fffe .nil .nil) .nil) (.node 0x6dff81ffc0ffff .nil .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b21 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 19, RegMap.args (entryMap (live 21)) 55⟩)

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 81) (movR64R64Effect (π.pc code 81) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (movR64R64Effect (π.pc code 81) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 82) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 83)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 82) (ForAllInputs (DataPushPre (π.pc code 82))) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 83)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 83⟩) #v[]
    (.terminate (.call ⟨.fn "__unlockfile", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 21, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 79) (movR64R64Effect (π.pc code 79) 0 13) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (movR64R64Effect (π.pc code 79) 0 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.terminate (.br ⟨.local 17, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 76) (movR32M32LowEffect (π.pc code 76) 0 (.sib 4 none 0 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 76) (ForAllInputs (DataLoadPre (π.pc code 76) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 76) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 76) 0 (.sib 4 none 0 (.d8 0x4))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 77) (testR32R32Effect (π.pc code 77) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (testR32R32Effect (π.pc code 77) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 20, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 19, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 68) (addR64Imm8Effect (π.pc code 68) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 68) (fun s => s.RIP = (π.pc code 68)) (addR64Imm8Effect (π.pc code 68) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 69) (popR64Effect (π.pc code 69) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 69) (popR64Effect (π.pc code 69) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 69) (ForAllInputs (DataPopPre (π.pc code 69))) (popR64Effect (π.pc code 69) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 70) (popR64Effect (π.pc code 70) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 70) (popR64Effect (π.pc code 70) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 70) (ForAllInputs (DataPopPre (π.pc code 70))) (popR64Effect (π.pc code 70) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 71) (popR64Effect (π.pc code 71) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 71) (popR64Effect (π.pc code 71) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 71) (ForAllInputs (DataPopPre (π.pc code 71))) (popR64Effect (π.pc code 71) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 72) (popR64Effect (π.pc code 72) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 72) (popR64Effect (π.pc code 72) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 72) (ForAllInputs (DataPopPre (π.pc code 72))) (popR64Effect (π.pc code 72) 2 13) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 73) (popR64Effect (π.pc code 73) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 73) (popR64Effect (π.pc code 73) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 73) (ForAllInputs (DataPopPre (π.pc code 73))) (popR64Effect (π.pc code 73) 2 14) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 74) (popR64Effect (π.pc code 74) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 74) (popR64Effect (π.pc code 74) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 74) (ForAllInputs (DataPopPre (π.pc code 74))) (popR64Effect (π.pc code 74) 2 15) (Reg.operands [.gpr 4] [])) #v[70]
    (.letOp (n := 75) (.out (π.pc code 75) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[73]
    (.letOp (n := 76) (.out (π.pc code 75) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 75) (ForAllInputs (DataRetPre (π.pc code 75))) (retEffect) (Reg.operands [.gpr 4] [])) #v[73]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 76), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78) (some ⟨75, by decide⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (movR64R64Effect (π.pc code 64) 0 15) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (movR64R64Effect (π.pc code 64) 0 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 65) (xorR32R32Effect (π.pc code 65) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (xorR32R32Effect (π.pc code 65) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 66) (subR64R64Effect (π.pc code 66) 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 3] []) (.reg (.gpr 0))) #v[55, 3]
    (.letOp (n := 60) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (subR64R64Effect (π.pc code 66) 0 3) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 61) (.out (π.pc code 67) (divR64Effect (π.pc code 67) 14) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14, .gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[14, 57, 59]
    (.letOp (n := 62) (.out (π.pc code 67) (divR64Effect (π.pc code 67) 14) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[14, 57, 59]
    (.letOp (n := 63) (.exec (π.pc code 67) (DivPre (fun s => s.RIP = (π.pc code 67)) (fun s => DivDefined ((Operand.reg 2 : Operand 64).read s ++ (Operand.reg 0 : Operand 64).read s) ((Operand.reg 14 : Operand 64).read s))) (divR64Effect (π.pc code 67) 14) (Reg.operands [.gpr 14, .gpr 2, .gpr 0] [])) #v[14, 57, 59]
    (.terminate (.br ⟨.local 17, RegMap.args [(0, 62), (1, 1), (2, 61), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 61) (movR32M32LowEffect (π.pc code 61) 2 (.sib 4 none 0 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 61) (ForAllInputs (DataLoadPre (π.pc code 61) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 61) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 61) 2 (.sib 4 none 0 (.d8 0x4))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 62) (testR32R32Effect (π.pc code 62) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (testR32R32Effect (π.pc code 62) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 59) (testR64R64Effect (π.pc code 59) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (testR64R64Effect (π.pc code 59) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 55) (movR64R64Effect (π.pc code 55) 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (movR64R64Effect (π.pc code 55) 2 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 56) (movR64R64Effect (π.pc code 56) 6 12) (EffectPart.reads (.reg (.gpr 6)) [.gpr 12] []) (.reg (.gpr 6))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (movR64R64Effect (π.pc code 56) 6 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 57) (movR64R64Effect (π.pc code 57) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (movR64R64Effect (π.pc code 57) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 61) (.out (π.pc code 58) (callEffect (callMemPtr (π.pc code 58) (.base 5 (.d8 0x40))) ((π.pc code 58) + BitVec.ofNat 64 (callMemLen (.base 5 (.d8 0x40))))) (EffectPart.reads (.target) [.gpr 4, .gpr 5] []) (.target)) #v[4, 5]
    (.letOp (n := 62) (.out (π.pc code 58) (callEffect (callMemPtr (π.pc code 58) (.base 5 (.d8 0x40))) ((π.pc code 58) + BitVec.ofNat 64 (callMemLen (.base 5 (.d8 0x40))))) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[4, 5]
    (.letOp (n := 63) (.exec (π.pc code 58) (ForAllInputs (DataCallMemPre (π.pc code 58) (.base 5 (.d8 0x40)))) (callEffect (callMemPtr (π.pc code 58) (.base 5 (.d8 0x40))) ((π.pc code 58) + BitVec.ofNat 64 (callMemLen (.base 5 (.d8 0x40))))) (Reg.operands [.gpr 4, .gpr 5] [])) #v[4, 5]
    (.letOp (n := 64) (.const ⟨64, π.pc code 59⟩) #v[]
    (.terminate (.switchCall ⟨61, by decide⟩ (VM.functionEdges π ["__stdio_read", "string_read"] (RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 62), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65)) { target := .local 14, kept := #v[], arity := rfl, guard := some (Fin.last 64) })))))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (testR32R32Effect (π.pc code 53) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (testR32R32Effect (π.pc code 53) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 15, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 13, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 51) (movR64R64Effect (π.pc code 51) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (movR64R64Effect (π.pc code 51) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 52) (callEffect (fun _ => (π.sym "__toread")) (π.pc code 53)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 52) (ForAllInputs (DataPushPre (π.pc code 52))) (callEffect (fun _ => (π.sym "__toread")) (π.pc code 53)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 53⟩) #v[]
    (.terminate (.call ⟨.fn "__toread", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 12, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 49) (testR64R64Effect (π.pc code 49) 3 3) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 3] []) (.flag .ZF)) #v[3, 3]
    (.letOp (n := 56) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (testR64R64Effect (π.pc code 49) 3 3) (Reg.operands [.gpr 3, .gpr 3] [])) #v[3, 3]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 47) (subR64R64Effect (π.pc code 47) 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 0] []) (.reg (.gpr 3))) #v[3, 0]
    (.letOp (n := 56) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (subR64R64Effect (π.pc code 47) 3 0) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.letOp (n := 57) (.out (π.pc code 48) (addR64R64Effect (π.pc code 48) 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 0] []) (.reg (.gpr 12))) #v[12, 0]
    (.letOp (n := 58) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (addR64R64Effect (π.pc code 48) 12 0) (Reg.operands [.gpr 12, .gpr 0] [])) #v[12, 0]
    (.terminate (.br ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b8 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 16, RegMap.args (entryMap (live 8)) 55⟩)

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 44) (movR64R64Effect (π.pc code 44) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (movR64R64Effect (π.pc code 44) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 45) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 46)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 45) (ForAllInputs (DataPushPre (π.pc code 45))) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 46)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 46⟩) #v[]
    (.terminate (.call ⟨.fn "__unlockfile", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 8, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 42) (ForAllInputs (DataStorePre (π.pc code 42) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 42) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 42) 0 (.sib 4 none 0 (.d8 0x4))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 0), (1, 1), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 40) (movR64R64Effect (π.pc code 40) 7 1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 1] []) (.reg (.gpr 7))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (movR64R64Effect (π.pc code 40) 7 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 41) (callEffect (fun _ => (π.sym "__lockfile")) (π.pc code 42)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 41) (ForAllInputs (DataPushPre (π.pc code 41))) (callEffect (fun _ => (π.sym "__lockfile")) (π.pc code 42)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 42⟩) #v[]
    (.terminate (.call ⟨.fn "__lockfile", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 35) (movR64M64Effect (π.pc code 35) 2 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 35) (ForAllInputs (DataLoadPre (π.pc code 35) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 35) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 35) 2 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 36) (ForAllInputs (DataRmwPre (π.pc code 36) (fun s => AddrMode.addr (.base 5 (.d8 0x8)) s ((π.pc code 36) + BitVec.ofNat 64 4)) 8)) (addMREffect (π.pc code 36) 4 64 2 (.base 5 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 58) (.out (π.pc code 37) (addR64R64Effect (π.pc code 37) 12 2) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 2] []) (.reg (.gpr 12))) #v[12, 55]
    (.letOp (n := 59) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (addR64R64Effect (π.pc code 37) 12 2) (Reg.operands [.gpr 12, .gpr 2] [])) #v[12, 55]
    (.letOp (n := 60) (.out (π.pc code 38) (subR64R64Effect (π.pc code 38) 3 2) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 2] []) (.reg (.gpr 3))) #v[3, 55]
    (.letOp (n := 61) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (subR64R64Effect (π.pc code 38) 3 2) (Reg.operands [.gpr 3, .gpr 2] [])) #v[3, 55]
    (.terminate (.br ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 58), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 29) (subR64R64Effect (π.pc code 29) 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 6] []) (.reg (.gpr 2))) #v[2, 6]
    (.letOp (n := 56) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (subR64R64Effect (π.pc code 29) 2 6) (Reg.operands [.gpr 2, .gpr 6] [])) #v[2, 6]
    (.letOp (n := 57) (.out (π.pc code 30) (movR64R64Effect (π.pc code 30) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (movR64R64Effect (π.pc code 30) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 31) (cmpR64R64Effect (π.pc code 31) 2 15) (EffectPart.reads (.flag .CF) [.gpr 2, .gpr 15] []) (.flag .CF)) #v[55, 15]
    (.letOp (n := 60) (.out (π.pc code 31) (cmpR64R64Effect (π.pc code 31) 2 15) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 15] []) (.flag .ZF)) #v[55, 15]
    (.letOp (n := 61) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (cmpR64R64Effect (π.pc code 31) 2 15) (Reg.operands [.gpr 2, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 62) (.out (π.pc code 32) (atFlags (condHolds 7) (cmovR64R64Effect (π.pc code 32) 4 2 15)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF]) (.reg (.gpr 2))) #v[55, 15, 59, 60]
    (.letOp (n := 63) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (atFlags (condHolds 7) (cmovR64R64Effect (π.pc code 32) 4 2 15)) (Reg.operands [.gpr 2, .gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF])) #v[55, 15, 59, 60]
    (.letOp (n := 64) (.exec (π.pc code 33) (ForAllInputs (DataStorePre (π.pc code 33) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 33) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 33) 2 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[62, 4]
    (.letOp (n := 65) (.out (π.pc code 34) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 35)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 34) (ForAllInputs (DataPushPre (π.pc code 34))) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 35)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.const ⟨64, π.pc code 35⟩) #v[]
    (.terminate (.call ⟨.fn "memcpy", RegMap.args [(0, 0), (1, 1), (2, 62), (3, 3), (4, 65), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ { target := .local 4, kept := #v[], arity := rfl, guard := some (Fin.last 67) }))))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (movR32M32LowEffect (π.pc code 20) 2 (.base 5 (.d32 0x88))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 20) (ForAllInputs (DataLoadPre (π.pc code 20) (fun s => AddrMode.addr (.base 5 (.d32 0x88)) s ((π.pc code 20) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 20) 2 (.base 5 (.d32 0x88))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 21) (movR64M64Effect (π.pc code 21) 6 (.base 5 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 21) (ForAllInputs (DataLoadPre (π.pc code 21) (fun s => AddrMode.addr (.base 5 (.d8 0x8)) s ((π.pc code 21) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 21) 6 (.base 5 (.d8 0x8))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 22) (movR64R64Effect (π.pc code 22) 3 15) (EffectPart.reads (.reg (.gpr 3)) [.gpr 15] []) (.reg (.gpr 3))) #v[15]
    (.letOp (n := 60) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR64R64Effect (π.pc code 22) 3 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 61) (.out (π.pc code 23) (leaR32Effect (π.pc code 23) 3 0 (.base 2 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (leaR32Effect (π.pc code 23) 3 0 (.base 2 (.d8 0xff))) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 24) (orR32R32Effect (π.pc code 24) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[61, 55]
    (.letOp (n := 64) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (orR32R32Effect (π.pc code 24) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[61, 55]
    (.letOp (n := 65) (.out (π.pc code 25) (movR64M64Effect (π.pc code 25) 2 (.base 5 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 66) (.exec (π.pc code 25) (ForAllInputs (DataLoadPre (π.pc code 25) (fun s => AddrMode.addr (.base 5 (.d8 0x10)) s ((π.pc code 25) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 25) 2 (.base 5 (.d8 0x10))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 67) (.exec (π.pc code 26) (ForAllInputs (DataStorePre (π.pc code 26) (fun s => AddrMode.addr (.base 5 (.d32 0x88)) s ((π.pc code 26) + BitVec.ofNat 64 6)) 4)) (movM32R32LowEffect (π.pc code 26) 0 (.base 5 (.d32 0x88))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[63, 5]
    (.letOp (n := 68) (.out (π.pc code 27) (cmpR64R64Effect (π.pc code 27) 6 2) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 2] []) (.flag .ZF)) #v[57, 65]
    (.letOp (n := 69) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (cmpR64R64Effect (π.pc code 27) 6 2) (Reg.operands [.gpr 6, .gpr 2] [])) #v[57, 65]
    (.letOp (n := 70) (.pure (condOp 4)) #v[68]
    (.terminate (.condBr (Fin.last 70) ⟨.local 10, RegMap.args [(0, 63), (1, 1), (2, 65), (3, 59), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ ⟨.local 3, RegMap.args [(0, 63), (1, 1), (2, 65), (3, 59), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (pushR64Effect (π.pc code 10) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[4, 5]
    (.letOp (n := 56) (.exec (π.pc code 10) (ForAllInputs (DataPushPre (π.pc code 10))) (pushR64Effect (π.pc code 10) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[4, 5]
    (.letOp (n := 57) (.out (π.pc code 11) (movR64R64Effect (π.pc code 11) 5 1) (EffectPart.reads (.reg (.gpr 5)) [.gpr 1] []) (.reg (.gpr 5))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR64R64Effect (π.pc code 11) 5 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.out (π.pc code 12) (pushR64Effect (π.pc code 12) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[55, 3]
    (.letOp (n := 60) (.exec (π.pc code 12) (ForAllInputs (DataPushPre (π.pc code 12))) (pushR64Effect (π.pc code 12) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 61) (.out (π.pc code 13) (subR64Imm8Effect (π.pc code 13) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (subR64Imm8Effect (π.pc code 13) 4 0x18) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 14) (testR64R64Effect (π.pc code 14) 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 64) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (testR64R64Effect (π.pc code 14) 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.letOp (n := 65) (.out (π.pc code 15) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 15) 4 13 0)) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 13))) #v[13, 0, 63]
    (.letOp (n := 66) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 15) 4 13 0)) (Reg.operands [.gpr 13, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[13, 0, 63]
    (.letOp (n := 67) (.out (π.pc code 16) (movR32M32LowEffect (π.pc code 16) 0 (.base 1 (.d32 0x8c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 68) (.exec (π.pc code 16) (ForAllInputs (DataLoadPre (π.pc code 16) (fun s => AddrMode.addr (.base 1 (.d32 0x8c)) s ((π.pc code 16) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 16) 0 (.base 1 (.d32 0x8c))) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 69) (.exec (π.pc code 17) (ForAllInputs (DataStorePre (π.pc code 17) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 17) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 17) 8 (.sib 4 none 0 (.d8 0x4)) 0x0) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 70) (.out (π.pc code 18) (testR32R32Effect (π.pc code 18) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[67, 67]
    (.letOp (n := 71) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (testR32R32Effect (π.pc code 18) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[67, 67]
    (.letOp (n := 72) (.pure (condOp 9)) #v[70]
    (.terminate (.condBr (Fin.last 72) ⟨.local 5, RegMap.args [(0, 67), (1, 1), (2, 2), (3, 3), (4, 61), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 65), (14, 14), (15, 15), (20, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ ⟨.local 2, RegMap.args [(0, 67), (1, 1), (2, 2), (3, 3), (4, 61), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 65), (14, 14), (15, 15), (20, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 15 6) (EffectPart.reads (.reg (.gpr 15)) [.gpr 6] []) (.reg (.gpr 15))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 15 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 2) (xorR32R32Effect (π.pc code 2) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (xorR32R32Effect (π.pc code 2) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 63) (.out (π.pc code 4) (imulR64R64Effect (π.pc code 4) 4 15 2) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 2] []) (.reg (.gpr 15))) #v[57, 2]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (imulR64R64Effect (π.pc code 4) 4 15 2) (Reg.operands [.gpr 15, .gpr 2] [])) #v[57, 2]
    (.letOp (n := 65) (.out (π.pc code 5) (movR64R64Effect (π.pc code 5) 14 6) (EffectPart.reads (.reg (.gpr 14)) [.gpr 6] []) (.reg (.gpr 14))) #v[6]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR64R64Effect (π.pc code 5) 14 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[61, 13]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[61, 13]
    (.letOp (n := 69) (.out (π.pc code 7) (movR64R64Effect (π.pc code 7) 13 2) (EffectPart.reads (.reg (.gpr 13)) [.gpr 2] []) (.reg (.gpr 13))) #v[2]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR64R64Effect (π.pc code 7) 13 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 71) (.out (π.pc code 8) (pushR64Effect (π.pc code 8) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[67, 12]
    (.letOp (n := 72) (.exec (π.pc code 8) (ForAllInputs (DataPushPre (π.pc code 8))) (pushR64Effect (π.pc code 8) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[67, 12]
    (.letOp (n := 73) (.out (π.pc code 9) (movR64R64Effect (π.pc code 9) 12 7) (EffectPart.reads (.reg (.gpr 12)) [.gpr 7] []) (.reg (.gpr 12))) #v[7]
    (.letOp (n := 74) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR64R64Effect (π.pc code 9) 12 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 71), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 73), (13, 69), (14, 65), (15, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩)))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) .nil .nil) .nil) (.node
    (b11 π) (.node (b19 π) .nil .nil) .nil)) (.node (b5 π) (.node (b9 π) (.node
    (b17 π) .nil .nil) .nil) (.node (b13 π) (.node (b21 π) .nil .nil) .nil))) (.node (b2 π) (.node
    (b4 π) (.node (b8 π) (.node (b16 π) .nil .nil) .nil) (.node (b12 π) (.node
    (b20 π) .nil .nil) .nil)) (.node (b6 π) (.node (b10 π) (.node (b18 π) .nil .nil) .nil) (.node
    (b14 π) .nil .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"fread", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x4088fe : Nat := 0
noncomputable abbrev block_0x408918 : Nat := 1
noncomputable abbrev block_0x40893a : Nat := 2
noncomputable abbrev block_0x40895b : Nat := 3
noncomputable abbrev block_0x408972 : Nat := 4
noncomputable abbrev block_0x408983 : Nat := 5
noncomputable abbrev block_0x40898b : Nat := 6
noncomputable abbrev block_0x408991 : Nat := 7
noncomputable abbrev block_0x408999 : Nat := 8
noncomputable abbrev block_0x40899b : Nat := 9
noncomputable abbrev block_0x4089a1 : Nat := 10
noncomputable abbrev block_0x4089a6 : Nat := 11
noncomputable abbrev block_0x4089ae : Nat := 12
noncomputable abbrev block_0x4089b2 : Nat := 13
noncomputable abbrev block_0x4089be : Nat := 14
noncomputable abbrev block_0x4089c3 : Nat := 15
noncomputable abbrev block_0x4089cb : Nat := 16
noncomputable abbrev block_0x4089d6 : Nat := 17
noncomputable abbrev block_0x4089e5 : Nat := 18
noncomputable abbrev block_0x4089ed : Nat := 19
noncomputable abbrev block_0x4089f2 : Nat := 20
noncomputable abbrev block_0x4089fa : Nat := 21

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 22 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 22 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.fread
