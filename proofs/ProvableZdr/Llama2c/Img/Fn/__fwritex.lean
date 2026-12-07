/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Jmp
import X86Proofs.Lift.Generated.Footprints.Lea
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

namespace ProvableZdr.Llama2c.Img.Fn.__fwritex

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x56, 0x41, 0x55, 0x49, 0x89, 0xF5, 0x41, 0x54, 0x49, 0x89, 0xD4, 0x55, 0x48, 0x89, 0xFD,
    0x53, 0x48, 0x8B, 0x42, 0x20, 0x48, 0x85, 0xC0, 0x74, 0x3B, 0x49, 0x8B, 0x7C, 0x24, 0x28, 0x48,
    0x29, 0xF8, 0x4C, 0x39, 0xE8, 0x72, 0x41, 0x41, 0x8B, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x4C,
    0x89, 0xEB, 0x85, 0xC0, 0x79, 0x4D, 0x4D, 0x89, 0xEE, 0x4C, 0x89, 0xF2, 0x48, 0x89, 0xEE, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0x4D, 0x01, 0x74, 0x24, 0x28, 0x4C, 0x89, 0xE8, 0x5B, 0x5D, 0x41, 0x5C,
    0x41, 0x5D, 0x41, 0x5E, 0xC3, 0x48, 0x89, 0xD7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x85, 0xC0, 0x75,
    0x55, 0x49, 0x8B, 0x44, 0x24, 0x20, 0xEB, 0xB2, 0x5B, 0x49, 0x8B, 0x44, 0x24, 0x48, 0x4C, 0x89,
    0xEA, 0x48, 0x89, 0xEE, 0x4C, 0x89, 0xE7, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0xFF, 0xE0,
    0x48, 0x89, 0xC3, 0x48, 0x85, 0xDB, 0x74, 0xAE, 0x80, 0x7C, 0x1D, 0xFF, 0x0A, 0x48, 0x8D, 0x43,
    0xFF, 0x75, 0xED, 0x48, 0x89, 0xDA, 0x48, 0x89, 0xEE, 0x4C, 0x89, 0xE7, 0x41, 0xFF, 0x54, 0x24,
    0x48, 0x48, 0x39, 0xD8, 0x72, 0xA6, 0x4D, 0x89, 0xEE, 0x49, 0x8B, 0x7C, 0x24, 0x28, 0x48, 0x01,
    0xDD, 0x49, 0x29, 0xDE, 0xEB, 0x83, 0x31, 0xC0, 0xEB, 0x92]
  instrs := [(0x0, 2), (0x2, 2), (0x4, 3), (0x7, 2), (0x9, 3), (0xc, 1), (0xd, 3), (0x10, 1),
    (0x11, 4), (0x15, 3), (0x18, 2), (0x1a, 5), (0x1f, 3), (0x22, 3), (0x25, 2), (0x27, 8),
    (0x2f, 3), (0x32, 2), (0x34, 2), (0x36, 3), (0x39, 3), (0x3c, 3), (0x3f, 5), (0x44, 5),
    (0x49, 3), (0x4c, 1), (0x4d, 1), (0x4e, 2), (0x50, 2), (0x52, 2), (0x54, 1), (0x55, 3),
    (0x58, 5), (0x5d, 2), (0x5f, 2), (0x61, 5), (0x66, 2), (0x68, 1), (0x69, 5), (0x6e, 3),
    (0x71, 3), (0x74, 3), (0x77, 1), (0x78, 2), (0x7a, 2), (0x7c, 2), (0x7e, 2), (0x80, 3),
    (0x83, 3), (0x86, 2), (0x88, 5), (0x8d, 4), (0x91, 2), (0x93, 3), (0x96, 3), (0x99, 3),
    (0x9c, 5), (0xa1, 3), (0xa4, 2), (0xa6, 3), (0xa9, 5), (0xae, 3), (0xb1, 3), (0xb4, 2),
    (0xb6, 2), (0xb8, 2)]
  relocs := [⟨0x40, .plt32, "memcpy", (-4)⟩, ⟨0x59, .plt32, "__towrite", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x7 (.node 0x10 (.node 0x27 (.node 0x55
    (.node 0xb4 .nil .nil) .nil) (.node 0x80 .nil .nil)) (.node 0x44 (.node 0x6e .nil .nil)
    (.node 0x99 .nil .nil))) (.node 0x1a (.node 0x36 (.node 0x61 .nil .nil)
    (.node 0x8d .nil .nil)) (.node 0x4e (.node 0x78 .nil .nil) (.node 0xa6 .nil .nil))))
    (.node 0xc (.node 0x15 (.node 0x32 (.node 0x5d (.node 0xb8 .nil .nil) .nil)
    (.node 0x86 .nil .nil)) (.node 0x4c (.node 0x74 .nil .nil) (.node 0xa1 .nil .nil)))
    (.node 0x22 (.node 0x3c (.node 0x68 .nil .nil) (.node 0x93 .nil .nil)) (.node 0x52
    (.node 0x7c .nil .nil) (.node 0xae .nil .nil))))) (.node 0x4 (.node 0x9 (.node 0x11
    (.node 0x2f (.node 0x58 (.node 0xb6 .nil .nil) .nil) (.node 0x83 .nil .nil)) (.node 0x49
    (.node 0x71 .nil .nil) (.node 0x9c .nil .nil))) (.node 0x1f (.node 0x39 (.node 0x66 .nil .nil)
    (.node 0x91 .nil .nil)) (.node 0x50 (.node 0x7a .nil .nil) (.node 0xa9 .nil .nil))))
    (.node 0xd (.node 0x18 (.node 0x34 (.node 0x5f .nil .nil) (.node 0x88 .nil .nil)) (.node 0x4d
    (.node 0x77 .nil .nil) (.node 0xa4 .nil .nil))) (.node 0x25 (.node 0x3f (.node 0x69 .nil .nil)
    (.node 0x96 .nil .nil)) (.node 0x54 (.node 0x7e .nil .nil) (.node 0xb1 .nil .nil))))))
  firsts := (.node 0x0 (.node 0xb (.node 0x13 (.node 0x1f (.node 0x39 .nil .nil) .nil)
    (.node 0x2f .nil .nil)) (.node 0x17 (.node 0x23 (.node 0x40 .nil .nil) .nil)
    (.node 0x32 .nil .nil))) (.node 0xf (.node 0x14 (.node 0x21 (.node 0x3b .nil .nil) .nil)
    (.node 0x30 .nil .nil)) (.node 0x19 (.node 0x25 .nil .nil) (.node 0x35 .nil .nil))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (.node [2, 2, 2, 1] (.node [2] (.node [2, 3]
    (.node [2, 1] .nil .nil) .nil) (.node [2] .nil .nil)) (.node [1, 2] (.node [2, 0]
    (.node [2, 0] .nil .nil) .nil) (.node [2, 2, 1] .nil .nil))) (.node [2, 2, 2, 1]
    (.node [2, 2, 3] (.node [2, 1] (.node [2, 2, 2, 2, 0] .nil .nil) .nil)
    (.node [2, 1] .nil .nil)) (.node [3, 3, 3, 3, 3, 3]
    (.node [3, 2, 2, 2, 2, 3, 3, 3, 3, 2] .nil .nil) (.node [2, 2, 2, 4] .nil .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ff33 (.node 0x6dff81ffc0bfbb (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0bfff .nil .nil) .nil) (.node 0x6dff81ffc0ffb3 .nil .nil))
    (.node 0x6dff81ffc0ffd6 (.node 0x6dff81ffc0ff32 (.node 0x6dff81ffc08fd6 .nil .nil) .nil)
    (.node 0x6dff81ffc0ffba .nil .nil))) (.node 0x6dff81ffc0ffb2 (.node 0x6dff81ffc0ffbb
    (.node 0x6dff81ffc0fff7 (.node 0x6dff81ffc0bf3b .nil .nil) .nil)
    (.node 0x6dff81ffc0ffbb .nil .nil)) (.node 0x6dff81ffc08fd7 (.node 0x6dff81ffc0bf32 .nil .nil)
    (.node 0x6dff81ffc0ff3b .nil .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (xorR32R32Effect (π.pc code 64) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (xorR32R32Effect (π.pc code 64) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 59) (movR64R64Effect (π.pc code 59) 14 13) (EffectPart.reads (.reg (.gpr 14)) [.gpr 13] []) (.reg (.gpr 14))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (movR64R64Effect (π.pc code 59) 14 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 60) (movR64M64Effect (π.pc code 60) 7 (.sib 12 none 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 60) (ForAllInputs (DataLoadPre (π.pc code 60) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x28)) s ((π.pc code 60) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 60) 7 (.sib 12 none 0 (.d8 0x28))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 61) (addR64R64Effect (π.pc code 61) 5 3) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 3] []) (.reg (.gpr 5))) #v[5, 3]
    (.letOp (n := 60) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (addR64R64Effect (π.pc code 61) 5 3) (Reg.operands [.gpr 5, .gpr 3] [])) #v[5, 3]
    (.letOp (n := 61) (.out (π.pc code 62) (subR64R64Effect (π.pc code 62) 14 3) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 3] []) (.reg (.gpr 14))) #v[55, 3]
    (.letOp (n := 62) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (subR64R64Effect (π.pc code 62) 14 3) (Reg.operands [.gpr 14, .gpr 3] [])) #v[55, 3]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 57) (cmpR64R64Effect (π.pc code 57) 0 3) (EffectPart.reads (.flag .CF) [.gpr 0, .gpr 3] []) (.flag .CF)) #v[0, 3]
    (.letOp (n := 56) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (cmpR64R64Effect (π.pc code 57) 0 3) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 57) (.pure (condOp 2)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (movR64R64Effect (π.pc code 53) 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (movR64R64Effect (π.pc code 53) 2 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 54) (movR64R64Effect (π.pc code 54) 6 5) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (movR64R64Effect (π.pc code 54) 6 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 55) (movR64R64Effect (π.pc code 55) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (movR64R64Effect (π.pc code 55) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 61) (.out (π.pc code 56) (callEffect (callMemRexPtr (π.pc code 56) (.sib 12 none 0 (.d8 0x48))) ((π.pc code 56) + BitVec.ofNat 64 (callMemRexLen (.sib 12 none 0 (.d8 0x48))))) (EffectPart.reads (.target) [.gpr 4, .gpr 12] []) (.target)) #v[4, 12]
    (.letOp (n := 62) (.out (π.pc code 56) (callEffect (callMemRexPtr (π.pc code 56) (.sib 12 none 0 (.d8 0x48))) ((π.pc code 56) + BitVec.ofNat 64 (callMemRexLen (.sib 12 none 0 (.d8 0x48))))) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[4, 12]
    (.letOp (n := 63) (.exec (π.pc code 56) (ForAllInputs (DataCallMemRexPre (π.pc code 56) (.sib 12 none 0 (.d8 0x48)))) (callEffect (callMemRexPtr (π.pc code 56) (.sib 12 none 0 (.d8 0x48))) ((π.pc code 56) + BitVec.ofNat 64 (callMemRexLen (.sib 12 none 0 (.d8 0x48))))) (Reg.operands [.gpr 4, .gpr 12] [])) #v[4, 12]
    (.letOp (n := 64) (.const ⟨64, π.pc code 57⟩) #v[]
    (.terminate (.switchCall ⟨61, by decide⟩ (VM.functionEdges π ["__stdio_write", "__stdout_write", "sn_write"] (RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 62), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65)) { target := .local 15, kept := #v[], arity := rfl, guard := some (Fin.last 64) })))))))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 50) (cmpM8Imm8Effect (π.pc code 50) 5 (.sib 5 (some 3) 0 (.d8 0xff)) 0xa) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 3] []) (.flag .ZF)) #v[5, 3]
    (.letOp (n := 56) (.exec (π.pc code 50) (ForAllInputs (DataLoadPre (π.pc code 50) (fun s => AddrMode.addr (.sib 5 (some 3) 0 (.d8 0xff)) s ((π.pc code 50) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 50) 5 (.sib 5 (some 3) 0 (.d8 0xff)) 0xa) (Reg.operands [.gpr 5, .gpr 3] [])) #v[5, 3]
    (.letOp (n := 57) (.out (π.pc code 51) (leaR64Effect (π.pc code 51) 0 (.base 3 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (leaR64Effect (π.pc code 51) 0 (.base 3 (.d8 0xff))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 59) ⟨.local 11, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 14, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 48) (testR64R64Effect (π.pc code 48) 3 3) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 3] []) (.flag .ZF)) #v[3, 3]
    (.letOp (n := 56) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (testR64R64Effect (π.pc code 48) 3 3) (Reg.operands [.gpr 3, .gpr 3] [])) #v[3, 3]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 3, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 13, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 47) (movR64R64Effect (π.pc code 47) 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (movR64R64Effect (π.pc code 47) 3 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 12, RegMap.args [(0, 0), (1, 1), (3, 55), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 37) (popR64Effect (π.pc code 37) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 56) (.out (π.pc code 37) (popR64Effect (π.pc code 37) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 37) (ForAllInputs (DataPopPre (π.pc code 37))) (popR64Effect (π.pc code 37) 1 3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 38) (movR64M64Effect (π.pc code 38) 0 (.sib 12 none 0 (.d8 0x48))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 59) (.exec (π.pc code 38) (ForAllInputs (DataLoadPre (π.pc code 38) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x48)) s ((π.pc code 38) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 38) 0 (.sib 12 none 0 (.d8 0x48))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 60) (.out (π.pc code 39) (movR64R64Effect (π.pc code 39) 2 13) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[13]
    (.letOp (n := 61) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (movR64R64Effect (π.pc code 39) 2 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 62) (.out (π.pc code 40) (movR64R64Effect (π.pc code 40) 6 5) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 63) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (movR64R64Effect (π.pc code 40) 6 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 64) (.out (π.pc code 41) (movR64R64Effect (π.pc code 41) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 65) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (movR64R64Effect (π.pc code 41) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 66) (.out (π.pc code 42) (popR64Effect (π.pc code 42) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[56]
    (.letOp (n := 67) (.out (π.pc code 42) (popR64Effect (π.pc code 42) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[56]
    (.letOp (n := 68) (.exec (π.pc code 42) (ForAllInputs (DataPopPre (π.pc code 42))) (popR64Effect (π.pc code 42) 1 5) (Reg.operands [.gpr 4] [])) #v[56]
    (.letOp (n := 69) (.out (π.pc code 43) (popR64Effect (π.pc code 43) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 43) (popR64Effect (π.pc code 43) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 43) (ForAllInputs (DataPopPre (π.pc code 43))) (popR64Effect (π.pc code 43) 2 12) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 44) (popR64Effect (π.pc code 44) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 44) (popR64Effect (π.pc code 44) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 44) (ForAllInputs (DataPopPre (π.pc code 44))) (popR64Effect (π.pc code 44) 2 13) (Reg.operands [.gpr 4] [])) #v[70]
    (.letOp (n := 75) (.out (π.pc code 45) (popR64Effect (π.pc code 45) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[73]
    (.letOp (n := 76) (.out (π.pc code 45) (popR64Effect (π.pc code 45) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 45) (ForAllInputs (DataPopPre (π.pc code 45))) (popR64Effect (π.pc code 45) 2 14) (Reg.operands [.gpr 4] [])) #v[73]
    (.letOp (n := 78) (.out (π.pc code 46) (jmpR64Effect 0) (EffectPart.reads (.target) [.gpr 0] []) (.target)) #v[58]
    (.letOp (n := 79) (.exec (π.pc code 46) (ForAllInputs (DataJmpRegPre (π.pc code 46) 0)) (jmpR64Effect 0) (Reg.operands [.gpr 0] [])) #v[58]
    (.terminate (.switchBr ⟨78, by decide⟩ (VM.functionEdges π ["__stdio_write", "__stdout_write", "sn_write"] (RegMap.args [(0, 58), (1, 1), (2, 60), (3, 55), (4, 76), (5, 66), (6, 62), (7, 64), (8, 8), (9, 9), (10, 10), (11, 11), (12, 69), (13, 72), (14, 75), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 35) (movR64M64Effect (π.pc code 35) 0 (.sib 12 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 35) (ForAllInputs (DataLoadPre (π.pc code 35) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x20)) s ((π.pc code 35) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 35) 0 (.sib 12 none 0 (.d8 0x20))) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 55), (1, 1), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 33) (testR32R32Effect (π.pc code 33) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (testR32R32Effect (π.pc code 33) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 17, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (movR64R64Effect (π.pc code 31) 7 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 2] []) (.reg (.gpr 7))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (movR64R64Effect (π.pc code 31) 7 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 32) (callEffect (fun _ => (π.sym "__towrite")) (π.pc code 33)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 32) (ForAllInputs (DataPushPre (π.pc code 32))) (callEffect (fun _ => (π.sym "__towrite")) (π.pc code 33)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 33⟩) #v[]
    (.terminate (.call ⟨.fn "__towrite", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 8, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (popR64Effect (π.pc code 25) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 56) (.out (π.pc code 25) (popR64Effect (π.pc code 25) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 25) (ForAllInputs (DataPopPre (π.pc code 25))) (popR64Effect (π.pc code 25) 1 3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 26) (popR64Effect (π.pc code 26) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[56]
    (.letOp (n := 59) (.out (π.pc code 26) (popR64Effect (π.pc code 26) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 26) (ForAllInputs (DataPopPre (π.pc code 26))) (popR64Effect (π.pc code 26) 1 5) (Reg.operands [.gpr 4] [])) #v[56]
    (.letOp (n := 61) (.out (π.pc code 27) (popR64Effect (π.pc code 27) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[59]
    (.letOp (n := 62) (.out (π.pc code 27) (popR64Effect (π.pc code 27) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 27) (ForAllInputs (DataPopPre (π.pc code 27))) (popR64Effect (π.pc code 27) 2 12) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 64) (.out (π.pc code 28) (popR64Effect (π.pc code 28) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[62]
    (.letOp (n := 65) (.out (π.pc code 28) (popR64Effect (π.pc code 28) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[62]
    (.letOp (n := 66) (.exec (π.pc code 28) (ForAllInputs (DataPopPre (π.pc code 28))) (popR64Effect (π.pc code 28) 2 13) (Reg.operands [.gpr 4] [])) #v[62]
    (.letOp (n := 67) (.out (π.pc code 29) (popR64Effect (π.pc code 29) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[65]
    (.letOp (n := 68) (.out (π.pc code 29) (popR64Effect (π.pc code 29) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[65]
    (.letOp (n := 69) (.exec (π.pc code 29) (ForAllInputs (DataPopPre (π.pc code 29))) (popR64Effect (π.pc code 29) 2 14) (Reg.operands [.gpr 4] [])) #v[65]
    (.letOp (n := 70) (.out (π.pc code 30) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[68]
    (.letOp (n := 71) (.out (π.pc code 30) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[68]
    (.letOp (n := 72) (.exec (π.pc code 30) (ForAllInputs (DataRetPre (π.pc code 30))) (retEffect) (Reg.operands [.gpr 4] [])) #v[68]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 71), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 64), (14, 67), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73) (some ⟨70, by decide⟩))))))))))))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 23) (ForAllInputs (DataRmwPre (π.pc code 23) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x28)) s ((π.pc code 23) + BitVec.ofNat 64 5)) 8)) (addMREffect (π.pc code 23) 5 64 14 (.sib 12 none 0 (.d8 0x28))) (Reg.operands [.gpr 14, .gpr 12] [])) #v[14, 12]
    (.letOp (n := 56) (.out (π.pc code 24) (movR64R64Effect (π.pc code 24) 0 13) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 57) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (movR64R64Effect (π.pc code 24) 0 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 56), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (movR64R64Effect (π.pc code 20) 2 14) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR64R64Effect (π.pc code 20) 2 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 21) (movR64R64Effect (π.pc code 21) 6 5) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR64R64Effect (π.pc code 21) 6 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 22) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 23)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 22) (ForAllInputs (DataPushPre (π.pc code 22))) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 23)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 23⟩) #v[]
    (.terminate (.call ⟨.fn "memcpy", RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 59), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 5, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (movR64R64Effect (π.pc code 19) 14 13) (EffectPart.reads (.reg (.gpr 14)) [.gpr 13] []) (.reg (.gpr 14))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR64R64Effect (π.pc code 19) 14 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 15) (movR32M32Effect (π.pc code 15) 0 (.sib 12 none 0 (.d32 0x90))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 15) (ForAllInputs (DataLoadPre (π.pc code 15) (fun s => AddrMode.addr (.sib 12 none 0 (.d32 0x90)) s ((π.pc code 15) + BitVec.ofNat 64 8)) 4)) (movR32M32Effect (π.pc code 15) 0 (.sib 12 none 0 (.d32 0x90))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 16) (movR64R64Effect (π.pc code 16) 3 13) (EffectPart.reads (.reg (.gpr 3)) [.gpr 13] []) (.reg (.gpr 3))) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (movR64R64Effect (π.pc code 16) 3 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 59) (.out (π.pc code 17) (testR32R32Effect (π.pc code 17) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[55, 55]
    (.letOp (n := 60) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (testR32R32Effect (π.pc code 17) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 61) (.pure (condOp 9)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 12, RegMap.args [(0, 55), (1, 1), (3, 57), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 3, RegMap.args [(0, 55), (1, 1), (3, 57), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (movR64M64Effect (π.pc code 11) 7 (.sib 12 none 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 11) (ForAllInputs (DataLoadPre (π.pc code 11) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x28)) s ((π.pc code 11) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 11) 7 (.sib 12 none 0 (.d8 0x28))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 12) (subR64R64Effect (π.pc code 12) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[0, 55]
    (.letOp (n := 58) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (subR64R64Effect (π.pc code 12) 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 55]
    (.letOp (n := 59) (.out (π.pc code 13) (cmpR64R64Effect (π.pc code 13) 0 13) (EffectPart.reads (.flag .CF) [.gpr 0, .gpr 13] []) (.flag .CF)) #v[57, 13]
    (.letOp (n := 60) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (cmpR64R64Effect (π.pc code 13) 0 13) (Reg.operands [.gpr 0, .gpr 13] [])) #v[57, 13]
    (.letOp (n := 61) (.pure (condOp 2)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 10, RegMap.args [(0, 57), (1, 1), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 2, RegMap.args [(0, 57), (1, 1), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[4, 14]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[4, 14]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[55, 13]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[55, 13]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 13 6) (EffectPart.reads (.reg (.gpr 13)) [.gpr 6] []) (.reg (.gpr 13))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 13 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[57, 12]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[57, 12]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 12 2) (EffectPart.reads (.reg (.gpr 12)) [.gpr 2] []) (.reg (.gpr 12))) #v[2]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 12 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[61, 5]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[61, 5]
    (.letOp (n := 67) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 5 7) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7] []) (.reg (.gpr 5))) #v[7]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 5 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 69) (.out (π.pc code 7) (pushR64Effect (π.pc code 7) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[65, 3]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (pushR64Effect (π.pc code 7) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[65, 3]
    (.letOp (n := 71) (.out (π.pc code 8) (movR64M64Effect (π.pc code 8) 0 (.base 2 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 72) (.exec (π.pc code 8) (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.base 2 (.d8 0x20)) s ((π.pc code 8) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 8) 0 (.base 2 (.d8 0x20))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 73) (.out (π.pc code 9) (testR64R64Effect (π.pc code 9) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[71, 71]
    (.letOp (n := 74) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (testR64R64Effect (π.pc code 9) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[71, 71]
    (.letOp (n := 75) (.pure (condOp 4)) #v[73]
    (.terminate (.condBr (Fin.last 75) ⟨.local 7, RegMap.args [(0, 71), (1, 1), (2, 2), (3, 3), (4, 69), (5, 67), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 59), (14, 14), (15, 15), (19, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ ⟨.local 1, RegMap.args [(0, 71), (1, 1), (2, 2), (3, 3), (4, 69), (5, 67), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 59), (14, 14), (15, 15), (19, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) .nil .nil) .nil) (.node
    (b11 π) .nil .nil)) (.node (b5 π) (.node (b9 π) (.node (b17 π) .nil .nil) .nil) (.node
    (b13 π) .nil .nil))) (.node (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) .nil .nil) .nil)
    (.node (b12 π) .nil .nil)) (.node (b6 π) (.node (b10 π) .nil .nil) (.node (b14 π) .nil .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__fwritex", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x408c20 : Nat := 0
noncomputable abbrev block_0x408c3a : Nat := 1
noncomputable abbrev block_0x408c47 : Nat := 2
noncomputable abbrev block_0x408c56 : Nat := 3
noncomputable abbrev block_0x408c59 : Nat := 4
noncomputable abbrev block_0x408c64 : Nat := 5
noncomputable abbrev block_0x408c6c : Nat := 6
noncomputable abbrev block_0x408c75 : Nat := 7
noncomputable abbrev block_0x408c7d : Nat := 8
noncomputable abbrev block_0x408c81 : Nat := 9
noncomputable abbrev block_0x408c88 : Nat := 10
noncomputable abbrev block_0x408ca0 : Nat := 11
noncomputable abbrev block_0x408ca3 : Nat := 12
noncomputable abbrev block_0x408ca8 : Nat := 13
noncomputable abbrev block_0x408cb3 : Nat := 14
noncomputable abbrev block_0x408cc1 : Nat := 15
noncomputable abbrev block_0x408cc6 : Nat := 16
noncomputable abbrev block_0x408cd6 : Nat := 17

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 18 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 18 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__fwritex
