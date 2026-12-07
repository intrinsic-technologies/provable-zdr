/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cmpxchg
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xchg
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.locking_putc_constprop_0

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x53, 0x31, 0xC0, 0x89, 0xFB, 0xBA, 0xFF, 0xFF, 0xFF, 0x3F, 0xF0, 0x0F, 0xB1, 0x15, 0x00, 0x00,
    0x00, 0x00, 0x85, 0xC0, 0x75, 0x61, 0x44, 0x0F, 0xB6, 0xC3, 0x44, 0x3B, 0x05, 0x00, 0x00, 0x00,
    0x00, 0x74, 0x62, 0x48, 0x8B, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x3B, 0x05, 0x00, 0x00, 0x00,
    0x00, 0x74, 0x52, 0x48, 0x8D, 0x50, 0x01, 0x48, 0x89, 0x15, 0x00, 0x00, 0x00, 0x00, 0x88, 0x18,
    0x31, 0xD2, 0x87, 0x15, 0x00, 0x00, 0x00, 0x00, 0x81, 0xE2, 0x00, 0x00, 0x00, 0x40, 0x74, 0x22,
    0x41, 0xB9, 0xCA, 0x00, 0x00, 0x00, 0xBE, 0x81, 0x00, 0x00, 0x00, 0xBA, 0x01, 0x00, 0x00, 0x00,
    0x4C, 0x89, 0xC8, 0x48, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x05, 0x48, 0x83, 0xF8, 0xDA,
    0x74, 0x27, 0x44, 0x89, 0xC0, 0x5B, 0xC3, 0x48, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0xEB, 0x91, 0x44, 0x89, 0xC6, 0x48, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0x41, 0x89, 0xC0, 0xEB, 0xA7, 0x4C, 0x89, 0xC8, 0xBE, 0x01, 0x00, 0x00,
    0x00, 0x0F, 0x05, 0xEB, 0xCD]
  instrs := [(0x0, 1), (0x1, 2), (0x3, 2), (0x5, 5), (0xa, 8), (0x12, 2), (0x14, 2), (0x16, 4),
    (0x1a, 7), (0x21, 2), (0x23, 7), (0x2a, 7), (0x31, 2), (0x33, 4), (0x37, 7), (0x3e, 2),
    (0x40, 2), (0x42, 6), (0x48, 6), (0x4e, 2), (0x50, 6), (0x56, 5), (0x5b, 5), (0x60, 3),
    (0x63, 7), (0x6a, 2), (0x6c, 4), (0x70, 2), (0x72, 3), (0x75, 1), (0x76, 1), (0x77, 7),
    (0x7e, 5), (0x83, 2), (0x85, 3), (0x88, 7), (0x8f, 5), (0x94, 3), (0x97, 2), (0x99, 3),
    (0x9c, 5), (0xa1, 2), (0xa3, 2)]
  relocs := [⟨0xe, .pc32, "__stdout_FILE", 136⟩, ⟨0x1d, .pc32, "__stdout_FILE", 140⟩,
    ⟨0x26, .pc32, "__stdout_FILE", 36⟩, ⟨0x2d, .pc32, "__stdout_FILE", 28⟩,
    ⟨0x3a, .pc32, "__stdout_FILE", 36⟩, ⟨0x44, .pc32, "__stdout_FILE", 136⟩,
    ⟨0x66, .pc32, "__stdout_FILE", 136⟩, ⟨0x7a, .pc32, "__stdout_FILE", (-4)⟩,
    ⟨0x7f, .plt32, "__lockfile", (-4)⟩, ⟨0x8b, .pc32, "__stdout_FILE", (-4)⟩,
    ⟨0x90, .plt32, "__overflow", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x5 (.node 0x16 (.node 0x3e (.node 0x77 .nil .nil) .nil)
    (.node 0x60 (.node 0x99 .nil .nil) .nil)) (.node 0x2a (.node 0x4e (.node 0x88 .nil .nil) .nil)
    (.node 0x70 .nil .nil))) (.node 0x12 (.node 0x21 (.node 0x42 (.node 0x83 .nil .nil) .nil)
    (.node 0x6a (.node 0xa1 .nil .nil) .nil)) (.node 0x33 (.node 0x56 (.node 0x94 .nil .nil) .nil)
    (.node 0x75 .nil .nil)))) (.node 0x3 (.node 0xa (.node 0x1a (.node 0x40
    (.node 0x7e .nil .nil) .nil) (.node 0x63 (.node 0x9c .nil .nil) .nil)) (.node 0x31 (.node 0x50
    (.node 0x8f .nil .nil) .nil) (.node 0x72 .nil .nil))) (.node 0x14 (.node 0x23 (.node 0x48
    (.node 0x85 .nil .nil) .nil) (.node 0x6c (.node 0xa3 .nil .nil) .nil)) (.node 0x37 (.node 0x5b
    (.node 0x97 .nil .nil) .nil) (.node 0x76 .nil .nil)))))
  firsts := (.node 0x0 (.node 0x7 (.node 0xd (.node 0x1a (.node 0x2a .nil .nil) .nil)
    (.node 0x22 .nil .nil)) (.node 0x14 (.node 0x1f .nil .nil) (.node 0x27 .nil .nil))) (.node 0xa
    (.node 0x10 (.node 0x1c .nil .nil) (.node 0x25 .nil .nil)) (.node 0x19 (.node 0x21 .nil .nil)
    (.node 0x29 .nil .nil))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 1] (.node [2, 2, 1] (.node [2, 1, 1] (.node [2, 1]
    (.node [0] .nil .nil) .nil) (.node [2, 2, 3] .nil .nil)) (.node [2, 2, 2, 2, 2]
    (.node [2, 3] .nil .nil) (.node [2, 2] .nil .nil))) (.node [2, 2, 1] (.node [2, 2, 3, 1]
    (.node [2, 3, 3] .nil .nil) (.node [2, 0] .nil .nil)) (.node [0] (.node [0] .nil .nil)
    (.node [0] .nil .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffa (.node 0x6dff81ffc0feff (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc0fff7
    (.node 0x6dff81ffc0fff6 .nil .nil) .nil) (.node 0x6dff81ffc0ff3f .nil .nil))
    (.node 0x6dff81ffc0f530 (.node 0x6dff81ffc0ff7f .nil .nil)
    (.node 0x6dff81ffc0f7b4 .nil .nil))) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fff2
    (.node 0x6dff81ffc0fff6 .nil .nil) (.node 0x6dff81ffc0fef3 .nil .nil)) (.node 0x6dff81ffc0f7f5
    (.node 0x6dff81ffc0feff .nil .nil) (.node 0x6dff81ffc0f7f5 .nil .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b15 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 8, RegMap.args (entryMap (live 15)) 55⟩)

@[cfg_block] noncomputable def b14 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 14)) 55⟩ { target := .local 15, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (movR64R64Effect (π.pc code 39) 0 9) (EffectPart.reads (.reg (.gpr 0)) [.gpr 9] []) (.reg (.gpr 0))) #v[9]
    (.letOp (n := 56) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (movR64R64Effect (π.pc code 39) 0 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 57) (.out (π.pc code 40) (movR32Imm32Effect (π.pc code 40) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (movR32Imm32Effect (π.pc code 40) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 14, RegMap.args [(0, 55), (2, 2), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 37) (movR32R32Effect (π.pc code 37) 3 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (movR32R32Effect (π.pc code 37) 3 8 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 34) (movR32R32Effect (π.pc code 34) 3 6 8) (EffectPart.reads (.reg (.gpr 6)) [.gpr 8] []) (.reg (.gpr 6))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (movR32R32Effect (π.pc code 34) 3 6 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 35) (leaR64Effect (π.pc code 35) 7 (.rip (π.rel32 code 9))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (leaR64Effect (π.pc code 35) 7 (.rip (π.rel32 code 9))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 36) (callEffect (fun _ => (π.sym "__overflow")) (π.pc code 37)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 36) (ForAllInputs (DataPushPre (π.pc code 36))) (callEffect (fun _ => (π.sym "__overflow")) (π.pc code 37)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 37⟩) #v[]
    (.terminate (.call ⟨.fn "__overflow", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 12, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b10 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 1, RegMap.args (entryMap (live 10)) 55⟩)

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (leaR64Effect (π.pc code 31) 7 (.rip (π.rel32 code 7))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (leaR64Effect (π.pc code 31) 7 (.rip (π.rel32 code 7))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 32) (callEffect (fun _ => (π.sym "__lockfile")) (π.pc code 33)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 32) (ForAllInputs (DataPushPre (π.pc code 32))) (callEffect (fun _ => (π.sym "__lockfile")) (π.pc code 33)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 33⟩) #v[]
    (.terminate (.call ⟨.fn "__lockfile", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 10, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 28) (movR32R32Effect (π.pc code 28) 3 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (movR32R32Effect (π.pc code 28) 3 0 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 29) (popR64Effect (π.pc code 29) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 58) (.out (π.pc code 29) (popR64Effect (π.pc code 29) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 29) (ForAllInputs (DataPopPre (π.pc code 29))) (popR64Effect (π.pc code 29) 1 3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.out (π.pc code 30) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[58]
    (.letOp (n := 61) (.out (π.pc code 30) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 30) (ForAllInputs (DataRetPre (π.pc code 30))) (retEffect) (Reg.operands [.gpr 4] [])) #v[58]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 57), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63) (some ⟨60, by decide⟩))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 26) (cmpR64Imm8Effect (π.pc code 26) 0 0xda) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (cmpR64Imm8Effect (π.pc code 26) 0 0xda) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b6 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 6)) 55⟩ { target := .local 7, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (movR32Imm32Effect (π.pc code 20) 6 9 0xca) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR32Imm32Effect (π.pc code 20) 6 9 0xca) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 21) (movR32Imm32Effect (π.pc code 21) 5 6 0x81) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR32Imm32Effect (π.pc code 21) 5 6 0x81) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 22) (movR32Imm32Effect (π.pc code 22) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR32Imm32Effect (π.pc code 22) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 23) (movR64R64Effect (π.pc code 23) 0 9) (EffectPart.reads (.reg (.gpr 0)) [.gpr 9] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (movR64R64Effect (π.pc code 23) 0 9) (Reg.operands [.gpr 9] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 24) (leaR64Effect (π.pc code 24) 7 (.rip (π.rel32 code 6))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (leaR64Effect (π.pc code 24) 7 (.rip (π.rel32 code 6))) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 61), (2, 59), (4, 4), (5, 5), (6, 57), (7, 63), (8, 8), (9, 55), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 16) (xorR32R32Effect (π.pc code 16) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (xorR32R32Effect (π.pc code 16) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 17) (xchgMREffect (π.pc code 17) 6 32 2 (.rip (π.rel32 code 5))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 17) (ForAllInputs (DataLockedRmwPre (π.pc code 17) (fun s => AddrMode.addr (.rip (π.rel32 code 5)) s ((π.pc code 17) + BitVec.ofNat 64 6)) 4)) (xchgMREffect (π.pc code 17) 6 32 2 (.rip (π.rel32 code 5))) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 18) (andR32Imm32Effect (π.pc code 18) 6 2 0x40000000) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.out (π.pc code 18) (andR32Imm32Effect (π.pc code 18) 6 2 0x40000000) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (andR32Imm32Effect (π.pc code 18) 6 2 0x40000000) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 62) (.pure (condOp 4)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 8, RegMap.args [(1, 1), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 5, RegMap.args [(1, 1), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (leaR64Effect (π.pc code 13) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (leaR64Effect (π.pc code 13) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 14) (ForAllInputs (DataStorePre (π.pc code 14) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 14) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 14) 2 (.rip (π.rel32 code 4))) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 15) (ForAllInputs (DataStorePre (π.pc code 15) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 15) + BitVec.ofNat 64 2)) 1)) (movM8R8Effect (π.pc code 15) 2 3 (.base 0 .none)) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (movR64M64Effect (π.pc code 10) 0 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 10) (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 10) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 10) 0 (.rip (π.rel32 code 2))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 11) (cmpR64M64Effect (π.pc code 11) 0 (.rip (π.rel32 code 3))) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 11) (ForAllInputs (DataLoadPre (π.pc code 11) (fun s => AddrMode.addr (.rip (π.rel32 code 3)) s ((π.pc code 11) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 11) 0 (.rip (π.rel32 code 3))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 11, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 3, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 7) (movzxR32R8Effect (π.pc code 7) 4 8 3) (EffectPart.reads (.reg (.gpr 8)) [.gpr 3] []) (.reg (.gpr 8))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movzxR32R8Effect (π.pc code 7) 4 8 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 8) (cmpR32M32Effect (π.pc code 8) 7 8 (.rip (π.rel32 code 1))) (EffectPart.reads (.flag .ZF) [.gpr 8] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 8) (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 8) + BitVec.ofNat 64 7)) 4)) (cmpR32M32Effect (π.pc code 8) 7 8 (.rip (π.rel32 code 1))) (Reg.operands [.gpr 8] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 57) (.out (π.pc code 1) (xorR32R32Effect (π.pc code 1) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (xorR32R32Effect (π.pc code 1) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 2) (movR32R32Effect (π.pc code 2) 2 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR32R32Effect (π.pc code 2) 2 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.out (π.pc code 3) (movR32Imm32Effect (π.pc code 3) 5 2 0x3fffffff) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR32Imm32Effect (π.pc code 3) 5 2 0x3fffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 4) (cmpxchgMRAtEffect (π.pc code 4) 8 32 2 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[61, 57]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataLockedRmwPre (π.pc code 4) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 4) + BitVec.ofNat 64 8)) 4)) (cmpxchgMRAtEffect (π.pc code 4) 8 32 2 (.rip (π.rel32 code 0))) (Reg.operands [.gpr 2, .gpr 0] [])) #v[61, 57]
    (.letOp (n := 65) (.out (π.pc code 5) (testR32R32Effect (π.pc code 5) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[63, 63]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (testR32R32Effect (π.pc code 5) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[63, 63]
    (.letOp (n := 67) (.pure (condOp 5)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 9, RegMap.args [(0, 63), (1, 1), (2, 61), (3, 59), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 1, RegMap.args [(0, 63), (1, 1), (2, 61), (3, 59), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) .nil .nil) .nil) (.node
    (b11 π) .nil .nil)) (.node (b5 π) (.node (b9 π) .nil .nil) (.node (b13 π) .nil .nil))) (.node
    (b2 π) (.node (b4 π) (.node (b8 π) .nil .nil) (.node (b12 π) .nil .nil)) (.node (b6 π) (.node
    (b10 π) .nil .nil) (.node (b14 π) .nil .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"locking_putc.constprop.0", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x408e2f : Nat := 0
noncomputable abbrev block_0x408e45 : Nat := 1
noncomputable abbrev block_0x408e52 : Nat := 2
noncomputable abbrev block_0x408e62 : Nat := 3
noncomputable abbrev block_0x408e6f : Nat := 4
noncomputable abbrev block_0x408e7f : Nat := 5
noncomputable abbrev block_0x408e99 : Nat := 6
noncomputable abbrev block_0x408e9b : Nat := 7
noncomputable abbrev block_0x408ea1 : Nat := 8
noncomputable abbrev block_0x408ea6 : Nat := 9
noncomputable abbrev block_0x408eb2 : Nat := 10
noncomputable abbrev block_0x408eb4 : Nat := 11
noncomputable abbrev block_0x408ec3 : Nat := 12
noncomputable abbrev block_0x408ec8 : Nat := 13
noncomputable abbrev block_0x408ed0 : Nat := 14
noncomputable abbrev block_0x408ed2 : Nat := 15

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 16 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 16 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.locking_putc_constprop_0
