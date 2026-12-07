/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmpxchg
import X86Proofs.Lift.Generated.Footprints.Jmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.cgt_init

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x55, 0x48, 0x89, 0xF5, 0x48, 0x8D, 0x35, 0x00, 0x00, 0x00, 0x00, 0x53, 0x89, 0xFB, 0x48, 0x8D,
    0x3D, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xEC, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89,
    0xC2, 0x48, 0x8D, 0x05, 0x00, 0x00, 0x00, 0x00, 0xF0, 0x48, 0x0F, 0xB1, 0x15, 0x00, 0x00, 0x00,
    0x00, 0x48, 0x85, 0xD2, 0x74, 0x0D, 0x48, 0x83, 0xC4, 0x08, 0x48, 0x89, 0xEE, 0x89, 0xDF, 0x5B,
    0x5D, 0xFF, 0xE2, 0x48, 0x83, 0xC4, 0x08, 0xB8, 0xDA, 0xFF, 0xFF, 0xFF, 0x5B, 0x5D, 0xC3]
  instrs := [(0x0, 1), (0x1, 3), (0x4, 7), (0xb, 1), (0xc, 2), (0xe, 7), (0x15, 4), (0x19, 5),
    (0x1e, 3), (0x21, 7), (0x28, 9), (0x31, 3), (0x34, 2), (0x36, 4), (0x3a, 3), (0x3d, 2),
    (0x3f, 1), (0x40, 1), (0x41, 2), (0x43, 4), (0x47, 5), (0x4c, 1), (0x4d, 1), (0x4e, 1)]
  relocs := [⟨0x7, .pc32, ".rodata", 347⟩, ⟨0x11, .pc32, ".rodata", 368⟩,
    ⟨0x1a, .plt32, "__vdsosym", (-4)⟩, ⟨0x24, .pc32, "cgt_init", (-4)⟩,
    ⟨0x2d, .pc32, "vdso_func", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0xb (.node 0x19 (.node 0x3d .nil .nil)
    (.node 0x4e .nil .nil)) (.node 0x31 (.node 0x43 .nil .nil) .nil)) (.node 0xe (.node 0x21
    (.node 0x40 .nil .nil) .nil) (.node 0x36 (.node 0x4c .nil .nil) .nil))) (.node 0x4 (.node 0xc
    (.node 0x1e (.node 0x3f .nil .nil) .nil) (.node 0x34 (.node 0x47 .nil .nil) .nil)) (.node 0x15
    (.node 0x28 (.node 0x41 .nil .nil) .nil) (.node 0x3a (.node 0x4d .nil .nil) .nil))))
  firsts := (.node 0x0 (.node 0x8 (.node 0x13 .nil .nil) .nil) (.node 0xd .nil .nil))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 3] (.node [2, 2, 1, 2, 1] (.node [2, 2, 3, 3, 3] .nil .nil) .nil)
    (.node [2, 1, 1, 2, 1, 2] .nil .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc0ffd6 .nil .nil) .nil)
    (.node 0x3c .nil .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (addR64Imm8Effect (π.pc code 19) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (addR64Imm8Effect (π.pc code 19) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 20) (movR32Imm32Effect (π.pc code 20) 5 0 0xffffffda) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR32Imm32Effect (π.pc code 20) 5 0 0xffffffda) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 21) (popR64Effect (π.pc code 21) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 21) (popR64Effect (π.pc code 21) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 21) (ForAllInputs (DataPopPre (π.pc code 21))) (popR64Effect (π.pc code 21) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 62) (.out (π.pc code 22) (popR64Effect (π.pc code 22) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 22) (popR64Effect (π.pc code 22) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 22) (ForAllInputs (DataPopPre (π.pc code 22))) (popR64Effect (π.pc code 22) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 23) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[63]
    (.letOp (n := 66) (.out (π.pc code 23) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 23) (ForAllInputs (DataRetPre (π.pc code 23))) (retEffect) (Reg.operands [.gpr 4] [])) #v[63]
    (.terminate (.ret (RegMap.args [(0, 57), (1, 1), (2, 2), (3, 59), (4, 66), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68) (some ⟨65, by decide⟩)))))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (addR64Imm8Effect (π.pc code 13) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (addR64Imm8Effect (π.pc code 13) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (movR64R64Effect (π.pc code 14) 6 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR32R32Effect (π.pc code 15) 2 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 16) (popR64Effect (π.pc code 16) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 16) (ForAllInputs (DataPopPre (π.pc code 16))) (popR64Effect (π.pc code 16) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 17) (ForAllInputs (DataPopPre (π.pc code 17))) (popR64Effect (π.pc code 17) 1 5) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 62) (.out (π.pc code 18) (jmpR64Effect 2) (EffectPart.reads (.target) [.gpr 2] []) (.target)) #v[2]
    (.letOp (n := 63) (.exec (π.pc code 18) (ForAllInputs (DataJmpRegPre (π.pc code 18) 2)) (jmpR64Effect 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.switchBr ⟨62, by decide⟩ (VM.functionEdges π [] (RegMap.args [(2, 2)] 64))))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (movR64R64Effect (π.pc code 8) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR64R64Effect (π.pc code 8) 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 9) (leaR64Effect (π.pc code 9) 0 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (leaR64Effect (π.pc code 9) 0 (.rip (π.rel32 code 3))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.exec (π.pc code 10) (ForAllInputs (DataLockedRmwPre (π.pc code 10) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 10) + BitVec.ofNat 64 9)) 8)) (cmpxchgMRAtEffect (π.pc code 10) 9 64 2 (.rip (π.rel32 code 4))) (Reg.operands [.gpr 2, .gpr 0] [])) #v[55, 57]
    (.letOp (n := 60) (.out (π.pc code 11) (testR64R64Effect (π.pc code 11) 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 61) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (testR64R64Effect (π.pc code 11) 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[55, 55]
    (.letOp (n := 62) (.pure (condOp 4)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 3, RegMap.args [(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 2, RegMap.args [(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[4, 5]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[4, 5]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 5 6) (EffectPart.reads (.reg (.gpr 5)) [.gpr 6] []) (.reg (.gpr 5))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 5 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 2) (leaR64Effect (π.pc code 2) 6 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (leaR64Effect (π.pc code 2) 6 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[55, 3]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 63) (.out (π.pc code 4) (movR32R32Effect (π.pc code 4) 2 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR32R32Effect (π.pc code 4) 2 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 65) (.out (π.pc code 5) (leaR64Effect (π.pc code 5) 7 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (leaR64Effect (π.pc code 5) 7 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.out (π.pc code 6) (subR64Imm8Effect (π.pc code 6) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (subR64Imm8Effect (π.pc code 6) 4 0x8) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 69) (.out (π.pc code 7) (callEffect (fun _ => (π.sym "__vdsosym")) (π.pc code 8)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (callEffect (fun _ => (π.sym "__vdsosym")) (π.pc code 8)) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 71) (.const ⟨64, π.pc code 8⟩) #v[]
    (.terminate (.call ⟨.fn "__vdsosym", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 63), (4, 69), (5, 57), (6, 59), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 71) }))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) .nil) (.node (b2 π) .nil .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"cgt_init", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40c69f : Nat := 0
noncomputable abbrev block_0x40c6bd : Nat := 1
noncomputable abbrev block_0x40c6d5 : Nat := 2
noncomputable abbrev block_0x40c6e2 : Nat := 3

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 4 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 4 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.cgt_init
