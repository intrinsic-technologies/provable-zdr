/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Stos
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.Lift.Rep
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.vsnprintf

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x48, 0x81, 0xEC, 0x18, 0x01, 0x00, 0x00, 0x49, 0x89, 0xD1, 0x48, 0x89, 0xCA, 0x4C, 0x8D, 0x44,
    0x24, 0x0F, 0x48, 0x85, 0xF6, 0x74, 0x07, 0x49, 0x89, 0xF8, 0x48, 0x83, 0xEE, 0x01, 0x48, 0x8D,
    0x7C, 0x24, 0x20, 0x31, 0xC0, 0xB9, 0x1D, 0x00, 0x00, 0x00, 0x41, 0xC6, 0x00, 0x00, 0xF3, 0x48,
    0xAB, 0x48, 0x89, 0x74, 0x24, 0x18, 0x48, 0x8D, 0x7C, 0x24, 0x20, 0x4C, 0x89, 0xCE, 0x48, 0x8D,
    0x05, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x89, 0x44, 0x24, 0x10, 0x48, 0x89, 0x44, 0x24, 0x68, 0x48,
    0x8D, 0x44, 0x24, 0x0E, 0x48, 0x89, 0x44, 0x24, 0x78, 0x48, 0x8B, 0x05, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x89, 0x84, 0x24, 0xAC, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x44, 0x24, 0x10, 0x48, 0x89, 0x84,
    0x24, 0xB8, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x81, 0xC4, 0x18, 0x01, 0x00,
    0x00, 0xC3]
  instrs := [(0x0, 7), (0x7, 3), (0xa, 3), (0xd, 5), (0x12, 3), (0x15, 2), (0x17, 3), (0x1a, 4),
    (0x1e, 5), (0x23, 2), (0x25, 5), (0x2a, 4), (0x2e, 3), (0x31, 5), (0x36, 5), (0x3b, 3),
    (0x3e, 7), (0x45, 5), (0x4a, 5), (0x4f, 5), (0x54, 5), (0x59, 7), (0x60, 8), (0x68, 5),
    (0x6d, 8), (0x75, 5), (0x7a, 7), (0x81, 1)]
  relocs := [⟨0x41, .pc32, "sn_write", (-4)⟩, ⟨0x5c, .pc32, ".rodata", 2180⟩,
    ⟨0x76, .plt32, "vfprintf", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x7 (.node 0xd (.node 0x1a (.node 0x3b .nil .nil)
    (.node 0x68 .nil .nil)) (.node 0x2a (.node 0x4f .nil .nil) (.node 0x81 .nil .nil)))
    (.node 0x15 (.node 0x23 (.node 0x45 .nil .nil) (.node 0x75 .nil .nil)) (.node 0x31
    (.node 0x59 .nil .nil) .nil))) (.node 0xa (.node 0x12 (.node 0x1e (.node 0x3e .nil .nil)
    (.node 0x6d .nil .nil)) (.node 0x2e (.node 0x54 .nil .nil) .nil)) (.node 0x17 (.node 0x25
    (.node 0x4a .nil .nil) (.node 0x7a .nil .nil)) (.node 0x36 (.node 0x60 .nil .nil) .nil))))
  firsts := (.node 0x0 (.node 0x6 (.node 0xc .nil .nil) (.node 0x1a .nil .nil)) (.node 0x8
    (.node 0xd .nil .nil) .nil))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 1] (.node [2, 2] (.node [4] .nil .nil) (.node [2, 3] .nil .nil))
    (.node [2, 2, 2, 1] (.node [1, 2, 2, 2, 1, 1, 2, 1, 2, 1, 2, 1, 3] .nil .nil) .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fcfe (.node 0x6dff81ffc0fefc (.node 0x6dff81ffc0ffff .nil .nil)
    (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x6dff81ffc0ff7c
    (.node 0x6dff81ffc0ff7e .nil .nil) .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 26) (addR64Imm32Effect (π.pc code 26) 4 0x118) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (addR64Imm32Effect (π.pc code 26) 4 0x118) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 27) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 27) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 27) (ForAllInputs (DataRetPre (π.pc code 27))) (retEffect) (Reg.operands [.gpr 4] [])) #v[55]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 13) (ForAllInputs (DataStorePre (π.pc code 13) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 13) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 13) 6 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.letOp (n := 56) (.out (π.pc code 14) (leaR64Effect (π.pc code 14) 7 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (leaR64Effect (π.pc code 14) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 15) (movR64R64Effect (π.pc code 15) 6 9) (EffectPart.reads (.reg (.gpr 6)) [.gpr 9] []) (.reg (.gpr 6))) #v[9]
    (.letOp (n := 59) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR64R64Effect (π.pc code 15) 6 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 60) (.out (π.pc code 16) (leaR64Effect (π.pc code 16) 0 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 61) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (leaR64Effect (π.pc code 16) 0 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.exec (π.pc code 17) (ForAllInputs (DataStorePre (π.pc code 17) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 17) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 17) 8 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 8, .gpr 4] [])) #v[8, 4]
    (.letOp (n := 63) (.exec (π.pc code 18) (ForAllInputs (DataStorePre (π.pc code 18) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x68)) s ((π.pc code 18) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 18) 0 (.sib 4 none 0 (.d8 0x68))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[60, 4]
    (.letOp (n := 64) (.out (π.pc code 19) (leaR64Effect (π.pc code 19) 0 (.sib 4 none 0 (.d8 0xe))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (leaR64Effect (π.pc code 19) 0 (.sib 4 none 0 (.d8 0xe))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 20) (ForAllInputs (DataStorePre (π.pc code 20) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s ((π.pc code 20) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 20) 0 (.sib 4 none 0 (.d8 0x78))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[64, 4]
    (.letOp (n := 67) (.out (π.pc code 21) (movR64M64Effect (π.pc code 21) 0 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 21) (ForAllInputs (DataLoadPre (π.pc code 21) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 21) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 21) 0 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.exec (π.pc code 22) (ForAllInputs (DataStorePre (π.pc code 22) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xac)) s ((π.pc code 22) + BitVec.ofNat 64 8)) 8)) (movM64R64Effect (π.pc code 22) 0 (.sib 4 none 0 (.d32 0xac))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[67, 4]
    (.letOp (n := 70) (.out (π.pc code 23) (leaR64Effect (π.pc code 23) 0 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 71) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (leaR64Effect (π.pc code 23) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 72) (.exec (π.pc code 24) (ForAllInputs (DataStorePre (π.pc code 24) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb8)) s ((π.pc code 24) + BitVec.ofNat 64 8)) 8)) (movM64R64Effect (π.pc code 24) 0 (.sib 4 none 0 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[70, 4]
    (.letOp (n := 73) (.out (π.pc code 25) (callEffect (fun _ => (π.sym "vfprintf")) (π.pc code 26)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 74) (.exec (π.pc code 25) (ForAllInputs (DataPushPre (π.pc code 25))) (callEffect (fun _ => (π.sym "vfprintf")) (π.pc code 26)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 75) (.const ⟨64, π.pc code 26⟩) #v[]
    (.terminate (.call ⟨.fn "vfprintf", RegMap.args [(0, 70), (1, 1), (2, 2), (3, 3), (4, 73), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ { target := .local 5, kept := #v[], arity := rfl, guard := some (Fin.last 75) }))))))))))))))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (repStosStepEffect 64 (π.pc code 12) 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 7))) #v[0, 7, 1, 22]
    (.letOp (n := 56) (.out (π.pc code 12) (repStosStepEffect 64 (π.pc code 12) 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 1))) #v[0, 7, 1, 22]
    (.letOp (n := 57) (.exec (π.pc code 12) (ForAllInputs (RepStosStepPre (π.pc code 12) 8)) (repStosStepEffect 64 (π.pc code 12) 3) (Reg.operands [.gpr 0, .gpr 7, .gpr 1, .df] [])) #v[0, 7, 1, 22]
    (.letOp (n := 58) (.pure nonzeroOp) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 3, RegMap.args [(0, 0), (1, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (leaR64Effect (π.pc code 8) 7 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (leaR64Effect (π.pc code 8) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 9) (xorR32R32Effect (π.pc code 9) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (xorR32R32Effect (π.pc code 9) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 10) (movR32Imm32Effect (π.pc code 10) 5 1 0x1d) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (movR32Imm32Effect (π.pc code 10) 5 1 0x1d) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.exec (π.pc code 11) (ForAllInputs (DataStorePre (π.pc code 11) (fun s => AddrMode.addr (.base 8 .none) s ((π.pc code 11) + BitVec.ofNat 64 4)) 1)) (movM8Imm8RexEffect (π.pc code 11) (.base 8 .none) 0x0) (Reg.operands [.gpr 8] [])) #v[8]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 57), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 8 7) (EffectPart.reads (.reg (.gpr 8)) [.gpr 7] []) (.reg (.gpr 8))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 8 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 7) (subR64Imm8Effect (π.pc code 7) 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (subR64Imm8Effect (π.pc code 7) 6 0x1) (Reg.operands [.gpr 6] [])) #v[6]
    (.terminate (.br ⟨.local 2, RegMap.args [(2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (subR64Imm32Effect (π.pc code 0) 4 0x118) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (subR64Imm32Effect (π.pc code 0) 4 0x118) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 9 2) (EffectPart.reads (.reg (.gpr 9)) [.gpr 2] []) (.reg (.gpr 9))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 9 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[1]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 2 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 61) (.out (π.pc code 3) (leaR64Effect (π.pc code 3) 8 (.sib 4 none 0 (.d8 0xf))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (leaR64Effect (π.pc code 3) 8 (.sib 4 none 0 (.d8 0xf))) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 4) (testR64R64Effect (π.pc code 4) 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (testR64R64Effect (π.pc code 4) 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.letOp (n := 65) (.pure (condOp 4)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 2, RegMap.args [(1, 1), (2, 59), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 61), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 1, RegMap.args [(1, 1), (2, 59), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 61), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) (.node (b5 π) .nil .nil)) (.node (b2 π)
    (.node (b4 π) .nil .nil) .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"vsnprintf", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x410232 : Nat := 0
noncomputable abbrev block_0x410249 : Nat := 1
noncomputable abbrev block_0x410250 : Nat := 2
noncomputable abbrev block_0x410260 : Nat := 3
noncomputable abbrev block_0x410263 : Nat := 4
noncomputable abbrev block_0x4102ac : Nat := 5

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 6 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 6 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.vsnprintf
