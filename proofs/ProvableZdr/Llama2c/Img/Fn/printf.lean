/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.MovapsStore
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.printf

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x48, 0x81, 0xEC, 0xD8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x74, 0x24, 0x28, 0x48, 0x89, 0x54, 0x24,
    0x30, 0x48, 0x89, 0x4C, 0x24, 0x38, 0x4C, 0x89, 0x44, 0x24, 0x40, 0x4C, 0x89, 0x4C, 0x24, 0x48,
    0x84, 0xC0, 0x74, 0x37, 0x0F, 0x29, 0x44, 0x24, 0x50, 0x0F, 0x29, 0x4C, 0x24, 0x60, 0x0F, 0x29,
    0x54, 0x24, 0x70, 0x0F, 0x29, 0x9C, 0x24, 0x80, 0x00, 0x00, 0x00, 0x0F, 0x29, 0xA4, 0x24, 0x90,
    0x00, 0x00, 0x00, 0x0F, 0x29, 0xAC, 0x24, 0xA0, 0x00, 0x00, 0x00, 0x0F, 0x29, 0xB4, 0x24, 0xB0,
    0x00, 0x00, 0x00, 0x0F, 0x29, 0xBC, 0x24, 0xC0, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x84, 0x24, 0xE0,
    0x00, 0x00, 0x00, 0x48, 0x8D, 0x54, 0x24, 0x08, 0x48, 0x89, 0xFE, 0xC7, 0x44, 0x24, 0x08, 0x08,
    0x00, 0x00, 0x00, 0x48, 0x89, 0x44, 0x24, 0x10, 0x48, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x8D, 0x44, 0x24, 0x20, 0xC7, 0x44, 0x24, 0x0C, 0x30, 0x00, 0x00, 0x00, 0x48, 0x89, 0x44, 0x24,
    0x18, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x81, 0xC4, 0xD8, 0x00, 0x00, 0x00, 0xC3]
  instrs := [(0x0, 7), (0x7, 5), (0xc, 5), (0x11, 5), (0x16, 5), (0x1b, 5), (0x20, 2), (0x22, 2),
    (0x24, 5), (0x29, 5), (0x2e, 5), (0x33, 8), (0x3b, 8), (0x43, 8), (0x4b, 8), (0x53, 8),
    (0x5b, 8), (0x63, 5), (0x68, 3), (0x6b, 8), (0x73, 5), (0x78, 7), (0x7f, 5), (0x84, 8),
    (0x8c, 5), (0x91, 5), (0x96, 7), (0x9d, 1)]
  relocs := [⟨0x7b, .pc32, "__stdout_FILE", (-4)⟩, ⟨0x92, .plt32, "vfprintf", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x7 (.node 0x11 (.node 0x22 (.node 0x53 .nil .nil)
    (.node 0x84 .nil .nil)) (.node 0x33 (.node 0x6b .nil .nil) (.node 0x9d .nil .nil)))
    (.node 0x1b (.node 0x29 (.node 0x63 .nil .nil) (.node 0x91 .nil .nil)) (.node 0x43
    (.node 0x78 .nil .nil) .nil))) (.node 0xc (.node 0x16 (.node 0x24 (.node 0x5b .nil .nil)
    (.node 0x8c .nil .nil)) (.node 0x3b (.node 0x73 .nil .nil) .nil)) (.node 0x20 (.node 0x2e
    (.node 0x68 .nil .nil) (.node 0x96 .nil .nil)) (.node 0x4b (.node 0x7f .nil .nil) .nil))))
  firsts := (.node 0x0 (.node 0x8 (.node 0x1a .nil .nil) .nil) (.node 0x10 .nil .nil))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 1, 1, 1, 1, 1, 2, 1] (.node [1, 1, 1, 1, 1, 1, 1, 1] (.node [2, 3] .nil .nil) .nil)
    (.node [2, 2, 2, 1, 1, 2, 2, 1, 1, 3] .nil .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffba (.node 0x6dff81ffc0ffff .nil .nil) .nil)
    (.node 0x6dff81ffc0ffba .nil .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 26) (addR64Imm32Effect (π.pc code 26) 4 0xd8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (addR64Imm32Effect (π.pc code 26) 4 0xd8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 27) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 27) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 27) (ForAllInputs (DataRetPre (π.pc code 27))) (retEffect) (Reg.operands [.gpr 4] [])) #v[55]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 16) (leaR64Effect (π.pc code 16) 0 (.sib 4 none 0 (.d32 0xe0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (leaR64Effect (π.pc code 16) 0 (.sib 4 none 0 (.d32 0xe0))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 17) (leaR64Effect (π.pc code 17) 2 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (leaR64Effect (π.pc code 17) 2 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 18) (movR64R64Effect (π.pc code 18) 6 7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (movR64R64Effect (π.pc code 18) 6 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.exec (π.pc code 19) (ForAllInputs (DataStorePre (π.pc code 19) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 19) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 19) 8 (.sib 4 none 0 (.d8 0x8)) 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 20) (ForAllInputs (DataStorePre (π.pc code 20) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 20) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 20) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 63) (.out (π.pc code 21) (leaR64Effect (π.pc code 21) 7 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (leaR64Effect (π.pc code 21) 7 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 22) (leaR64Effect (π.pc code 22) 0 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (leaR64Effect (π.pc code 22) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.exec (π.pc code 23) (ForAllInputs (DataStorePre (π.pc code 23) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 23) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 23) 8 (.sib 4 none 0 (.d8 0xc)) 0x30) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 24) (ForAllInputs (DataStorePre (π.pc code 24) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 24) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 24) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[65, 4]
    (.letOp (n := 69) (.out (π.pc code 25) (callEffect (fun _ => (π.sym "vfprintf")) (π.pc code 26)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 70) (.exec (π.pc code 25) (ForAllInputs (DataPushPre (π.pc code 25))) (callEffect (fun _ => (π.sym "vfprintf")) (π.pc code 26)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 71) (.const ⟨64, π.pc code 26⟩) #v[]
    (.terminate (.call ⟨.fn "vfprintf", RegMap.args [(0, 65), (1, 1), (2, 57), (3, 3), (4, 69), (5, 5), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 71) }))))))))))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 8) (ForAllInputs (DataAlignedStorePre (π.pc code 8) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x50)) s ((π.pc code 8) + BitVec.ofNat 64 5)) 16 16)) (movapsM128XmmEffect (π.pc code 8) 5 0 (.sib 4 none 0 (.d8 0x50))) (Reg.operands [.xmm 0, .gpr 4] [])) #v[23, 4]
    (.letOp (n := 56) (.exec (π.pc code 9) (ForAllInputs (DataAlignedStorePre (π.pc code 9) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x60)) s ((π.pc code 9) + BitVec.ofNat 64 5)) 16 16)) (movapsM128XmmEffect (π.pc code 9) 5 1 (.sib 4 none 0 (.d8 0x60))) (Reg.operands [.xmm 1, .gpr 4] [])) #v[24, 4]
    (.letOp (n := 57) (.exec (π.pc code 10) (ForAllInputs (DataAlignedStorePre (π.pc code 10) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 10) + BitVec.ofNat 64 5)) 16 16)) (movapsM128XmmEffect (π.pc code 10) 5 2 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.xmm 2, .gpr 4] [])) #v[25, 4]
    (.letOp (n := 58) (.exec (π.pc code 11) (ForAllInputs (DataAlignedStorePre (π.pc code 11) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s ((π.pc code 11) + BitVec.ofNat 64 8)) 16 16)) (movapsM128XmmEffect (π.pc code 11) 8 3 (.sib 4 none 0 (.d32 0x80))) (Reg.operands [.xmm 3, .gpr 4] [])) #v[26, 4]
    (.letOp (n := 59) (.exec (π.pc code 12) (ForAllInputs (DataAlignedStorePre (π.pc code 12) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s ((π.pc code 12) + BitVec.ofNat 64 8)) 16 16)) (movapsM128XmmEffect (π.pc code 12) 8 4 (.sib 4 none 0 (.d32 0x90))) (Reg.operands [.xmm 4, .gpr 4] [])) #v[27, 4]
    (.letOp (n := 60) (.exec (π.pc code 13) (ForAllInputs (DataAlignedStorePre (π.pc code 13) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa0)) s ((π.pc code 13) + BitVec.ofNat 64 8)) 16 16)) (movapsM128XmmEffect (π.pc code 13) 8 5 (.sib 4 none 0 (.d32 0xa0))) (Reg.operands [.xmm 5, .gpr 4] [])) #v[28, 4]
    (.letOp (n := 61) (.exec (π.pc code 14) (ForAllInputs (DataAlignedStorePre (π.pc code 14) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb0)) s ((π.pc code 14) + BitVec.ofNat 64 8)) 16 16)) (movapsM128XmmEffect (π.pc code 14) 8 6 (.sib 4 none 0 (.d32 0xb0))) (Reg.operands [.xmm 6, .gpr 4] [])) #v[29, 4]
    (.letOp (n := 62) (.exec (π.pc code 15) (ForAllInputs (DataAlignedStorePre (π.pc code 15) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc0)) s ((π.pc code 15) + BitVec.ofNat 64 8)) 16 16)) (movapsM128XmmEffect (π.pc code 15) 8 7 (.sib 4 none 0 (.d32 0xc0))) (Reg.operands [.xmm 7, .gpr 4] [])) #v[30, 4]
    (.terminate (.br ⟨.local 2, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (subR64Imm32Effect (π.pc code 0) 4 0xd8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (subR64Imm32Effect (π.pc code 0) 4 0xd8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 1) (ForAllInputs (DataStorePre (π.pc code 1) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 1) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 1) 6 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 55]
    (.letOp (n := 58) (.exec (π.pc code 2) (ForAllInputs (DataStorePre (π.pc code 2) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 2) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 2) 2 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 55]
    (.letOp (n := 59) (.exec (π.pc code 3) (ForAllInputs (DataStorePre (π.pc code 3) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 3) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 3) 1 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 55]
    (.letOp (n := 60) (.exec (π.pc code 4) (ForAllInputs (DataStorePre (π.pc code 4) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 4) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 4) 8 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 8, .gpr 4] [])) #v[8, 55]
    (.letOp (n := 61) (.exec (π.pc code 5) (ForAllInputs (DataStorePre (π.pc code 5) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 5) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 5) 9 (.sib 4 none 0 (.d8 0x48))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 55]
    (.letOp (n := 62) (.out (π.pc code 6) (testR8R8Effect (π.pc code 6) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 63) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (testR8R8Effect (π.pc code 6) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 64) (.pure (condOp 4)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) .nil) (.node (b2 π) .nil .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"printf", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x408d91 : Nat := 0
noncomputable abbrev block_0x408db5 : Nat := 1
noncomputable abbrev block_0x408dec : Nat := 2
noncomputable abbrev block_0x408e27 : Nat := 3

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 4 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 4 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.printf
