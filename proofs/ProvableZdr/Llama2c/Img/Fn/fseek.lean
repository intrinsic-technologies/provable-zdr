/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.fseek

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x54, 0x55, 0x53, 0x48, 0x89, 0xFB, 0x48, 0x83, 0xEC, 0x10, 0x8B, 0x87, 0x8C, 0x00, 0x00,
    0x00, 0x85, 0xC0, 0x79, 0x0D, 0x48, 0x83, 0xC4, 0x10, 0x5B, 0x5D, 0x41, 0x5C, 0xE9, 0x00, 0x00,
    0x00, 0x00, 0x89, 0x54, 0x24, 0x0C, 0x48, 0x89, 0x34, 0x24, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x8B,
    0x54, 0x24, 0x0C, 0x48, 0x8B, 0x34, 0x24, 0x48, 0x89, 0xDF, 0x41, 0x89, 0xC4, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x89, 0xC5, 0x45, 0x85, 0xE4, 0x74, 0x08, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x48, 0x83, 0xC4, 0x10, 0x89, 0xE8, 0x5B, 0x5D, 0x41, 0x5C, 0xC3]
  instrs := [(0x0, 2), (0x2, 1), (0x3, 1), (0x4, 3), (0x7, 4), (0xb, 6), (0x11, 2), (0x13, 2),
    (0x15, 4), (0x19, 1), (0x1a, 1), (0x1b, 2), (0x1d, 5), (0x22, 4), (0x26, 4), (0x2a, 5),
    (0x2f, 4), (0x33, 4), (0x37, 3), (0x3a, 3), (0x3d, 5), (0x42, 2), (0x44, 3), (0x47, 2),
    (0x49, 3), (0x4c, 5), (0x51, 4), (0x55, 2), (0x57, 1), (0x58, 1), (0x59, 2), (0x5b, 1)]
  relocs := [⟨0x1e, .plt32, "__fseeko_unlocked", (-4)⟩, ⟨0x2b, .plt32, "__lockfile", (-4)⟩,
    ⟨0x3e, .plt32, "__fseeko_unlocked", (-4)⟩, ⟨0x4d, .plt32, "__unlockfile", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x4 (.node 0x13 (.node 0x2a (.node 0x5b .nil .nil) .nil)
    (.node 0x47 .nil .nil)) (.node 0x1b (.node 0x3a .nil .nil) (.node 0x55 .nil .nil))) (.node 0xb
    (.node 0x19 (.node 0x33 .nil .nil) (.node 0x4c .nil .nil)) (.node 0x22 (.node 0x42 .nil .nil)
    (.node 0x58 .nil .nil)))) (.node 0x3 (.node 0x7 (.node 0x15 (.node 0x2f .nil .nil)
    (.node 0x49 .nil .nil)) (.node 0x1d (.node 0x3d .nil .nil) (.node 0x57 .nil .nil)))
    (.node 0x11 (.node 0x1a (.node 0x37 .nil .nil) (.node 0x51 .nil .nil)) (.node 0x26
    (.node 0x44 .nil .nil) (.node 0x59 .nil .nil)))))
  firsts := (.node 0x0 (.node 0x8 (.node 0x10 .nil .nil) (.node 0x18 .nil .nil)) (.node 0xd
    (.node 0x15 .nil .nil) (.node 0x1a .nil .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 1] (.node [2, 3, 3, 3, 0] (.node [2, 2, 2, 2, 3] .nil .nil)
    (.node [2, 3] .nil .nil)) (.node [1, 1, 3] (.node [2, 2, 1] .nil .nil)
    (.node [2, 2, 3, 3, 3, 3] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0efd7 (.node 0x6dff81ffc0ef3b .nil .nil)
    (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffdf .nil .nil)
    (.node 0x6dff81ffc0eff6 .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 26) (addR64Imm8Effect (π.pc code 26) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (addR64Imm8Effect (π.pc code 26) 4 0x10) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 27) (movR32R32Effect (π.pc code 27) 2 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (movR32R32Effect (π.pc code 27) 2 0 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 28) (popR64Effect (π.pc code 28) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 28) (popR64Effect (π.pc code 28) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 28) (ForAllInputs (DataPopPre (π.pc code 28))) (popR64Effect (π.pc code 28) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 62) (.out (π.pc code 29) (popR64Effect (π.pc code 29) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 29) (popR64Effect (π.pc code 29) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 29) (ForAllInputs (DataPopPre (π.pc code 29))) (popR64Effect (π.pc code 29) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 30) (popR64Effect (π.pc code 30) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[63]
    (.letOp (n := 66) (.out (π.pc code 30) (popR64Effect (π.pc code 30) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 30) (ForAllInputs (DataPopPre (π.pc code 30))) (popR64Effect (π.pc code 30) 2 12) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 68) (.out (π.pc code 31) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[66]
    (.letOp (n := 69) (.out (π.pc code 31) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 31) (ForAllInputs (DataRetPre (π.pc code 31))) (retEffect) (Reg.operands [.gpr 4] [])) #v[66]
    (.terminate (.ret (RegMap.args [(0, 57), (1, 1), (2, 2), (3, 59), (4, 69), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71) (some ⟨68, by decide⟩))))))))))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 24) (movR64R64Effect (π.pc code 24) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (movR64R64Effect (π.pc code 24) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 25) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 26)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 25) (ForAllInputs (DataPushPre (π.pc code 25))) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 26)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 26⟩) #v[]
    (.terminate (.call ⟨.fn "__unlockfile", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 21) (movR32R32Effect (π.pc code 21) 2 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 0] []) (.reg (.gpr 5))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR32R32Effect (π.pc code 21) 2 5 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 22) (testR32R32Effect (π.pc code 22) 3 12 12) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 12] []) (.flag .ZF)) #v[12, 12]
    (.letOp (n := 58) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (testR32R32Effect (π.pc code 22) 3 12 12) (Reg.operands [.gpr 12, .gpr 12] [])) #v[12, 12]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 16) (movR32M32LowEffect (π.pc code 16) 2 (.sib 4 none 0 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 16) (ForAllInputs (DataLoadPre (π.pc code 16) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 16) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 16) 2 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 17) (movR64M64Effect (π.pc code 17) 6 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 17) (ForAllInputs (DataLoadPre (π.pc code 17) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 17) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 17) 6 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 18) (movR64R64Effect (π.pc code 18) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (movR64R64Effect (π.pc code 18) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 19) (movR32R32Effect (π.pc code 19) 3 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 0] []) (.reg (.gpr 12))) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR32R32Effect (π.pc code 19) 3 12 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.out (π.pc code 20) (callEffect (fun _ => (π.sym "__fseeko_unlocked")) (π.pc code 21)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 20) (ForAllInputs (DataPushPre (π.pc code 20))) (callEffect (fun _ => (π.sym "__fseeko_unlocked")) (π.pc code 21)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 21⟩) #v[]
    (.terminate (.call ⟨.fn "__fseeko_unlocked", RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 63), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 4, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 13) (ForAllInputs (DataStorePre (π.pc code 13) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 13) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 13) 2 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 4]
    (.letOp (n := 56) (.exec (π.pc code 14) (ForAllInputs (DataStorePre (π.pc code 14) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 14) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 14) 6 (.sib 4 none 0 .none)) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.letOp (n := 57) (.out (π.pc code 15) (callEffect (fun _ => (π.sym "__lockfile")) (π.pc code 16)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 15) (ForAllInputs (DataPushPre (π.pc code 15))) (callEffect (fun _ => (π.sym "__lockfile")) (π.pc code 16)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 16⟩) #v[]
    (.terminate (.call ⟨.fn "__lockfile", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (addR64Imm8Effect (π.pc code 8) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (addR64Imm8Effect (π.pc code 8) 4 0x10) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 9) (popR64Effect (π.pc code 9) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 9) (popR64Effect (π.pc code 9) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 9) (ForAllInputs (DataPopPre (π.pc code 9))) (popR64Effect (π.pc code 9) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 10) (popR64Effect (π.pc code 10) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 10) (popR64Effect (π.pc code 10) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 10) (ForAllInputs (DataPopPre (π.pc code 10))) (popR64Effect (π.pc code 10) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 11) (popR64Effect (π.pc code 11) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 11) (popR64Effect (π.pc code 11) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 11) (ForAllInputs (DataPopPre (π.pc code 11))) (popR64Effect (π.pc code 11) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.terminate (.br ⟨.fn "__fseeko_unlocked", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 64), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[4, 12]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[4, 12]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[55, 5]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[57, 3]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[57, 3]
    (.letOp (n := 61) (.out (π.pc code 3) (movR64R64Effect (π.pc code 3) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR64R64Effect (π.pc code 3) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 63) (.out (π.pc code 4) (subR64Imm8Effect (π.pc code 4) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (subR64Imm8Effect (π.pc code 4) 4 0x10) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 65) (.out (π.pc code 5) (movR32M32LowEffect (π.pc code 5) 0 (.base 7 (.d32 0x8c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataLoadPre (π.pc code 5) (fun s => AddrMode.addr (.base 7 (.d32 0x8c)) s ((π.pc code 5) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 5) 0 (.base 7 (.d32 0x8c))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 67) (.out (π.pc code 6) (testR32R32Effect (π.pc code 6) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[65, 65]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (testR32R32Effect (π.pc code 6) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[65, 65]
    (.letOp (n := 69) (.pure (condOp 9)) #v[67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 2, RegMap.args [(0, 65), (1, 1), (2, 2), (3, 61), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 1, RegMap.args [(0, 65), (1, 1), (2, 2), (3, 61), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) (.node (b5 π) .nil .nil)) (.node (b2 π)
    (.node (b4 π) .nil .nil) (.node (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"fseek", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x408adf : Nat := 0
noncomputable abbrev block_0x408af4 : Nat := 1
noncomputable abbrev block_0x408b01 : Nat := 2
noncomputable abbrev block_0x408b0e : Nat := 3
noncomputable abbrev block_0x408b21 : Nat := 4
noncomputable abbrev block_0x408b28 : Nat := 5
noncomputable abbrev block_0x408b30 : Nat := 6

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 7 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 7 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.fseek
