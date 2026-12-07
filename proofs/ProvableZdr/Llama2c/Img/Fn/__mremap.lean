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
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__mremap

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x48, 0xB8, 0xFE, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F, 0x55, 0x48, 0x83, 0xEC, 0x70, 0x4C,
    0x89, 0x44, 0x24, 0x60, 0x48, 0x39, 0xD0, 0x72, 0x22, 0x89, 0xCD, 0x45, 0x31, 0xC0, 0xF6, 0xC1,
    0x02, 0x75, 0x2C, 0x4C, 0x63, 0xD5, 0xB8, 0x19, 0x00, 0x00, 0x00, 0x0F, 0x05, 0x48, 0x89, 0xC7,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xC4, 0x70, 0x5D, 0xC3, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0xC7, 0x00, 0x0C, 0x00, 0x00, 0x00, 0x48, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF, 0xEB, 0xE6, 0x48,
    0x89, 0x54, 0x24, 0x18, 0x48, 0x89, 0x74, 0x24, 0x10, 0x48, 0x89, 0x7C, 0x24, 0x08, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x4C, 0x8B, 0x44, 0x24, 0x60, 0x48, 0x8B, 0x54, 0x24, 0x18, 0x48, 0x8D, 0x84,
    0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x74, 0x24, 0x10, 0x48, 0x8B, 0x7C, 0x24, 0x08, 0x48,
    0x89, 0x44, 0x24, 0x30, 0x48, 0x8D, 0x44, 0x24, 0x40, 0xC7, 0x44, 0x24, 0x28, 0x20, 0x00, 0x00,
    0x00, 0x48, 0x89, 0x44, 0x24, 0x38, 0xEB, 0x8B]
  instrs := [(0x0, 10), (0xa, 1), (0xb, 4), (0xf, 5), (0x14, 3), (0x17, 2), (0x19, 2), (0x1b, 3),
    (0x1e, 3), (0x21, 2), (0x23, 3), (0x26, 5), (0x2b, 2), (0x2d, 3), (0x30, 5), (0x35, 4),
    (0x39, 1), (0x3a, 1), (0x3b, 5), (0x40, 6), (0x46, 7), (0x4d, 2), (0x4f, 5), (0x54, 5),
    (0x59, 5), (0x5e, 5), (0x63, 5), (0x68, 5), (0x6d, 8), (0x75, 5), (0x7a, 5), (0x7f, 5),
    (0x84, 5), (0x89, 8), (0x91, 5), (0x96, 2)]
  relocs := [⟨0x31, .plt32, "__syscall_ret", (-4)⟩, ⟨0x3c, .plt32, "__errno_location", (-4)⟩,
    ⟨0x5f, .plt32, "__vm_wait", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0xa (.node 0xf (.node 0x1b (.node 0x35 (.node 0x7f .nil .nil) .nil)
    (.node 0x54 .nil .nil)) (.node 0x26 (.node 0x40 (.node 0x96 .nil .nil) .nil)
    (.node 0x68 .nil .nil))) (.node 0x17 (.node 0x21 (.node 0x3a (.node 0x89 .nil .nil) .nil)
    (.node 0x5e .nil .nil)) (.node 0x2d (.node 0x4d .nil .nil) (.node 0x75 .nil .nil))))
    (.node 0xb (.node 0x14 (.node 0x1e (.node 0x39 (.node 0x84 .nil .nil) .nil)
    (.node 0x59 .nil .nil)) (.node 0x2b (.node 0x46 .nil .nil) (.node 0x6d .nil .nil)))
    (.node 0x19 (.node 0x23 (.node 0x3b (.node 0x91 .nil .nil) .nil) (.node 0x63 .nil .nil))
    (.node 0x30 (.node 0x4f .nil .nil) (.node 0x7a .nil .nil)))))
  firsts := (.node 0x0 (.node 0x6 (.node 0xc (.node 0x13 .nil .nil) .nil) (.node 0xf
    (.node 0x1a .nil .nil) .nil)) (.node 0xa (.node 0xd (.node 0x16 .nil .nil) .nil)
    (.node 0x12 .nil .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 1, 2, 1] (.node [2, 2, 2, 1] (.node [0] (.node [1, 2, 0] .nil .nil) .nil)
    (.node [2, 3, 3] (.node [2, 2, 2, 2, 2, 1, 2, 1, 1, 0] .nil .nil) .nil)) (.node [2, 2]
    (.node [2, 3] (.node [1, 1, 1, 3] .nil .nil) .nil) (.node [3] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6c00807fc0f2df (.node 0x6c00807fc0f7fd
    (.node 0x6dff81ffc0ffdf .nil .nil) .nil) (.node 0x6dff81ffc0ffdf
    (.node 0x6c00807fc0f238 .nil .nil) .nil)) (.node 0x6c00807fc0f3fc (.node 0x6dff81ffc0ff7f
    (.node 0x6c00807fc0f3ff .nil .nil) .nil) (.node 0x6dff81ffc0ffff .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 26) (movR64M64Effect (π.pc code 26) 8 (.sib 4 none 0 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 26) (ForAllInputs (DataLoadPre (π.pc code 26) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x60)) s ((π.pc code 26) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 26) 8 (.sib 4 none 0 (.d8 0x60))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 27) (movR64M64Effect (π.pc code 27) 2 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 27) (ForAllInputs (DataLoadPre (π.pc code 27) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 27) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 27) 2 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 28) (leaR64Effect (π.pc code 28) 0 (.sib 4 none 0 (.d32 0x80))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (leaR64Effect (π.pc code 28) 0 (.sib 4 none 0 (.d32 0x80))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 29) (movR64M64Effect (π.pc code 29) 6 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 29) (ForAllInputs (DataLoadPre (π.pc code 29) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 29) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 29) 6 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 30) (movR64M64Effect (π.pc code 30) 7 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 30) (ForAllInputs (DataLoadPre (π.pc code 30) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 30) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 30) 7 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 31) (ForAllInputs (DataStorePre (π.pc code 31) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 31) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 31) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[59, 4]
    (.letOp (n := 66) (.out (π.pc code 32) (leaR64Effect (π.pc code 32) 0 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 67) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (leaR64Effect (π.pc code 32) 0 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 33) (ForAllInputs (DataStorePre (π.pc code 33) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 33) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 33) 8 (.sib 4 none 0 (.d8 0x28)) 0x20) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.exec (π.pc code 34) (ForAllInputs (DataStorePre (π.pc code 34) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 34) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 34) 0 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[66, 4]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 66), (2, 57), (3, 3), (4, 4), (5, 5), (6, 61), (7, 63), (8, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 22) (ForAllInputs (DataStorePre (π.pc code 22) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 22) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 22) 2 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 4]
    (.letOp (n := 56) (.exec (π.pc code 23) (ForAllInputs (DataStorePre (π.pc code 23) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 23) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 23) 6 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.letOp (n := 57) (.exec (π.pc code 24) (ForAllInputs (DataStorePre (π.pc code 24) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 24) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 24) 7 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 4]
    (.letOp (n := 58) (.out (π.pc code 25) (callEffect (fun _ => (π.sym "__vm_wait")) (π.pc code 26)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 25) (ForAllInputs (DataPushPre (π.pc code 25))) (callEffect (fun _ => (π.sym "__vm_wait")) (π.pc code 26)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 26⟩) #v[]
    (.terminate (.call ⟨.fn "__vm_wait", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 9, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 19) (ForAllInputs (DataStorePre (π.pc code 19) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 19) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 19) 6 (.base 0 .none) 0xc) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 56) (.out (π.pc code 20) (movR64Imm32Effect (π.pc code 20) 0 0xffffffff) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR64Imm32Effect (π.pc code 20) 0 0xffffffff) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 18) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 19)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 18) (ForAllInputs (DataPushPre (π.pc code 18))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 19)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 19⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 7, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 15) (addR64Imm8Effect (π.pc code 15) 4 0x70) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (addR64Imm8Effect (π.pc code 15) 4 0x70) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 16) (popR64Effect (π.pc code 16) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 16) (popR64Effect (π.pc code 16) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 16) (ForAllInputs (DataPopPre (π.pc code 16))) (popR64Effect (π.pc code 16) 1 5) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 17) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[58]
    (.letOp (n := 61) (.out (π.pc code 17) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 17) (ForAllInputs (DataRetPre (π.pc code 17))) (retEffect) (Reg.operands [.gpr 4] [])) #v[58]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63) (some ⟨60, by decide⟩))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (movR64R64Effect (π.pc code 13) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movR64R64Effect (π.pc code 13) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 14) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 15)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 14) (ForAllInputs (DataPushPre (π.pc code 14))) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 15)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 15⟩) #v[]
    (.terminate (.call ⟨.fn "__syscall_ret", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 5, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b3 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 3)) 55⟩ { target := .local 4, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (movsxdR64R32Effect (π.pc code 10) 3 10 5) (EffectPart.reads (.reg (.gpr 10)) [.gpr 5] []) (.reg (.gpr 10))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (movsxdR64R32Effect (π.pc code 10) 3 10 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 11) (movR32Imm32Effect (π.pc code 11) 5 0 0x19) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR32Imm32Effect (π.pc code 11) 5 0 0x19) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 6) (movR32R32Effect (π.pc code 6) 2 5 1) (EffectPart.reads (.reg (.gpr 5)) [.gpr 1] []) (.reg (.gpr 5))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR32R32Effect (π.pc code 6) 2 5 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 7) (xorR32R32Effect (π.pc code 7) 3 8 8) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (xorR32R32Effect (π.pc code 7) 3 8 8) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 8) (testR8Imm8LowEffect (π.pc code 8) 1 0x2) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 60) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (testR8Imm8LowEffect (π.pc code 8) 1 0x2) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 57), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 57), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movR64Imm64Effect (π.pc code 0) 0 0x7ffffffffffffffe) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movR64Imm64Effect (π.pc code 0) 0 0x7ffffffffffffffe) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[4, 5]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[4, 5]
    (.letOp (n := 59) (.out (π.pc code 2) (subR64Imm8Effect (π.pc code 2) 4 0x70) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (subR64Imm8Effect (π.pc code 2) 4 0x70) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 3) (ForAllInputs (DataStorePre (π.pc code 3) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x60)) s ((π.pc code 3) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 3) 8 (.sib 4 none 0 (.d8 0x60))) (Reg.operands [.gpr 8, .gpr 4] [])) #v[8, 59]
    (.letOp (n := 62) (.out (π.pc code 4) (cmpR64R64Effect (π.pc code 4) 0 2) (EffectPart.reads (.flag .CF) [.gpr 0, .gpr 2] []) (.flag .CF)) #v[55, 2]
    (.letOp (n := 63) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (cmpR64R64Effect (π.pc code 4) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[55, 2]
    (.letOp (n := 64) (.pure (condOp 2)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 6, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 1, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node (b5 π) (.node
    (b9 π) .nil .nil) .nil)) (.node (b2 π) (.node (b4 π) (.node (b8 π) .nil .nil) .nil) (.node
    (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__mremap", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x411fbb : Nat := 0
noncomputable abbrev block_0x411fd4 : Nat := 1
noncomputable abbrev block_0x411fde : Nat := 2
noncomputable abbrev block_0x411fe6 : Nat := 3
noncomputable abbrev block_0x411fe8 : Nat := 4
noncomputable abbrev block_0x411ff0 : Nat := 5
noncomputable abbrev block_0x411ff6 : Nat := 6
noncomputable abbrev block_0x411ffb : Nat := 7
noncomputable abbrev block_0x41200a : Nat := 8
noncomputable abbrev block_0x41201e : Nat := 9

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 10 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 10 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__mremap
