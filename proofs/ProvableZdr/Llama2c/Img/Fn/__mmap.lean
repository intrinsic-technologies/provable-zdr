/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__mmap

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x54, 0x53, 0x48, 0x83, 0xEC, 0x28, 0x41, 0xF7, 0xC1, 0xFF, 0x0F, 0x00, 0x00, 0x75, 0x5E,
    0x48, 0xB8, 0xFE, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F, 0x48, 0x39, 0xF0, 0x72, 0x69, 0x49,
    0x89, 0xFC, 0x89, 0xCB, 0xF6, 0xC1, 0x10, 0x75, 0x6C, 0x48, 0x63, 0xD2, 0x4C, 0x63, 0xD3, 0x4D,
    0x63, 0xC0, 0xB8, 0x09, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xE7, 0x0F, 0x05, 0x48, 0x89, 0xC7, 0x48,
    0x83, 0xF8, 0xFF, 0x75, 0x1D, 0x4D, 0x85, 0xE4, 0x75, 0x18, 0x83, 0xE3, 0x30, 0x48, 0xC7, 0xC7,
    0xF4, 0xFF, 0xFF, 0xFF, 0x48, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF, 0x83, 0xFB, 0x20, 0x48, 0x0F,
    0x45, 0xF8, 0x48, 0x83, 0xC4, 0x28, 0x5B, 0x41, 0x5C, 0xE9, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0xC7, 0x00, 0x16, 0x00, 0x00, 0x00, 0x48, 0x83, 0xC4, 0x28, 0x48, 0xC7, 0xC0,
    0xFF, 0xFF, 0xFF, 0xFF, 0x5B, 0x41, 0x5C, 0xC3, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xC7, 0x00, 0x0C,
    0x00, 0x00, 0x00, 0xEB, 0xE4, 0x4C, 0x89, 0x4C, 0x24, 0x18, 0x44, 0x89, 0x44, 0x24, 0x14, 0x89,
    0x54, 0x24, 0x10, 0x48, 0x89, 0x74, 0x24, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x8B, 0x4C,
    0x24, 0x18, 0x44, 0x8B, 0x44, 0x24, 0x14, 0x8B, 0x54, 0x24, 0x10, 0x48, 0x8B, 0x74, 0x24, 0x08,
    0xE9, 0x64, 0xFF, 0xFF, 0xFF]
  instrs := [(0x0, 2), (0x2, 1), (0x3, 4), (0x7, 7), (0xe, 2), (0x10, 10), (0x1a, 3), (0x1d, 2),
    (0x1f, 3), (0x22, 2), (0x24, 3), (0x27, 2), (0x29, 3), (0x2c, 3), (0x2f, 3), (0x32, 5),
    (0x37, 3), (0x3a, 2), (0x3c, 3), (0x3f, 4), (0x43, 2), (0x45, 3), (0x48, 2), (0x4a, 3),
    (0x4d, 7), (0x54, 7), (0x5b, 3), (0x5e, 4), (0x62, 4), (0x66, 1), (0x67, 2), (0x69, 5),
    (0x6e, 5), (0x73, 6), (0x79, 4), (0x7d, 7), (0x84, 1), (0x85, 2), (0x87, 1), (0x88, 5),
    (0x8d, 6), (0x93, 2), (0x95, 5), (0x9a, 5), (0x9f, 4), (0xa3, 5), (0xa8, 5), (0xad, 5),
    (0xb2, 5), (0xb7, 4), (0xbb, 5), (0xc0, 5)]
  relocs := [⟨0x6a, .plt32, "__syscall_ret", (-4)⟩, ⟨0x6f, .plt32, "__errno_location", (-4)⟩,
    ⟨0x89, .plt32, "__errno_location", (-4)⟩, ⟨0xa9, .plt32, "__vm_wait", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x7 (.node 0x1d (.node 0x32 (.node 0x69 .nil .nil)
    (.node 0xad .nil .nil)) (.node 0x4a (.node 0x88 .nil .nil) .nil)) (.node 0x27 (.node 0x3f
    (.node 0x7d .nil .nil) (.node 0xc0 .nil .nil)) (.node 0x5e (.node 0x9a .nil .nil) .nil)))
    (.node 0x10 (.node 0x22 (.node 0x3a (.node 0x73 .nil .nil) (.node 0xb7 .nil .nil)) (.node 0x54
    (.node 0x93 .nil .nil) .nil)) (.node 0x2c (.node 0x45 (.node 0x85 .nil .nil) .nil) (.node 0x66
    (.node 0xa3 .nil .nil) .nil)))) (.node 0x3 (.node 0xe (.node 0x1f (.node 0x37
    (.node 0x6e .nil .nil) (.node 0xb2 .nil .nil)) (.node 0x4d (.node 0x8d .nil .nil) .nil))
    (.node 0x29 (.node 0x43 (.node 0x84 .nil .nil) .nil) (.node 0x62
    (.node 0x9f .nil .nil) .nil))) (.node 0x1a (.node 0x24 (.node 0x3c (.node 0x79 .nil .nil)
    (.node 0xbb .nil .nil)) (.node 0x5b (.node 0x95 .nil .nil) .nil)) (.node 0x2f (.node 0x48
    (.node 0x87 .nil .nil) .nil) (.node 0x67 (.node 0xa8 .nil .nil) .nil)))))
  firsts := (.node 0x0 (.node 0x5 (.node 0xc (.node 0x17 (.node 0x2f .nil .nil) .nil)
    (.node 0x22 .nil .nil)) (.node 0x12 (.node 0x20 .nil .nil) (.node 0x28 .nil .nil))) (.node 0x8
    (.node 0x11 (.node 0x1c .nil .nil) (.node 0x27 .nil .nil)) (.node 0x15 (.node 0x21 .nil .nil)
    (.node 0x2a .nil .nil))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 1] (.node [2, 2, 1] (.node [2, 2, 2, 2, 2] (.node [2, 2, 2, 2, 2]
    (.node [2, 2, 2, 2, 0] .nil .nil) .nil) (.node [2, 2, 3, 3, 3] .nil .nil)) (.node [2, 2, 1]
    (.node [3] .nil .nil) (.node [1, 0] .nil .nil))) (.node [2, 2, 2, 1] (.node [0]
    (.node [2, 3, 3, 0] .nil .nil) (.node [3] .nil .nil)) (.node [2, 1] (.node [1] .nil .nil)
    (.node [1, 1, 1, 1, 3] .nil .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fffe (.node 0x6c00807fc0f37c (.node 0x6dff81ffc0ef7e
    (.node 0x6c00807fc0f038 .nil .nil) .nil) (.node 0x6dff81ffc0eff6 .nil .nil))
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ffff .nil .nil)
    (.node 0x6dff81ffc0eff7 .nil .nil))) (.node 0x6c00807fc0e3f7 (.node 0x6c00807fc0f7fd
    (.node 0x6dff81ffc0eff7 .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0eff7 .nil .nil) (.node 0x6c00807fc0f3ff .nil .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 47) (movR64M64Effect (π.pc code 47) 9 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 47) (ForAllInputs (DataLoadPre (π.pc code 47) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 47) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 47) 9 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 48) (movR32M32Effect (π.pc code 48) 8 (.sib 4 none 0 (.d8 0x14))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 48) (ForAllInputs (DataLoadPre (π.pc code 48) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 48) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 48) 8 (.sib 4 none 0 (.d8 0x14))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 49) (movR32M32LowEffect (π.pc code 49) 2 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 49) (ForAllInputs (DataLoadPre (π.pc code 49) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 49) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 49) 2 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 50) (movR64M64Effect (π.pc code 50) 6 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 50) (ForAllInputs (DataLoadPre (π.pc code 50) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 50) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 50) 6 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 3, RegMap.args [(2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (8, 57), (9, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 42) (ForAllInputs (DataStorePre (π.pc code 42) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 42) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 42) 9 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.letOp (n := 56) (.exec (π.pc code 43) (ForAllInputs (DataStorePre (π.pc code 43) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 43) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 43) 8 (.sib 4 none 0 (.d8 0x14))) (Reg.operands [.gpr 8, .gpr 4] [])) #v[8, 4]
    (.letOp (n := 57) (.exec (π.pc code 44) (ForAllInputs (DataStorePre (π.pc code 44) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 44) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 44) 2 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 4]
    (.letOp (n := 58) (.exec (π.pc code 45) (ForAllInputs (DataStorePre (π.pc code 45) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 45) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 45) 6 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.letOp (n := 59) (.out (π.pc code 46) (callEffect (fun _ => (π.sym "__vm_wait")) (π.pc code 47)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 46) (ForAllInputs (DataPushPre (π.pc code 46))) (callEffect (fun _ => (π.sym "__vm_wait")) (π.pc code 47)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 47⟩) #v[]
    (.terminate (.call ⟨.fn "__vm_wait", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 15, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 40) (ForAllInputs (DataStorePre (π.pc code 40) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 40) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 40) 6 (.base 0 .none) 0xc) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 40)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 39) (ForAllInputs (DataPushPre (π.pc code 39))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 40)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 40⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 13, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 34) (addR64Imm8Effect (π.pc code 34) 4 0x28) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (addR64Imm8Effect (π.pc code 34) 4 0x28) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 35) (movR64Imm32Effect (π.pc code 35) 0 0xffffffff) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (movR64Imm32Effect (π.pc code 35) 0 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 36) (popR64Effect (π.pc code 36) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 36) (popR64Effect (π.pc code 36) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 36) (ForAllInputs (DataPopPre (π.pc code 36))) (popR64Effect (π.pc code 36) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 62) (.out (π.pc code 37) (popR64Effect (π.pc code 37) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 37) (popR64Effect (π.pc code 37) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 37) (ForAllInputs (DataPopPre (π.pc code 37))) (popR64Effect (π.pc code 37) 2 12) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 38) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[63]
    (.letOp (n := 66) (.out (π.pc code 38) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 38) (ForAllInputs (DataRetPre (π.pc code 38))) (retEffect) (Reg.operands [.gpr 4] [])) #v[63]
    (.terminate (.ret (RegMap.args [(0, 57), (1, 1), (2, 2), (3, 59), (4, 66), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 62), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68) (some ⟨65, by decide⟩)))))))))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 33) (ForAllInputs (DataStorePre (π.pc code 33) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 33) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 33) 6 (.base 0 .none) 0x16) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 32) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 33)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 32) (ForAllInputs (DataPushPre (π.pc code 32))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 33)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 33⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 10, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 28) (addR64Imm8Effect (π.pc code 28) 4 0x28) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (addR64Imm8Effect (π.pc code 28) 4 0x28) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 29) (popR64Effect (π.pc code 29) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 29) (popR64Effect (π.pc code 29) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 29) (ForAllInputs (DataPopPre (π.pc code 29))) (popR64Effect (π.pc code 29) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 30) (popR64Effect (π.pc code 30) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 30) (popR64Effect (π.pc code 30) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 30) (ForAllInputs (DataPopPre (π.pc code 30))) (popR64Effect (π.pc code 30) 2 12) (Reg.operands [.gpr 4] [])) #v[58]
    (.terminate (.br ⟨.fn "__syscall_ret", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 60), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 23) (andR32Imm8Effect (π.pc code 23) 3 3 0x30) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (andR32Imm8Effect (π.pc code 23) 3 3 0x30) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 24) (movR64Imm32Effect (π.pc code 24) 7 0xfffffff4) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (movR64Imm32Effect (π.pc code 24) 7 0xfffffff4) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 25) (movR64Imm32Effect (π.pc code 25) 0 0xffffffff) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (movR64Imm32Effect (π.pc code 25) 0 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 26) (cmpR32Imm8Effect (π.pc code 26) 3 3 0x20) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (cmpR32Imm8Effect (π.pc code 26) 3 3 0x20) (Reg.operands [.gpr 3] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 27) (atFlags (condHolds 5) (cmovR64R64Effect (π.pc code 27) 4 7 0)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 7))) #v[57, 59, 61]
    (.letOp (n := 64) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (atFlags (condHolds 5) (cmovR64R64Effect (π.pc code 27) 4 7 0)) (Reg.operands [.gpr 7, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[57, 59, 61]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 21) (testR64R64Effect (π.pc code 21) 12 12) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 12] []) (.flag .ZF)) #v[12, 12]
    (.letOp (n := 56) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (testR64R64Effect (π.pc code 21) 12 12) (Reg.operands [.gpr 12, .gpr 12] [])) #v[12, 12]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 18) (movR64R64Effect (π.pc code 18) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (movR64R64Effect (π.pc code 18) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 19) (cmpR64Imm8Effect (π.pc code 19) 0 0xff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (cmpR64Imm8Effect (π.pc code 19) 0 0xff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b4 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 4)) 55⟩ { target := .local 5, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (movsxdR64R32Effect (π.pc code 12) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movsxdR64R32Effect (π.pc code 12) 3 2 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 13) (movsxdR64R32Effect (π.pc code 13) 3 10 3) (EffectPart.reads (.reg (.gpr 10)) [.gpr 3] []) (.reg (.gpr 10))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movsxdR64R32Effect (π.pc code 13) 3 10 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 14) (movsxdR64R32Effect (π.pc code 14) 3 8 8) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[8]
    (.letOp (n := 60) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (movsxdR64R32Effect (π.pc code 14) 3 8 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 61) (.out (π.pc code 15) (movR32Imm32Effect (π.pc code 15) 5 0 0x9) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR32Imm32Effect (π.pc code 15) 5 0 0x9) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 16) (movR64R64Effect (π.pc code 16) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 64) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (movR64R64Effect (π.pc code 16) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 61), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 63), (8, 59), (9, 9), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (movR64R64Effect (π.pc code 8) 12 7) (EffectPart.reads (.reg (.gpr 12)) [.gpr 7] []) (.reg (.gpr 12))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR64R64Effect (π.pc code 8) 12 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 9) (movR32R32Effect (π.pc code 9) 2 3 1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 1] []) (.reg (.gpr 3))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR32R32Effect (π.pc code 9) 2 3 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.out (π.pc code 10) (testR8Imm8LowEffect (π.pc code 10) 1 0x10) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 60) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (testR8Imm8LowEffect (π.pc code 10) 1 0x10) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 55), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 55), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 5) (movR64Imm64Effect (π.pc code 5) 0 0x7ffffffffffffffe) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR64Imm64Effect (π.pc code 5) 0 0x7ffffffffffffffe) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 6) (cmpR64R64Effect (π.pc code 6) 0 6) (EffectPart.reads (.flag .CF) [.gpr 0, .gpr 6] []) (.flag .CF)) #v[55, 6]
    (.letOp (n := 58) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (cmpR64R64Effect (π.pc code 6) 0 6) (Reg.operands [.gpr 0, .gpr 6] [])) #v[55, 6]
    (.letOp (n := 59) (.pure (condOp 2)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 12, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 2, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[4, 12]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[4, 12]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.out (π.pc code 2) (subR64Imm8Effect (π.pc code 2) 4 0x28) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (subR64Imm8Effect (π.pc code 2) 4 0x28) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 3) (testR32Imm32Effect (π.pc code 3) 7 9 0xfff) (EffectPart.reads (.flag .ZF) [.gpr 9] []) (.flag .ZF)) #v[9]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (testR32Imm32Effect (π.pc code 3) 7 9 0xfff) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 63) (.pure (condOp 5)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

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

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__mmap", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x408308 : Nat := 0
noncomputable abbrev block_0x408318 : Nat := 1
noncomputable abbrev block_0x408327 : Nat := 2
noncomputable abbrev block_0x408331 : Nat := 3
noncomputable abbrev block_0x408342 : Nat := 4
noncomputable abbrev block_0x408344 : Nat := 5
noncomputable abbrev block_0x40834d : Nat := 6
noncomputable abbrev block_0x408352 : Nat := 7
noncomputable abbrev block_0x40836a : Nat := 8
noncomputable abbrev block_0x408376 : Nat := 9
noncomputable abbrev block_0x40837b : Nat := 10
noncomputable abbrev block_0x408381 : Nat := 11
noncomputable abbrev block_0x408390 : Nat := 12
noncomputable abbrev block_0x408395 : Nat := 13
noncomputable abbrev block_0x40839d : Nat := 14
noncomputable abbrev block_0x4083b5 : Nat := 15

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 16 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 16 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__mmap
