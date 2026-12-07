/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.fclose

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x54, 0x55, 0x53, 0x8B, 0x87, 0x8C, 0x00, 0x00, 0x00, 0x48, 0x89, 0xFB, 0x85, 0xC0, 0x79,
    0x1B, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xDF, 0x89, 0xC5, 0xFF, 0x53, 0x18, 0x09, 0xC5,
    0xF6, 0x03, 0x01, 0x74, 0x30, 0x89, 0xE8, 0x5B, 0x5D, 0x41, 0x5C, 0xC3, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x48, 0x89, 0xDF, 0x41, 0x89, 0xC4, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xDF, 0x89,
    0xC5, 0xFF, 0x53, 0x18, 0x09, 0xC5, 0x45, 0x85, 0xE4, 0x74, 0xD5, 0x48, 0x89, 0xDF, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0xEB, 0xCB, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x48, 0x8B, 0x53, 0x68, 0x48, 0x85, 0xD2, 0x74, 0x08, 0x48, 0x8B, 0x4B, 0x70, 0x48,
    0x89, 0x4A, 0x70, 0x48, 0x8B, 0x53, 0x70, 0x48, 0x85, 0xD2, 0x74, 0x08, 0x48, 0x8B, 0x4B, 0x68,
    0x48, 0x89, 0x4A, 0x68, 0x48, 0x39, 0x18, 0x74, 0x1B, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B,
    0xBB, 0xA8, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0xEB, 0x81, 0x48, 0x8B, 0x53, 0x70, 0x48, 0x89, 0x10, 0xEB, 0xDC]
  instrs := [(0x0, 2), (0x2, 1), (0x3, 1), (0x4, 6), (0xa, 3), (0xd, 2), (0xf, 2), (0x11, 5),
    (0x16, 3), (0x19, 2), (0x1b, 3), (0x1e, 2), (0x20, 3), (0x23, 2), (0x25, 2), (0x27, 1),
    (0x28, 1), (0x29, 2), (0x2b, 1), (0x2c, 5), (0x31, 3), (0x34, 3), (0x37, 5), (0x3c, 3),
    (0x3f, 2), (0x41, 3), (0x44, 2), (0x46, 3), (0x49, 2), (0x4b, 3), (0x4e, 5), (0x53, 2),
    (0x55, 3), (0x58, 5), (0x5d, 5), (0x62, 4), (0x66, 3), (0x69, 2), (0x6b, 4), (0x6f, 4),
    (0x73, 4), (0x77, 3), (0x7a, 2), (0x7c, 4), (0x80, 4), (0x84, 3), (0x87, 2), (0x89, 5),
    (0x8e, 7), (0x95, 5), (0x9a, 3), (0x9d, 5), (0xa2, 2), (0xa4, 4), (0xa8, 3), (0xab, 2)]
  relocs := [⟨0x12, .plt32, "fflush", (-4)⟩, ⟨0x2d, .plt32, "__lockfile", (-4)⟩,
    ⟨0x38, .plt32, "fflush", (-4)⟩, ⟨0x4f, .plt32, "__unlockfile", (-4)⟩,
    ⟨0x59, .plt32, "__unlist_locked_file", (-4)⟩, ⟨0x5e, .plt32, "__ofl_lock", (-4)⟩,
    ⟨0x8a, .plt32, "__ofl_unlock", (-4)⟩, ⟨0x96, .plt32, "free", (-4)⟩,
    ⟨0x9e, .plt32, "free", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x4 (.node 0x11 (.node 0x27 (.node 0x53 .nil .nil)
    (.node 0x89 .nil .nil)) (.node 0x3c (.node 0x6f .nil .nil) (.node 0xab .nil .nil)))
    (.node 0x1e (.node 0x2c (.node 0x62 .nil .nil) (.node 0x9d .nil .nil)) (.node 0x46
    (.node 0x7c .nil .nil) .nil))) (.node 0xd (.node 0x19 (.node 0x29 (.node 0x58 .nil .nil)
    (.node 0x95 .nil .nil)) (.node 0x41 (.node 0x77 .nil .nil) .nil)) (.node 0x23 (.node 0x34
    (.node 0x69 .nil .nil) (.node 0xa4 .nil .nil)) (.node 0x4b (.node 0x84 .nil .nil) .nil))))
    (.node 0x3 (.node 0xa (.node 0x16 (.node 0x28 (.node 0x55 .nil .nil) (.node 0x8e .nil .nil))
    (.node 0x3f (.node 0x73 .nil .nil) .nil)) (.node 0x20 (.node 0x31 (.node 0x66 .nil .nil)
    (.node 0xa2 .nil .nil)) (.node 0x49 (.node 0x80 .nil .nil) .nil))) (.node 0xf (.node 0x1b
    (.node 0x2b (.node 0x5d .nil .nil) (.node 0x9a .nil .nil)) (.node 0x44
    (.node 0x7a .nil .nil) .nil)) (.node 0x25 (.node 0x37 (.node 0x6b .nil .nil)
    (.node 0xa8 .nil .nil)) (.node 0x4e (.node 0x87 .nil .nil) .nil)))))
  firsts := (.node 0x0 (.node 0x7 (.node 0xb (.node 0x14 (.node 0x26 .nil .nil)
    (.node 0x35 .nil .nil)) (.node 0x1f (.node 0x2f .nil .nil) .nil)) (.node 0xe (.node 0x1a
    (.node 0x2b .nil .nil) .nil) (.node 0x22 (.node 0x32 .nil .nil) .nil))) (.node 0x8 (.node 0xc
    (.node 0x17 (.node 0x28 .nil .nil) .nil) (.node 0x20 (.node 0x30 .nil .nil) .nil)) (.node 0x13
    (.node 0x1d (.node 0x2d .nil .nil) .nil) (.node 0x23 (.node 0x34 .nil .nil) .nil))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 1] (.node [3] (.node [2] (.node [2, 2, 3] (.node [2, 1] .nil .nil)
    (.node [2, 1, 0] .nil .nil)) (.node [0] (.node [3] .nil .nil) .nil)) (.node [2, 3, 3, 3, 3]
    (.node [2, 2, 1] (.node [2, 1] .nil .nil) .nil) (.node [3] (.node [2, 3] .nil .nil) .nil)))
    (.node [2, 2, 4] (.node [2, 1] (.node [2, 2, 4] (.node [2, 2, 1] .nil .nil) .nil)
    (.node [2, 3] (.node [2, 3] .nil .nil) .nil)) (.node [3] (.node [2, 3]
    (.node [2, 1] .nil .nil) .nil) (.node [2, 2, 1] (.node [0] .nil .nil) .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ef7f
    (.node 0x6dff81ffc0fffd .nil .nil) (.node 0x6dff81ffc0fffb .nil .nil)) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffff .nil .nil) .nil)) (.node 0x6dff81ffc0eff6 (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0fffd .nil .nil) .nil) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ff7f .nil .nil) .nil))) (.node 0x6c00807fc0f35f (.node 0x6dff81ffc0ffff
    (.node 0x6c00807fc0f35f (.node 0x6dff81ffc0fffb .nil .nil) .nil) (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0ff7f .nil .nil) .nil)) (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0ffff .nil .nil) .nil) (.node 0x6dff81ffc0fffb
    (.node 0x6dff81ffc0eff6 .nil .nil) .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (movR64M64Effect (π.pc code 53) 2 (.base 3 (.d8 0x70))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 53) (ForAllInputs (DataLoadPre (π.pc code 53) (fun s => AddrMode.addr (.base 3 (.d8 0x70)) s ((π.pc code 53) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 53) 2 (.base 3 (.d8 0x70))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 54) (ForAllInputs (DataStorePre (π.pc code 54) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 54) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 54) 2 (.base 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[55, 0]
    (.terminate (.br ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b22 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 5, RegMap.args (entryMap (live 22)) 55⟩)

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 50) (movR64R64Effect (π.pc code 50) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (movR64R64Effect (π.pc code 50) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 51) (callEffect (fun _ => (π.sym "free")) (π.pc code 52)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 51) (ForAllInputs (DataPushPre (π.pc code 51))) (callEffect (fun _ => (π.sym "free")) (π.pc code 52)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 52⟩) #v[]
    (.terminate (.call ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 22, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 48) (movR64M64Effect (π.pc code 48) 7 (.base 3 (.d32 0xa8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 48) (ForAllInputs (DataLoadPre (π.pc code 48) (fun s => AddrMode.addr (.base 3 (.d32 0xa8)) s ((π.pc code 48) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 48) 7 (.base 3 (.d32 0xa8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 49) (callEffect (fun _ => (π.sym "free")) (π.pc code 50)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 49) (ForAllInputs (DataPushPre (π.pc code 49))) (callEffect (fun _ => (π.sym "free")) (π.pc code 50)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 50⟩) #v[]
    (.terminate (.call ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 21, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 47) (callEffect (fun _ => (π.sym "__ofl_unlock")) (π.pc code 48)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 47) (ForAllInputs (DataPushPre (π.pc code 47))) (callEffect (fun _ => (π.sym "__ofl_unlock")) (π.pc code 48)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 48⟩) #v[]
    (.terminate (.call ⟨.fn "__ofl_unlock", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 20, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 45) (cmpMREffect (π.pc code 45) 3 64 3 (.base 0 .none)) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 0] []) (.flag .ZF)) #v[3, 0]
    (.letOp (n := 56) (.exec (π.pc code 45) (ForAllInputs (DataLoadPre (π.pc code 45) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 45) + BitVec.ofNat 64 3)) 8)) (cmpMREffect (π.pc code 45) 3 64 3 (.base 0 .none)) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 43) (movR64M64Effect (π.pc code 43) 1 (.base 3 (.d8 0x68))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 43) (ForAllInputs (DataLoadPre (π.pc code 43) (fun s => AddrMode.addr (.base 3 (.d8 0x68)) s ((π.pc code 43) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 43) 1 (.base 3 (.d8 0x68))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 44) (ForAllInputs (DataStorePre (π.pc code 44) (fun s => AddrMode.addr (.base 2 (.d8 0x68)) s ((π.pc code 44) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 44) 1 (.base 2 (.d8 0x68))) (Reg.operands [.gpr 1, .gpr 2] [])) #v[55, 2]
    (.terminate (.br ⟨.local 18, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 40) (movR64M64Effect (π.pc code 40) 2 (.base 3 (.d8 0x70))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 40) (ForAllInputs (DataLoadPre (π.pc code 40) (fun s => AddrMode.addr (.base 3 (.d8 0x70)) s ((π.pc code 40) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 40) 2 (.base 3 (.d8 0x70))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 41) (testR64R64Effect (π.pc code 41) 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (testR64R64Effect (π.pc code 41) 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 17, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 38) (movR64M64Effect (π.pc code 38) 1 (.base 3 (.d8 0x70))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 38) (ForAllInputs (DataLoadPre (π.pc code 38) (fun s => AddrMode.addr (.base 3 (.d8 0x70)) s ((π.pc code 38) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 38) 1 (.base 3 (.d8 0x70))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 39) (ForAllInputs (DataStorePre (π.pc code 39) (fun s => AddrMode.addr (.base 2 (.d8 0x70)) s ((π.pc code 39) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 39) 1 (.base 2 (.d8 0x70))) (Reg.operands [.gpr 1, .gpr 2] [])) #v[55, 2]
    (.terminate (.br ⟨.local 16, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 35) (movR64M64Effect (π.pc code 35) 2 (.base 3 (.d8 0x68))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 35) (ForAllInputs (DataLoadPre (π.pc code 35) (fun s => AddrMode.addr (.base 3 (.d8 0x68)) s ((π.pc code 35) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 35) 2 (.base 3 (.d8 0x68))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 36) (testR64R64Effect (π.pc code 36) 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (testR64R64Effect (π.pc code 36) 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 34) (callEffect (fun _ => (π.sym "__ofl_lock")) (π.pc code 35)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 34) (ForAllInputs (DataPushPre (π.pc code 34))) (callEffect (fun _ => (π.sym "__ofl_lock")) (π.pc code 35)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 35⟩) #v[]
    (.terminate (.call ⟨.fn "__ofl_lock", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 14, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 32) (movR64R64Effect (π.pc code 32) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (movR64R64Effect (π.pc code 32) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 33) (callEffect (fun _ => (π.sym "__unlist_locked_file")) (π.pc code 34)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 33) (ForAllInputs (DataPushPre (π.pc code 33))) (callEffect (fun _ => (π.sym "__unlist_locked_file")) (π.pc code 34)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 34⟩) #v[]
    (.terminate (.call ⟨.fn "__unlist_locked_file", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 13, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b11 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 4, RegMap.args (entryMap (live 11)) 55⟩)

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 29) (movR64R64Effect (π.pc code 29) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (movR64R64Effect (π.pc code 29) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 30) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 31)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 30) (ForAllInputs (DataPushPre (π.pc code 30))) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 31)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 31⟩) #v[]
    (.terminate (.call ⟨.fn "__unlockfile", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 11, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 26) (orR32R32Effect (π.pc code 26) 2 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 0] []) (.reg (.gpr 5))) #v[5, 0]
    (.letOp (n := 56) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (orR32R32Effect (π.pc code 26) 2 5 0) (Reg.operands [.gpr 5, .gpr 0] [])) #v[5, 0]
    (.letOp (n := 57) (.out (π.pc code 27) (testR32R32Effect (π.pc code 27) 3 12 12) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 12] []) (.flag .ZF)) #v[12, 12]
    (.letOp (n := 58) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (testR32R32Effect (π.pc code 27) 3 12 12) (Reg.operands [.gpr 12, .gpr 12] [])) #v[12, 12]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 23) (movR64R64Effect (π.pc code 23) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (movR64R64Effect (π.pc code 23) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 24) (movR32R32Effect (π.pc code 24) 2 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 0] []) (.reg (.gpr 5))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (movR32R32Effect (π.pc code 24) 2 5 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 25) (callEffect (callMemPtr (π.pc code 25) (.base 3 (.d8 0x18))) ((π.pc code 25) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x18))))) (EffectPart.reads (.target) [.gpr 4, .gpr 3] []) (.target)) #v[4, 3]
    (.letOp (n := 60) (.out (π.pc code 25) (callEffect (callMemPtr (π.pc code 25) (.base 3 (.d8 0x18))) ((π.pc code 25) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x18))))) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 61) (.exec (π.pc code 25) (ForAllInputs (DataCallMemPre (π.pc code 25) (.base 3 (.d8 0x18)))) (callEffect (callMemPtr (π.pc code 25) (.base 3 (.d8 0x18))) ((π.pc code 25) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x18))))) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 62) (.const ⟨64, π.pc code 26⟩) #v[]
    (.terminate (.switchCall ⟨59, by decide⟩ (VM.functionEdges π ["__stdio_close"] (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 60), (5, 57), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63)) { target := .local 9, kept := #v[], arity := rfl, guard := some (Fin.last 62) })))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (movR64R64Effect (π.pc code 20) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR64R64Effect (π.pc code 20) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 21) (movR32R32Effect (π.pc code 21) 3 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 0] []) (.reg (.gpr 12))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR32R32Effect (π.pc code 21) 3 12 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 22) (callEffect (fun _ => (π.sym "fflush")) (π.pc code 23)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 22) (ForAllInputs (DataPushPre (π.pc code 22))) (callEffect (fun _ => (π.sym "fflush")) (π.pc code 23)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 23⟩) #v[]
    (.terminate (.call ⟨.fn "fflush", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 8, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (callEffect (fun _ => (π.sym "__lockfile")) (π.pc code 20)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 19) (ForAllInputs (DataPushPre (π.pc code 19))) (callEffect (fun _ => (π.sym "__lockfile")) (π.pc code 20)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 20⟩) #v[]
    (.terminate (.call ⟨.fn "__lockfile", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 7, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 14) (movR32R32Effect (π.pc code 14) 2 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (movR32R32Effect (π.pc code 14) 2 0 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 15) (popR64Effect (π.pc code 15) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 58) (.out (π.pc code 15) (popR64Effect (π.pc code 15) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 15) (ForAllInputs (DataPopPre (π.pc code 15))) (popR64Effect (π.pc code 15) 1 3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.out (π.pc code 16) (popR64Effect (π.pc code 16) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 16) (popR64Effect (π.pc code 16) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 16) (ForAllInputs (DataPopPre (π.pc code 16))) (popR64Effect (π.pc code 16) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 17) (popR64Effect (π.pc code 17) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 17) (popR64Effect (π.pc code 17) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 17) (ForAllInputs (DataPopPre (π.pc code 17))) (popR64Effect (π.pc code 17) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 18) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[64]
    (.letOp (n := 67) (.out (π.pc code 18) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 18) (ForAllInputs (DataRetPre (π.pc code 18))) (retEffect) (Reg.operands [.gpr 4] [])) #v[64]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 57), (4, 67), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69) (some ⟨66, by decide⟩))))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (testM8Imm8Effect (π.pc code 12) 3 (.base 3 .none) 0x1) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 12) (ForAllInputs (DataLoadPre (π.pc code 12) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 12) + BitVec.ofNat 64 3)) 1)) (testM8Imm8Effect (π.pc code 12) 3 (.base 3 .none) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (orR32R32Effect (π.pc code 11) 2 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 0] []) (.reg (.gpr 5))) #v[5, 0]
    (.letOp (n := 56) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (orR32R32Effect (π.pc code 11) 2 5 0) (Reg.operands [.gpr 5, .gpr 0] [])) #v[5, 0]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (movR64R64Effect (π.pc code 8) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR64R64Effect (π.pc code 8) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 9) (movR32R32Effect (π.pc code 9) 2 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 0] []) (.reg (.gpr 5))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR32R32Effect (π.pc code 9) 2 5 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 10) (callEffect (callMemPtr (π.pc code 10) (.base 3 (.d8 0x18))) ((π.pc code 10) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x18))))) (EffectPart.reads (.target) [.gpr 4, .gpr 3] []) (.target)) #v[4, 3]
    (.letOp (n := 60) (.out (π.pc code 10) (callEffect (callMemPtr (π.pc code 10) (.base 3 (.d8 0x18))) ((π.pc code 10) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x18))))) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 61) (.exec (π.pc code 10) (ForAllInputs (DataCallMemPre (π.pc code 10) (.base 3 (.d8 0x18)))) (callEffect (callMemPtr (π.pc code 10) (.base 3 (.d8 0x18))) ((π.pc code 10) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x18))))) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 62) (.const ⟨64, π.pc code 11⟩) #v[]
    (.terminate (.switchCall ⟨59, by decide⟩ (VM.functionEdges π ["__stdio_close"] (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 60), (5, 57), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63)) { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 62) })))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 7) (callEffect (fun _ => (π.sym "fflush")) (π.pc code 8)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (callEffect (fun _ => (π.sym "fflush")) (π.pc code 8)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 8⟩) #v[]
    (.terminate (.call ⟨.fn "fflush", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[4, 12]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[4, 12]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[55, 5]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[57, 3]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[57, 3]
    (.letOp (n := 61) (.out (π.pc code 3) (movR32M32LowEffect (π.pc code 3) 0 (.base 7 (.d32 0x8c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataLoadPre (π.pc code 3) (fun s => AddrMode.addr (.base 7 (.d32 0x8c)) s ((π.pc code 3) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 3) 0 (.base 7 (.d32 0x8c))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 65) (.out (π.pc code 5) (testR32R32Effect (π.pc code 5) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[61, 61]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (testR32R32Effect (π.pc code 5) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[61, 61]
    (.letOp (n := 67) (.pure (condOp 9)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 6, RegMap.args [(0, 61), (1, 1), (2, 2), (3, 63), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 1, RegMap.args [(0, 61), (1, 1), (2, 2), (3, 63), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) .nil .nil) (.node
    (b23 π) .nil .nil)) (.node (b11 π) (.node (b19 π) .nil .nil) .nil)) (.node (b5 π) (.node
    (b9 π) (.node (b17 π) .nil .nil) .nil) (.node (b13 π) (.node (b21 π) .nil .nil) .nil))) (.node
    (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) .nil .nil) .nil) (.node (b12 π) (.node
    (b20 π) .nil .nil) .nil)) (.node (b6 π) (.node (b10 π) (.node (b18 π) .nil .nil) .nil) (.node
    (b14 π) (.node (b22 π) .nil .nil) .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"fclose", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x408433 : Nat := 0
noncomputable abbrev block_0x408444 : Nat := 1
noncomputable abbrev block_0x408449 : Nat := 2
noncomputable abbrev block_0x408451 : Nat := 3
noncomputable abbrev block_0x408453 : Nat := 4
noncomputable abbrev block_0x408458 : Nat := 5
noncomputable abbrev block_0x40845f : Nat := 6
noncomputable abbrev block_0x408464 : Nat := 7
noncomputable abbrev block_0x40846f : Nat := 8
noncomputable abbrev block_0x408477 : Nat := 9
noncomputable abbrev block_0x40847e : Nat := 10
noncomputable abbrev block_0x408486 : Nat := 11
noncomputable abbrev block_0x408488 : Nat := 12
noncomputable abbrev block_0x408490 : Nat := 13
noncomputable abbrev block_0x408495 : Nat := 14
noncomputable abbrev block_0x40849e : Nat := 15
noncomputable abbrev block_0x4084a6 : Nat := 16
noncomputable abbrev block_0x4084af : Nat := 17
noncomputable abbrev block_0x4084b7 : Nat := 18
noncomputable abbrev block_0x4084bc : Nat := 19
noncomputable abbrev block_0x4084c1 : Nat := 20
noncomputable abbrev block_0x4084cd : Nat := 21
noncomputable abbrev block_0x4084d5 : Nat := 22
noncomputable abbrev block_0x4084d7 : Nat := 23

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 24 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 24 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.fclose
