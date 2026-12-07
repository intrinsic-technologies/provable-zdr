/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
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

namespace ProvableZdr.Llama2c.Img.Fn.sn_write

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x56, 0x49, 0x89, 0xF6, 0x41, 0x55, 0x41, 0x54, 0x49, 0x89, 0xD4, 0x55, 0x48, 0x89, 0xFD,
    0x53, 0x4C, 0x8B, 0xAF, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x77, 0x38, 0x48, 0x8B, 0x4F, 0x28,
    0x49, 0x8B, 0x45, 0x08, 0x49, 0x8B, 0x7D, 0x00, 0x48, 0x29, 0xF1, 0x48, 0x39, 0xC1, 0x48, 0x89,
    0xCB, 0x48, 0x0F, 0x47, 0xD8, 0x48, 0x85, 0xDB, 0x75, 0x2A, 0x49, 0x39, 0xC4, 0x49, 0x0F, 0x46,
    0xC4, 0x48, 0x89, 0xC3, 0x48, 0x85, 0xC0, 0x75, 0x3B, 0xC6, 0x07, 0x00, 0x48, 0x8B, 0x45, 0x58,
    0x48, 0x89, 0x45, 0x38, 0x48, 0x89, 0x45, 0x28, 0x4C, 0x89, 0xE0, 0x5B, 0x5D, 0x41, 0x5C, 0x41,
    0x5D, 0x41, 0x5E, 0xC3, 0x48, 0x89, 0xDA, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x49, 0x8B, 0x7D, 0x00,
    0x49, 0x8B, 0x45, 0x08, 0x48, 0x01, 0xDF, 0x48, 0x29, 0xD8, 0x49, 0x89, 0x7D, 0x00, 0x49, 0x89,
    0x45, 0x08, 0xEB, 0xB6, 0x48, 0x89, 0xC2, 0x4C, 0x89, 0xF6, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x49,
    0x8B, 0x7D, 0x00, 0x49, 0x29, 0x5D, 0x08, 0x48, 0x01, 0xDF, 0x49, 0x89, 0x7D, 0x00, 0xEB, 0xA9]
  instrs := [(0x0, 2), (0x2, 3), (0x5, 2), (0x7, 2), (0x9, 3), (0xc, 1), (0xd, 3), (0x10, 1),
    (0x11, 7), (0x18, 4), (0x1c, 4), (0x20, 4), (0x24, 4), (0x28, 3), (0x2b, 3), (0x2e, 3),
    (0x31, 4), (0x35, 3), (0x38, 2), (0x3a, 3), (0x3d, 4), (0x41, 3), (0x44, 3), (0x47, 2),
    (0x49, 3), (0x4c, 4), (0x50, 4), (0x54, 4), (0x58, 3), (0x5b, 1), (0x5c, 1), (0x5d, 2),
    (0x5f, 2), (0x61, 2), (0x63, 1), (0x64, 3), (0x67, 5), (0x6c, 4), (0x70, 4), (0x74, 3),
    (0x77, 3), (0x7a, 4), (0x7e, 4), (0x82, 2), (0x84, 3), (0x87, 3), (0x8a, 5), (0x8f, 4),
    (0x93, 4), (0x97, 3), (0x9a, 4), (0x9e, 2)]
  relocs := [⟨0x68, .plt32, "memcpy", (-4)⟩, ⟨0x8b, .plt32, "memcpy", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x7 (.node 0x10 (.node 0x2e (.node 0x5d .nil .nil)
    (.node 0x8f .nil .nil)) (.node 0x47 (.node 0x74 .nil .nil) .nil)) (.node 0x20 (.node 0x3a
    (.node 0x64 .nil .nil) (.node 0x9e .nil .nil)) (.node 0x54 (.node 0x82 .nil .nil) .nil)))
    (.node 0xc (.node 0x18 (.node 0x35 (.node 0x61 .nil .nil) (.node 0x97 .nil .nil)) (.node 0x4c
    (.node 0x7a .nil .nil) .nil)) (.node 0x28 (.node 0x41 (.node 0x6c .nil .nil) .nil) (.node 0x5b
    (.node 0x87 .nil .nil) .nil)))) (.node 0x5 (.node 0x9 (.node 0x11 (.node 0x31
    (.node 0x5f .nil .nil) (.node 0x93 .nil .nil)) (.node 0x49 (.node 0x77 .nil .nil) .nil))
    (.node 0x24 (.node 0x3d (.node 0x67 .nil .nil) .nil) (.node 0x58
    (.node 0x84 .nil .nil) .nil))) (.node 0xd (.node 0x1c (.node 0x38 (.node 0x63 .nil .nil)
    (.node 0x9a .nil .nil)) (.node 0x50 (.node 0x7e .nil .nil) .nil)) (.node 0x2b (.node 0x44
    (.node 0x70 .nil .nil) .nil) (.node 0x5c (.node 0x8a .nil .nil) .nil)))))
  firsts := (.node 0x0 (.node 0xa (.node 0x18 (.node 0x2f .nil .nil) .nil) (.node 0x25 .nil .nil))
    (.node 0x13 (.node 0x23 .nil .nil) (.node 0x2c .nil .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (.node [2, 2, 2, 2, 3, 2, 2, 2, 1]
    (.node [1, 2, 1, 1, 2, 3, 3, 3, 3, 3, 3] (.node [2, 1, 2, 1, 0] .nil .nil) .nil)
    (.node [2, 2, 2, 2, 1, 1, 0] .nil .nil)) (.node [3, 2, 2, 2, 1] (.node [2, 3] .nil .nil)
    (.node [2, 2, 3] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffc (.node 0x6dff81ffc0fff4 (.node 0x6dff81ffc09ff6
    (.node 0x6dff81ffc0bf7e .nil .nil) .nil) (.node 0x6dff81ffc0ff7e .nil .nil))
    (.node 0x6dff81ffc0fff7 (.node 0x6dff81ffc0fffb .nil .nil) (.node 0x6dff81ffc0ffbb .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 47) (movR64M64Effect (π.pc code 47) 7 (.base 13 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 47) (ForAllInputs (DataLoadPre (π.pc code 47) (fun s => AddrMode.addr (.base 13 (.d8 0x0)) s ((π.pc code 47) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 47) 7 (.base 13 (.d8 0x0))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.exec (π.pc code 48) (ForAllInputs (DataRmwPre (π.pc code 48) (fun s => AddrMode.addr (.base 13 (.d8 0x8)) s ((π.pc code 48) + BitVec.ofNat 64 4)) 8)) (subMREffect (π.pc code 48) 4 64 3 (.base 13 (.d8 0x8))) (Reg.operands [.gpr 3, .gpr 13] [])) #v[3, 13]
    (.letOp (n := 58) (.out (π.pc code 49) (addR64R64Effect (π.pc code 49) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 3] []) (.reg (.gpr 7))) #v[55, 3]
    (.letOp (n := 59) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (addR64R64Effect (π.pc code 49) 7 3) (Reg.operands [.gpr 7, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 60) (.exec (π.pc code 50) (ForAllInputs (DataStorePre (π.pc code 50) (fun s => AddrMode.addr (.base 13 (.d8 0x0)) s ((π.pc code 50) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 50) 7 (.base 13 (.d8 0x0))) (Reg.operands [.gpr 7, .gpr 13] [])) #v[58, 13]
    (.terminate (.br ⟨.local 3, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 44) (movR64R64Effect (π.pc code 44) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (movR64R64Effect (π.pc code 44) 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 45) (movR64R64Effect (π.pc code 45) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (movR64R64Effect (π.pc code 45) 6 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 46) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 47)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 46) (ForAllInputs (DataPushPre (π.pc code 46))) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 47)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 47⟩) #v[]
    (.terminate (.call ⟨.fn "memcpy", RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 59), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 7, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 37) (movR64M64Effect (π.pc code 37) 7 (.base 13 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 37) (ForAllInputs (DataLoadPre (π.pc code 37) (fun s => AddrMode.addr (.base 13 (.d8 0x0)) s ((π.pc code 37) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 37) 7 (.base 13 (.d8 0x0))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 38) (movR64M64Effect (π.pc code 38) 0 (.base 13 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 38) (ForAllInputs (DataLoadPre (π.pc code 38) (fun s => AddrMode.addr (.base 13 (.d8 0x8)) s ((π.pc code 38) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 38) 0 (.base 13 (.d8 0x8))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 59) (.out (π.pc code 39) (addR64R64Effect (π.pc code 39) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 3] []) (.reg (.gpr 7))) #v[55, 3]
    (.letOp (n := 60) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (addR64R64Effect (π.pc code 39) 7 3) (Reg.operands [.gpr 7, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 61) (.out (π.pc code 40) (subR64R64Effect (π.pc code 40) 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 3] []) (.reg (.gpr 0))) #v[57, 3]
    (.letOp (n := 62) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (subR64R64Effect (π.pc code 40) 0 3) (Reg.operands [.gpr 0, .gpr 3] [])) #v[57, 3]
    (.letOp (n := 63) (.exec (π.pc code 41) (ForAllInputs (DataStorePre (π.pc code 41) (fun s => AddrMode.addr (.base 13 (.d8 0x0)) s ((π.pc code 41) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 41) 7 (.base 13 (.d8 0x0))) (Reg.operands [.gpr 7, .gpr 13] [])) #v[59, 13]
    (.letOp (n := 64) (.exec (π.pc code 42) (ForAllInputs (DataStorePre (π.pc code 42) (fun s => AddrMode.addr (.base 13 (.d8 0x8)) s ((π.pc code 42) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 42) 0 (.base 13 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 13] [])) #v[61, 13]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 35) (movR64R64Effect (π.pc code 35) 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (movR64R64Effect (π.pc code 35) 2 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 36) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 37)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 36) (ForAllInputs (DataPushPre (π.pc code 36))) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 37)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 37⟩) #v[]
    (.terminate (.call ⟨.fn "memcpy", RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 5, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 24) (ForAllInputs (DataStorePre (π.pc code 24) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 24) + BitVec.ofNat 64 3)) 1)) (movM8Imm8Effect (π.pc code 24) (.base 7 .none) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 56) (.out (π.pc code 25) (movR64M64Effect (π.pc code 25) 0 (.base 5 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 57) (.exec (π.pc code 25) (ForAllInputs (DataLoadPre (π.pc code 25) (fun s => AddrMode.addr (.base 5 (.d8 0x58)) s ((π.pc code 25) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 25) 0 (.base 5 (.d8 0x58))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 26) (ForAllInputs (DataStorePre (π.pc code 26) (fun s => AddrMode.addr (.base 5 (.d8 0x38)) s ((π.pc code 26) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 26) 0 (.base 5 (.d8 0x38))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[56, 5]
    (.letOp (n := 59) (.exec (π.pc code 27) (ForAllInputs (DataStorePre (π.pc code 27) (fun s => AddrMode.addr (.base 5 (.d8 0x28)) s ((π.pc code 27) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 27) 0 (.base 5 (.d8 0x28))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[56, 5]
    (.letOp (n := 60) (.out (π.pc code 28) (movR64R64Effect (π.pc code 28) 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 61) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (movR64R64Effect (π.pc code 28) 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 62) (.out (π.pc code 29) (popR64Effect (π.pc code 29) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 63) (.out (π.pc code 29) (popR64Effect (π.pc code 29) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 29) (ForAllInputs (DataPopPre (π.pc code 29))) (popR64Effect (π.pc code 29) 1 3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.out (π.pc code 30) (popR64Effect (π.pc code 30) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[63]
    (.letOp (n := 66) (.out (π.pc code 30) (popR64Effect (π.pc code 30) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 30) (ForAllInputs (DataPopPre (π.pc code 30))) (popR64Effect (π.pc code 30) 1 5) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 68) (.out (π.pc code 31) (popR64Effect (π.pc code 31) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[66]
    (.letOp (n := 69) (.out (π.pc code 31) (popR64Effect (π.pc code 31) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 31) (ForAllInputs (DataPopPre (π.pc code 31))) (popR64Effect (π.pc code 31) 2 12) (Reg.operands [.gpr 4] [])) #v[66]
    (.letOp (n := 71) (.out (π.pc code 32) (popR64Effect (π.pc code 32) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[69]
    (.letOp (n := 72) (.out (π.pc code 32) (popR64Effect (π.pc code 32) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 73) (.exec (π.pc code 32) (ForAllInputs (DataPopPre (π.pc code 32))) (popR64Effect (π.pc code 32) 2 13) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 74) (.out (π.pc code 33) (popR64Effect (π.pc code 33) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[72]
    (.letOp (n := 75) (.out (π.pc code 33) (popR64Effect (π.pc code 33) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[72]
    (.letOp (n := 76) (.exec (π.pc code 33) (ForAllInputs (DataPopPre (π.pc code 33))) (popR64Effect (π.pc code 33) 2 14) (Reg.operands [.gpr 4] [])) #v[72]
    (.letOp (n := 77) (.out (π.pc code 34) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[75]
    (.letOp (n := 78) (.out (π.pc code 34) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[75]
    (.letOp (n := 79) (.exec (π.pc code 34) (ForAllInputs (DataRetPre (π.pc code 34))) (retEffect) (Reg.operands [.gpr 4] [])) #v[75]
    (.terminate (.ret (RegMap.args [(0, 60), (1, 1), (2, 2), (3, 62), (4, 78), (5, 65), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 68), (13, 71), (14, 74), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80) (some ⟨77, by decide⟩)))))))))))))))))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (cmpR64R64Effect (π.pc code 19) 12 0) (EffectPart.reads (.flag .CF) [.gpr 12, .gpr 0] []) (.flag .CF)) #v[12, 0]
    (.letOp (n := 56) (.out (π.pc code 19) (cmpR64R64Effect (π.pc code 19) 12 0) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 0] []) (.flag .ZF)) #v[12, 0]
    (.letOp (n := 57) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (cmpR64R64Effect (π.pc code 19) 12 0) (Reg.operands [.gpr 12, .gpr 0] [])) #v[12, 0]
    (.letOp (n := 58) (.out (π.pc code 20) (atFlags (condHolds 6) (cmovR64R64Effect (π.pc code 20) 4 0 12)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF]) (.reg (.gpr 0))) #v[0, 12, 55, 56]
    (.letOp (n := 59) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (atFlags (condHolds 6) (cmovR64R64Effect (π.pc code 20) 4 0 12)) (Reg.operands [.gpr 0, .gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF])) #v[0, 12, 55, 56]
    (.letOp (n := 60) (.out (π.pc code 21) (movR64R64Effect (π.pc code 21) 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[58]
    (.letOp (n := 61) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR64R64Effect (π.pc code 21) 3 0) (Reg.operands [.gpr 0] [])) #v[58]
    (.letOp (n := 62) (.out (π.pc code 22) (testR64R64Effect (π.pc code 22) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[58, 58]
    (.letOp (n := 63) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (testR64R64Effect (π.pc code 22) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[58, 58]
    (.letOp (n := 64) (.pure (condOp 5)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 6, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 3, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (movR64M64Effect (π.pc code 10) 1 (.base 7 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 10) (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.base 7 (.d8 0x28)) s ((π.pc code 10) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 10) 1 (.base 7 (.d8 0x28))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 11) (movR64M64Effect (π.pc code 11) 0 (.base 13 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 11) (ForAllInputs (DataLoadPre (π.pc code 11) (fun s => AddrMode.addr (.base 13 (.d8 0x8)) s ((π.pc code 11) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 11) 0 (.base 13 (.d8 0x8))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 59) (.out (π.pc code 12) (movR64M64Effect (π.pc code 12) 7 (.base 13 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 60) (.exec (π.pc code 12) (ForAllInputs (DataLoadPre (π.pc code 12) (fun s => AddrMode.addr (.base 13 (.d8 0x0)) s ((π.pc code 12) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 12) 7 (.base 13 (.d8 0x0))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 61) (.out (π.pc code 13) (subR64R64Effect (π.pc code 13) 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 6] []) (.reg (.gpr 1))) #v[55, 6]
    (.letOp (n := 62) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (subR64R64Effect (π.pc code 13) 1 6) (Reg.operands [.gpr 1, .gpr 6] [])) #v[55, 6]
    (.letOp (n := 63) (.out (π.pc code 14) (cmpR64R64Effect (π.pc code 14) 1 0) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 0] []) (.flag .CF)) #v[61, 57]
    (.letOp (n := 64) (.out (π.pc code 14) (cmpR64R64Effect (π.pc code 14) 1 0) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 0] []) (.flag .ZF)) #v[61, 57]
    (.letOp (n := 65) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (cmpR64R64Effect (π.pc code 14) 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[61, 57]
    (.letOp (n := 66) (.out (π.pc code 15) (movR64R64Effect (π.pc code 15) 3 1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 1] []) (.reg (.gpr 3))) #v[61]
    (.letOp (n := 67) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR64R64Effect (π.pc code 15) 3 1) (Reg.operands [.gpr 1] [])) #v[61]
    (.letOp (n := 68) (.out (π.pc code 16) (atFlags (condHolds 7) (cmovR64R64Effect (π.pc code 16) 4 3 0)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF]) (.reg (.gpr 3))) #v[66, 57, 63, 64]
    (.letOp (n := 69) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (atFlags (condHolds 7) (cmovR64R64Effect (π.pc code 16) 4 3 0)) (Reg.operands [.gpr 3, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF])) #v[66, 57, 63, 64]
    (.letOp (n := 70) (.out (π.pc code 17) (testR64R64Effect (π.pc code 17) 3 3) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 3] []) (.flag .ZF)) #v[68, 68]
    (.letOp (n := 71) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (testR64R64Effect (π.pc code 17) 3 3) (Reg.operands [.gpr 3, .gpr 3] [])) #v[68, 68]
    (.letOp (n := 72) (.pure (condOp 5)) #v[70]
    (.terminate (.condBr (Fin.last 72) ⟨.local 4, RegMap.args [(0, 57), (1, 61), (2, 2), (3, 68), (4, 4), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ ⟨.local 2, RegMap.args [(0, 57), (1, 61), (2, 2), (3, 68), (4, 4), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[4, 14]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[4, 14]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 14 6) (EffectPart.reads (.reg (.gpr 14)) [.gpr 6] []) (.reg (.gpr 14))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 14 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[55, 13]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[55, 13]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[59, 12]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[59, 12]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 12 2) (EffectPart.reads (.reg (.gpr 12)) [.gpr 2] []) (.reg (.gpr 12))) #v[2]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 12 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[61, 5]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[61, 5]
    (.letOp (n := 67) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 5 7) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7] []) (.reg (.gpr 5))) #v[7]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 5 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 69) (.out (π.pc code 7) (pushR64Effect (π.pc code 7) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[65, 3]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (pushR64Effect (π.pc code 7) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[65, 3]
    (.letOp (n := 71) (.out (π.pc code 8) (movR64M64Effect (π.pc code 8) 13 (.base 7 (.d32 0x98))) (EffectPart.reads (.reg (.gpr 13)) [.gpr 7] []) (.reg (.gpr 13))) #v[7]
    (.letOp (n := 72) (.exec (π.pc code 8) (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.base 7 (.d32 0x98)) s ((π.pc code 8) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 8) 13 (.base 7 (.d32 0x98))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 73) (.out (π.pc code 9) (movR64M64Effect (π.pc code 9) 6 (.base 7 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[7]
    (.letOp (n := 74) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.base 7 (.d8 0x38)) s ((π.pc code 9) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 9) 6 (.base 7 (.d8 0x38))) (Reg.operands [.gpr 7] [])) #v[7]
    (.terminate (.br ⟨.local 1, RegMap.args [(2, 2), (3, 3), (4, 69), (5, 67), (6, 73), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 71), (14, 57), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩)))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node
    (b5 π) .nil .nil)) (.node (b2 π) (.node (b4 π) .nil .nil) (.node (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"sn_write", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x410192 : Nat := 0
noncomputable abbrev block_0x4101ae : Nat := 1
noncomputable abbrev block_0x4101cc : Nat := 2
noncomputable abbrev block_0x4101db : Nat := 3
noncomputable abbrev block_0x4101f6 : Nat := 4
noncomputable abbrev block_0x4101fe : Nat := 5
noncomputable abbrev block_0x410216 : Nat := 6
noncomputable abbrev block_0x410221 : Nat := 7

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 8 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 8 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.sn_write
