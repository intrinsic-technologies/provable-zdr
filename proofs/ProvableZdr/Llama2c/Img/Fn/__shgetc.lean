/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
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

namespace ProvableZdr.Llama2c.Img.Fn.__shgetc

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x55, 0x53, 0x48, 0x89, 0xFB, 0x48, 0x83, 0xEC, 0x08, 0x48, 0x8B, 0x57, 0x08, 0x48, 0x8B, 0x4F,
    0x58, 0x48, 0x8B, 0x87, 0xC0, 0x00, 0x00, 0x00, 0x48, 0x89, 0xD5, 0x48, 0x29, 0xCD, 0x48, 0x03,
    0xAF, 0xC8, 0x00, 0x00, 0x00, 0x48, 0x85, 0xC0, 0x74, 0x05, 0x48, 0x39, 0xE8, 0x7E, 0x62, 0x48,
    0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x53, 0x08, 0x48, 0x8B, 0x4B, 0x58, 0x85,
    0xC0, 0x78, 0x4E, 0x48, 0x8B, 0xB3, 0xC0, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x7B, 0x10, 0x48, 0x83,
    0xC5, 0x01, 0x48, 0x85, 0xF6, 0x74, 0x14, 0x49, 0x89, 0xF9, 0x48, 0x29, 0xEE, 0x49, 0x29, 0xD1,
    0x4C, 0x8D, 0x04, 0x32, 0x49, 0x39, 0xF1, 0x49, 0x0F, 0x4F, 0xF8, 0x48, 0x89, 0xCE, 0x48, 0x89,
    0xBB, 0xB8, 0x00, 0x00, 0x00, 0x48, 0x29, 0xD6, 0x48, 0x01, 0xEE, 0x48, 0x89, 0xB3, 0xC8, 0x00,
    0x00, 0x00, 0x48, 0x39, 0xD1, 0x72, 0x03, 0x88, 0x42, 0xFF, 0x48, 0x83, 0xC4, 0x08, 0x5B, 0x5D,
    0xC3, 0x48, 0x29, 0xD1, 0x48, 0x89, 0x93, 0xB8, 0x00, 0x00, 0x00, 0x48, 0xC7, 0x83, 0xC0, 0x00,
    0x00, 0x00, 0xFF, 0xFF, 0xFF, 0xFF, 0x48, 0x8D, 0x04, 0x29, 0x48, 0x89, 0x83, 0xC8, 0x00, 0x00,
    0x00, 0xB8, 0xFF, 0xFF, 0xFF, 0xFF, 0xEB, 0xD2]
  instrs := [(0x0, 1), (0x1, 1), (0x2, 3), (0x5, 4), (0x9, 4), (0xd, 4), (0x11, 7), (0x18, 3),
    (0x1b, 3), (0x1e, 7), (0x25, 3), (0x28, 2), (0x2a, 3), (0x2d, 2), (0x2f, 3), (0x32, 5),
    (0x37, 4), (0x3b, 4), (0x3f, 2), (0x41, 2), (0x43, 7), (0x4a, 4), (0x4e, 4), (0x52, 3),
    (0x55, 2), (0x57, 3), (0x5a, 3), (0x5d, 3), (0x60, 4), (0x64, 3), (0x67, 4), (0x6b, 3),
    (0x6e, 7), (0x75, 3), (0x78, 3), (0x7b, 7), (0x82, 3), (0x85, 2), (0x87, 3), (0x8a, 4),
    (0x8e, 1), (0x8f, 1), (0x90, 1), (0x91, 3), (0x94, 7), (0x9b, 11), (0xa6, 4), (0xaa, 7),
    (0xb1, 5), (0xb6, 2)]
  relocs := [⟨0x33, .plt32, "__uflow", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x5 (.node 0x18 (.node 0x32 (.node 0x6b .nil .nil)
    (.node 0xaa .nil .nil)) (.node 0x52 (.node 0x8a .nil .nil) .nil)) (.node 0x28 (.node 0x41
    (.node 0x7b .nil .nil) .nil) (.node 0x5d (.node 0x91 .nil .nil) .nil))) (.node 0xd (.node 0x1e
    (.node 0x3b (.node 0x75 .nil .nil) (.node 0xb6 .nil .nil)) (.node 0x57
    (.node 0x8f .nil .nil) .nil)) (.node 0x2d (.node 0x4a (.node 0x85 .nil .nil) .nil) (.node 0x64
    (.node 0x9b .nil .nil) .nil)))) (.node 0x2 (.node 0x9 (.node 0x1b (.node 0x37
    (.node 0x6e .nil .nil) (.node 0xb1 .nil .nil)) (.node 0x55 (.node 0x8e .nil .nil) .nil))
    (.node 0x2a (.node 0x43 (.node 0x82 .nil .nil) .nil) (.node 0x60
    (.node 0x94 .nil .nil) .nil))) (.node 0x11 (.node 0x25 (.node 0x3f
    (.node 0x78 .nil .nil) .nil) (.node 0x5a (.node 0x90 .nil .nil) .nil)) (.node 0x2f (.node 0x4e
    (.node 0x87 .nil .nil) .nil) (.node 0x67 (.node 0xa6 .nil .nil) .nil)))))
  firsts := (.node 0x0 (.node 0xc (.node 0x10 (.node 0x26 .nil .nil) .nil) (.node 0x19
    (.node 0x2b .nil .nil) .nil)) (.node 0xe (.node 0x14 (.node 0x27 .nil .nil) .nil)
    (.node 0x1f .nil .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (.node [4, 1] (.node [2, 2, 2, 1]
    (.node [1] .nil .nil) .nil) (.node [2, 2, 2, 2, 4, 2]
    (.node [2, 1, 1, 2, 1, 2, 0] .nil .nil) .nil)) (.node [2, 3] (.node [2, 2, 2, 2, 1]
    (.node [2, 3, 3, 3] .nil .nil) .nil) (.node [2, 1, 2, 2, 1, 2, 1] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fff8 (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fff9
    (.node 0x6dff81ffc0ffd7 .nil .nil) .nil) (.node 0x6dff81ffc0fcff
    (.node 0x6dff81ffc0fffe .nil .nil) .nil)) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff3f
    (.node 0x6dff81ffc0ffd7 .nil .nil) .nil) (.node 0x6dff81ffc0ffbf .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 43) (subR64R64Effect (π.pc code 43) 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 2] []) (.reg (.gpr 1))) #v[1, 2]
    (.letOp (n := 56) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (subR64R64Effect (π.pc code 43) 1 2) (Reg.operands [.gpr 1, .gpr 2] [])) #v[1, 2]
    (.letOp (n := 57) (.exec (π.pc code 44) (ForAllInputs (DataStorePre (π.pc code 44) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 44) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 44) 2 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[2, 3]
    (.letOp (n := 58) (.exec (π.pc code 45) (ForAllInputs (DataStorePre (π.pc code 45) (fun s => AddrMode.addr (.base 3 (.d32 0xc0)) s ((π.pc code 45) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (π.pc code 45) (.base 3 (.d32 0xc0)) 0xffffffff) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 46) (leaR64Effect (π.pc code 46) 0 (.sib 1 (some 5) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1, .gpr 5] []) (.reg (.gpr 0))) #v[55, 5]
    (.letOp (n := 60) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (leaR64Effect (π.pc code 46) 0 (.sib 1 (some 5) 0 .none)) (Reg.operands [.gpr 1, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 61) (.exec (π.pc code 47) (ForAllInputs (DataStorePre (π.pc code 47) (fun s => AddrMode.addr (.base 3 (.d32 0xc8)) s ((π.pc code 47) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 47) 0 (.base 3 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[59, 3]
    (.letOp (n := 62) (.out (π.pc code 48) (movR32Imm32Effect (π.pc code 48) 5 0 0xffffffff) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 63) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (movR32Imm32Effect (π.pc code 48) 5 0 0xffffffff) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 62), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (addR64Imm8Effect (π.pc code 39) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (addR64Imm8Effect (π.pc code 39) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 40) (popR64Effect (π.pc code 40) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 40) (popR64Effect (π.pc code 40) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 40) (ForAllInputs (DataPopPre (π.pc code 40))) (popR64Effect (π.pc code 40) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 41) (popR64Effect (π.pc code 41) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 41) (popR64Effect (π.pc code 41) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 41) (ForAllInputs (DataPopPre (π.pc code 41))) (popR64Effect (π.pc code 41) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 42) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[61]
    (.letOp (n := 64) (.out (π.pc code 42) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 42) (ForAllInputs (DataRetPre (π.pc code 42))) (retEffect) (Reg.operands [.gpr 4] [])) #v[61]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 64), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66) (some ⟨63, by decide⟩)))))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 38) (ForAllInputs (DataStorePre (π.pc code 38) (fun s => AddrMode.addr (.base 2 (.d8 0xff)) s ((π.pc code 38) + BitVec.ofNat 64 3)) 1)) (movM8R8Effect (π.pc code 38) 3 0 (.base 2 (.d8 0xff))) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 2]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (movR64R64Effect (π.pc code 31) 6 1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 1] []) (.reg (.gpr 6))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (movR64R64Effect (π.pc code 31) 6 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.exec (π.pc code 32) (ForAllInputs (DataStorePre (π.pc code 32) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 32) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 32) 7 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 7, .gpr 3] [])) #v[7, 3]
    (.letOp (n := 58) (.out (π.pc code 33) (subR64R64Effect (π.pc code 33) 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 2] []) (.reg (.gpr 6))) #v[55, 2]
    (.letOp (n := 59) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (subR64R64Effect (π.pc code 33) 6 2) (Reg.operands [.gpr 6, .gpr 2] [])) #v[55, 2]
    (.letOp (n := 60) (.out (π.pc code 34) (addR64R64Effect (π.pc code 34) 6 5) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 5] []) (.reg (.gpr 6))) #v[58, 5]
    (.letOp (n := 61) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (addR64R64Effect (π.pc code 34) 6 5) (Reg.operands [.gpr 6, .gpr 5] [])) #v[58, 5]
    (.letOp (n := 62) (.exec (π.pc code 35) (ForAllInputs (DataStorePre (π.pc code 35) (fun s => AddrMode.addr (.base 3 (.d32 0xc8)) s ((π.pc code 35) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 35) 6 (.base 3 (.d32 0xc8))) (Reg.operands [.gpr 6, .gpr 3] [])) #v[60, 3]
    (.letOp (n := 63) (.out (π.pc code 36) (cmpR64R64Effect (π.pc code 36) 1 2) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 2] []) (.flag .CF)) #v[1, 2]
    (.letOp (n := 64) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (cmpR64R64Effect (π.pc code 36) 1 2) (Reg.operands [.gpr 1, .gpr 2] [])) #v[1, 2]
    (.letOp (n := 65) (.pure (condOp 2)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 60), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 60), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (movR64R64Effect (π.pc code 25) 9 7) (EffectPart.reads (.reg (.gpr 9)) [.gpr 7] []) (.reg (.gpr 9))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (movR64R64Effect (π.pc code 25) 9 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 26) (subR64R64Effect (π.pc code 26) 6 5) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 5] []) (.reg (.gpr 6))) #v[6, 5]
    (.letOp (n := 58) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (subR64R64Effect (π.pc code 26) 6 5) (Reg.operands [.gpr 6, .gpr 5] [])) #v[6, 5]
    (.letOp (n := 59) (.out (π.pc code 27) (subR64R64Effect (π.pc code 27) 9 2) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 2] []) (.reg (.gpr 9))) #v[55, 2]
    (.letOp (n := 60) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (subR64R64Effect (π.pc code 27) 9 2) (Reg.operands [.gpr 9, .gpr 2] [])) #v[55, 2]
    (.letOp (n := 61) (.out (π.pc code 28) (leaR64Effect (π.pc code 28) 8 (.sib 2 (some 6) 0 .none)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 2, .gpr 6] []) (.reg (.gpr 8))) #v[2, 57]
    (.letOp (n := 62) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (leaR64Effect (π.pc code 28) 8 (.sib 2 (some 6) 0 .none)) (Reg.operands [.gpr 2, .gpr 6] [])) #v[2, 57]
    (.letOp (n := 63) (.out (π.pc code 29) (cmpR64R64Effect (π.pc code 29) 9 6) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 6] []) (.flag .ZF)) #v[59, 57]
    (.letOp (n := 64) (.out (π.pc code 29) (cmpR64R64Effect (π.pc code 29) 9 6) (EffectPart.reads (.flag .SF) [.gpr 9, .gpr 6] []) (.flag .SF)) #v[59, 57]
    (.letOp (n := 65) (.out (π.pc code 29) (cmpR64R64Effect (π.pc code 29) 9 6) (EffectPart.reads (.flag .OF) [.gpr 9, .gpr 6] []) (.flag .OF)) #v[59, 57]
    (.letOp (n := 66) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (cmpR64R64Effect (π.pc code 29) 9 6) (Reg.operands [.gpr 9, .gpr 6] [])) #v[59, 57]
    (.letOp (n := 67) (.out (π.pc code 30) (atFlags (condHolds 15) (cmovR64R64Effect (π.pc code 30) 4 7 8)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF]) (.reg (.gpr 7))) #v[7, 61, 63, 64, 65]
    (.letOp (n := 68) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (atFlags (condHolds 15) (cmovR64R64Effect (π.pc code 30) 4 7 8)) (Reg.operands [.gpr 7, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF])) #v[7, 61, 63, 64, 65]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 67), (8, 61), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (movR64M64Effect (π.pc code 20) 6 (.base 3 (.d32 0xc0))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 20) (ForAllInputs (DataLoadPre (π.pc code 20) (fun s => AddrMode.addr (.base 3 (.d32 0xc0)) s ((π.pc code 20) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 20) 6 (.base 3 (.d32 0xc0))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 21) (movR64M64Effect (π.pc code 21) 7 (.base 3 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 21) (ForAllInputs (DataLoadPre (π.pc code 21) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 21) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 21) 7 (.base 3 (.d8 0x10))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 22) (addR64Imm8Effect (π.pc code 22) 5 0x1) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (addR64Imm8Effect (π.pc code 22) 5 0x1) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 61) (.out (π.pc code 23) (testR64R64Effect (π.pc code 23) 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 62) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (testR64R64Effect (π.pc code 23) 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[55, 55]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 59), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 59), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 16) (movR64M64Effect (π.pc code 16) 2 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 16) (ForAllInputs (DataLoadPre (π.pc code 16) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 16) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 16) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 17) (movR64M64Effect (π.pc code 17) 1 (.base 3 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 17) (ForAllInputs (DataLoadPre (π.pc code 17) (fun s => AddrMode.addr (.base 3 (.d8 0x58)) s ((π.pc code 17) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 17) 1 (.base 3 (.d8 0x58))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 18) (testR32R32Effect (π.pc code 18) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 60) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (testR32R32Effect (π.pc code 18) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 61) (.pure (condOp 8)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 9, RegMap.args [(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 14) (movR64R64Effect (π.pc code 14) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (movR64R64Effect (π.pc code 14) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 15) (callEffect (fun _ => (π.sym "__uflow")) (π.pc code 16)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 15) (ForAllInputs (DataPushPre (π.pc code 15))) (callEffect (fun _ => (π.sym "__uflow")) (π.pc code 16)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 16⟩) #v[]
    (.terminate (.call ⟨.fn "__uflow", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (cmpR64R64Effect (π.pc code 12) 0 5) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 5] []) (.flag .ZF)) #v[0, 5]
    (.letOp (n := 56) (.out (π.pc code 12) (cmpR64R64Effect (π.pc code 12) 0 5) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 5] []) (.flag .SF)) #v[0, 5]
    (.letOp (n := 57) (.out (π.pc code 12) (cmpR64R64Effect (π.pc code 12) 0 5) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 5] []) (.flag .OF)) #v[0, 5]
    (.letOp (n := 58) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (cmpR64R64Effect (π.pc code 12) 0 5) (Reg.operands [.gpr 0, .gpr 5] [])) #v[0, 5]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[4, 5]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[4, 5]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.out (π.pc code 3) (subR64Imm8Effect (π.pc code 3) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (subR64Imm8Effect (π.pc code 3) 4 0x8) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64M64Effect (π.pc code 4) 2 (.base 7 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[7]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataLoadPre (π.pc code 4) (fun s => AddrMode.addr (.base 7 (.d8 0x8)) s ((π.pc code 4) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 4) 2 (.base 7 (.d8 0x8))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 65) (.out (π.pc code 5) (movR64M64Effect (π.pc code 5) 1 (.base 7 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataLoadPre (π.pc code 5) (fun s => AddrMode.addr (.base 7 (.d8 0x58)) s ((π.pc code 5) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 5) 1 (.base 7 (.d8 0x58))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 67) (.out (π.pc code 6) (movR64M64Effect (π.pc code 6) 0 (.base 7 (.d32 0xc0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataLoadPre (π.pc code 6) (fun s => AddrMode.addr (.base 7 (.d32 0xc0)) s ((π.pc code 6) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 6) 0 (.base 7 (.d32 0xc0))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 69) (.out (π.pc code 7) (movR64R64Effect (π.pc code 7) 5 2) (EffectPart.reads (.reg (.gpr 5)) [.gpr 2] []) (.reg (.gpr 5))) #v[63]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR64R64Effect (π.pc code 7) 5 2) (Reg.operands [.gpr 2] [])) #v[63]
    (.letOp (n := 71) (.out (π.pc code 8) (subR64R64Effect (π.pc code 8) 5 1) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 1] []) (.reg (.gpr 5))) #v[69, 65]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (subR64R64Effect (π.pc code 8) 5 1) (Reg.operands [.gpr 5, .gpr 1] [])) #v[69, 65]
    (.letOp (n := 73) (.out (π.pc code 9) (addR64M64Effect (π.pc code 9) 5 (.base 7 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 7] []) (.reg (.gpr 5))) #v[71, 7]
    (.letOp (n := 74) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.base 7 (.d32 0xc8)) s ((π.pc code 9) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 9) 5 (.base 7 (.d32 0xc8))) (Reg.operands [.gpr 5, .gpr 7] [])) #v[71, 7]
    (.letOp (n := 75) (.out (π.pc code 10) (testR64R64Effect (π.pc code 10) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[67, 67]
    (.letOp (n := 76) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (testR64R64Effect (π.pc code 10) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[67, 67]
    (.letOp (n := 77) (.pure (condOp 4)) #v[75]
    (.terminate (.condBr (Fin.last 77) ⟨.local 2, RegMap.args [(0, 67), (1, 65), (2, 63), (3, 59), (4, 61), (5, 73), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩ ⟨.local 1, RegMap.args [(0, 67), (1, 65), (2, 63), (3, 59), (4, 61), (5, 73), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩))))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node (b5 π) (.node
    (b9 π) .nil .nil) .nil)) (.node (b2 π) (.node (b4 π) (.node (b8 π) .nil .nil) .nil) (.node
    (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__shgetc", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40e351 : Nat := 0
noncomputable abbrev block_0x40e37b : Nat := 1
noncomputable abbrev block_0x40e380 : Nat := 2
noncomputable abbrev block_0x40e388 : Nat := 3
noncomputable abbrev block_0x40e394 : Nat := 4
noncomputable abbrev block_0x40e3a8 : Nat := 5
noncomputable abbrev block_0x40e3bc : Nat := 6
noncomputable abbrev block_0x40e3d8 : Nat := 7
noncomputable abbrev block_0x40e3db : Nat := 8
noncomputable abbrev block_0x40e3e2 : Nat := 9

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 10 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 10 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__shgetc
