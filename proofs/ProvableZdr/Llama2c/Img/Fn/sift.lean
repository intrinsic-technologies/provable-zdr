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
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.sift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x57, 0x41, 0x56, 0x49, 0x89, 0xFE, 0x41, 0x55, 0x49, 0x89, 0xD5, 0x41, 0x54, 0x55, 0xBD,
    0x01, 0x00, 0x00, 0x00, 0x53, 0x44, 0x89, 0xC3, 0x48, 0x81, 0xEC, 0xC8, 0x03, 0x00, 0x00, 0x48,
    0x89, 0x74, 0x24, 0x28, 0x48, 0x8D, 0x44, 0x24, 0x30, 0x48, 0xF7, 0xDE, 0x48, 0x89, 0x7C, 0x24,
    0x10, 0x49, 0x89, 0xF7, 0x48, 0x89, 0x4C, 0x24, 0x08, 0x4C, 0x89, 0x4C, 0x24, 0x20, 0x48, 0x89,
    0x7C, 0x24, 0x30, 0x48, 0x89, 0x44, 0x24, 0x18, 0xEB, 0x22, 0x48, 0x8B, 0x54, 0x24, 0x08, 0x4C,
    0x89, 0xE6, 0x4C, 0x89, 0xF7, 0x41, 0xFF, 0xD5, 0x85, 0xC0, 0x78, 0x77, 0x83, 0xEB, 0x01, 0x48,
    0x8B, 0x44, 0x24, 0x18, 0x4C, 0x89, 0x34, 0xE8, 0x48, 0x83, 0xC5, 0x01, 0x83, 0xFB, 0x01, 0x7E,
    0x3F, 0x48, 0x8B, 0x74, 0x24, 0x20, 0x48, 0x63, 0xC3, 0x4C, 0x89, 0xF9, 0x4F, 0x8D, 0x24, 0x3E,
    0x48, 0x8B, 0x54, 0x24, 0x08, 0x48, 0x8B, 0x7C, 0x24, 0x10, 0x48, 0x2B, 0x4C, 0xC6, 0xF0, 0x49,
    0x01, 0xCE, 0x4C, 0x89, 0xF6, 0x41, 0xFF, 0xD5, 0x85, 0xC0, 0x78, 0xAE, 0x48, 0x8B, 0x54, 0x24,
    0x08, 0x48, 0x8B, 0x7C, 0x24, 0x10, 0x4C, 0x89, 0xE6, 0x41, 0xFF, 0xD5, 0x85, 0xC0, 0x78, 0x9A,
    0x48, 0x8B, 0x74, 0x24, 0x18, 0x48, 0x8B, 0x7C, 0x24, 0x28, 0x89, 0xEA, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x48, 0x81, 0xC4, 0xC8, 0x03, 0x00, 0x00, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E,
    0x41, 0x5F, 0xC3, 0x83, 0xEB, 0x02, 0x4D, 0x89, 0xE6, 0xEB, 0x84]
  instrs := [(0x0, 2), (0x2, 2), (0x4, 3), (0x7, 2), (0x9, 3), (0xc, 2), (0xe, 1), (0xf, 5),
    (0x14, 1), (0x15, 3), (0x18, 7), (0x1f, 5), (0x24, 5), (0x29, 3), (0x2c, 5), (0x31, 3),
    (0x34, 5), (0x39, 5), (0x3e, 5), (0x43, 5), (0x48, 2), (0x4a, 5), (0x4f, 3), (0x52, 3),
    (0x55, 3), (0x58, 2), (0x5a, 2), (0x5c, 3), (0x5f, 5), (0x64, 4), (0x68, 4), (0x6c, 3),
    (0x6f, 2), (0x71, 5), (0x76, 3), (0x79, 3), (0x7c, 4), (0x80, 5), (0x85, 5), (0x8a, 5),
    (0x8f, 3), (0x92, 3), (0x95, 3), (0x98, 2), (0x9a, 2), (0x9c, 5), (0xa1, 5), (0xa6, 3),
    (0xa9, 3), (0xac, 2), (0xae, 2), (0xb0, 5), (0xb5, 5), (0xba, 2), (0xbc, 5), (0xc1, 7),
    (0xc8, 1), (0xc9, 1), (0xca, 2), (0xcc, 2), (0xce, 2), (0xd0, 2), (0xd2, 1), (0xd3, 3),
    (0xd6, 3), (0xd9, 2)]
  relocs := [⟨0xbd, .plt32, "cycle", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x7 (.node 0xf (.node 0x31 (.node 0x6c
    (.node 0xd3 .nil .nil) .nil) (.node 0xa6 .nil .nil)) (.node 0x52 (.node 0x8a .nil .nil)
    (.node 0xc1 .nil .nil))) (.node 0x1f (.node 0x43 (.node 0x79 .nil .nil)
    (.node 0xb0 .nil .nil)) (.node 0x5c (.node 0x98 .nil .nil) (.node 0xcc .nil .nil))))
    (.node 0xc (.node 0x15 (.node 0x39 (.node 0x71 (.node 0xd9 .nil .nil) .nil)
    (.node 0xac .nil .nil)) (.node 0x58 (.node 0x92 .nil .nil) (.node 0xc9 .nil .nil)))
    (.node 0x29 (.node 0x4a (.node 0x80 .nil .nil) (.node 0xba .nil .nil)) (.node 0x64
    (.node 0x9c .nil .nil) (.node 0xd0 .nil .nil))))) (.node 0x4 (.node 0x9 (.node 0x14
    (.node 0x34 (.node 0x6f (.node 0xd6 .nil .nil) .nil) (.node 0xa9 .nil .nil)) (.node 0x55
    (.node 0x8f .nil .nil) (.node 0xc8 .nil .nil))) (.node 0x24 (.node 0x48 (.node 0x7c .nil .nil)
    (.node 0xb5 .nil .nil)) (.node 0x5f (.node 0x9a .nil .nil) (.node 0xce .nil .nil))))
    (.node 0xe (.node 0x18 (.node 0x3e (.node 0x76 .nil .nil) (.node 0xae .nil .nil)) (.node 0x5a
    (.node 0x95 .nil .nil) (.node 0xca .nil .nil))) (.node 0x2c (.node 0x4f (.node 0x85 .nil .nil)
    (.node 0xbc .nil .nil)) (.node 0x68 (.node 0xa1 .nil .nil) (.node 0xd2 .nil .nil))))))
  firsts := (.node 0x0 (.node 0xb (.node 0x19 (.node 0x21 .nil .nil) (.node 0x33 .nil .nil))
    (.node 0x1c (.node 0x2d .nil .nil) (.node 0x3f .nil .nil))) (.node 0x15 (.node 0x1b
    (.node 0x2b .nil .nil) (.node 0x37 .nil .nil)) (.node 0x1f (.node 0x31 .nil .nil) .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (.node [1, 2, 2, 1, 2, 1, 1, 1, 1, 0] (.node [2, 1]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 4] .nil .nil) (.node [2, 2, 2, 3] .nil .nil))
    (.node [2, 1, 2] (.node [2, 2, 2, 4] .nil .nil) (.node [2, 2, 0] .nil .nil)))
    (.node [2, 2, 2, 4] (.node [2] (.node [2, 1] .nil .nil)
    (.node [2, 3, 3, 3, 3, 3, 3, 3] .nil .nil)) (.node [4, 1] (.node [2, 1] .nil .nil) .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc07ffa (.node 0x6dff81ffc0ff3b
    (.node 0x6dff81ffc0ef38 .nil .nil) (.node 0x6dff81ffc0ff3b .nil .nil)) (.node 0x6dff81ffc0ff3a
    (.node 0x6dff81ffc0ff3b .nil .nil) (.node 0x6dff81ffc0bf3a .nil .nil)))
    (.node 0x6dff81ffc0ff3b (.node 0x6dff81ffc0ff3a (.node 0x6dff81ffc0ff3b .nil .nil)
    (.node 0x6dff81ffc00fd7 .nil .nil)) (.node 0x6dff81ffc0ff3b
    (.node 0x6dff81ffc0ff3b .nil .nil) .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 63) (subR32Imm8Effect (π.pc code 63) 3 3 0x2) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (subR32Imm8Effect (π.pc code 63) 3 3 0x2) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 64) (movR64R64Effect (π.pc code 64) 14 12) (EffectPart.reads (.reg (.gpr 14)) [.gpr 12] []) (.reg (.gpr 14))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (movR64R64Effect (π.pc code 64) 14 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 5, RegMap.args [(1, 1), (3, 55), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 55) (addR64Imm32Effect (π.pc code 55) 4 0x3c8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (addR64Imm32Effect (π.pc code 55) 4 0x3c8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 56) (popR64Effect (π.pc code 56) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 56) (popR64Effect (π.pc code 56) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 56) (ForAllInputs (DataPopPre (π.pc code 56))) (popR64Effect (π.pc code 56) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 57) (popR64Effect (π.pc code 57) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 57) (popR64Effect (π.pc code 57) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 57) (ForAllInputs (DataPopPre (π.pc code 57))) (popR64Effect (π.pc code 57) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 58) (popR64Effect (π.pc code 58) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 58) (popR64Effect (π.pc code 58) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 58) (ForAllInputs (DataPopPre (π.pc code 58))) (popR64Effect (π.pc code 58) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 59) (popR64Effect (π.pc code 59) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 59) (popR64Effect (π.pc code 59) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 59) (ForAllInputs (DataPopPre (π.pc code 59))) (popR64Effect (π.pc code 59) 2 13) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 60) (popR64Effect (π.pc code 60) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 60) (popR64Effect (π.pc code 60) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 60) (ForAllInputs (DataPopPre (π.pc code 60))) (popR64Effect (π.pc code 60) 2 14) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 61) (popR64Effect (π.pc code 61) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 61) (popR64Effect (π.pc code 61) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 61) (ForAllInputs (DataPopPre (π.pc code 61))) (popR64Effect (π.pc code 61) 2 15) (Reg.operands [.gpr 4] [])) #v[70]
    (.letOp (n := 75) (.out (π.pc code 62) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[73]
    (.letOp (n := 76) (.out (π.pc code 62) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 62) (ForAllInputs (DataRetPre (π.pc code 62))) (retEffect) (Reg.operands [.gpr 4] [])) #v[73]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 76), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78) (some ⟨75, by decide⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 51) (movR64M64Effect (π.pc code 51) 6 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 51) (ForAllInputs (DataLoadPre (π.pc code 51) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 51) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 51) 6 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 52) (movR64M64Effect (π.pc code 52) 7 (.sib 4 none 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 52) (ForAllInputs (DataLoadPre (π.pc code 52) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 52) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 52) 7 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 53) (movR32R32Effect (π.pc code 53) 2 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (movR32R32Effect (π.pc code 53) 2 2 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 61) (.out (π.pc code 54) (callEffect (fun _ => (π.sym "cycle")) (π.pc code 55)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 54) (ForAllInputs (DataPushPre (π.pc code 54))) (callEffect (fun _ => (π.sym "cycle")) (π.pc code 55)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 55⟩) #v[]
    (.terminate (.call ⟨.fn "cycle", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 61), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 12, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 49) (testR32R32Effect (π.pc code 49) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (testR32R32Effect (π.pc code 49) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 2, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 11, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 45) (movR64M64Effect (π.pc code 45) 2 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 45) (ForAllInputs (DataLoadPre (π.pc code 45) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 45) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 45) 2 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 46) (movR64M64Effect (π.pc code 46) 7 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 46) (ForAllInputs (DataLoadPre (π.pc code 46) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 46) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 46) 7 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 47) (movR64R64Effect (π.pc code 47) 6 12) (EffectPart.reads (.reg (.gpr 6)) [.gpr 12] []) (.reg (.gpr 6))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (movR64R64Effect (π.pc code 47) 6 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 61) (.out (π.pc code 48) (callEffect (fun s => (Operand.reg 13 : Operand 64).read s) (π.pc code 49)) (EffectPart.reads (.target) [.gpr 4, .gpr 13] []) (.target)) #v[4, 13]
    (.letOp (n := 62) (.out (π.pc code 48) (callEffect (fun s => (Operand.reg 13 : Operand 64).read s) (π.pc code 49)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[4, 13]
    (.letOp (n := 63) (.exec (π.pc code 48) (ForAllInputs (DataCallPre (π.pc code 48) (fun s => (Operand.reg 13 : Operand 64).read s))) (callEffect (fun s => (Operand.reg 13 : Operand 64).read s) (π.pc code 49)) (Reg.operands [.gpr 4, .gpr 13] [])) #v[4, 13]
    (.letOp (n := 64) (.const ⟨64, π.pc code 49⟩) #v[]
    (.terminate (.switchCall ⟨61, by decide⟩ (VM.functionEdges π ["wrapper_cmp"] (RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 62), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65)) { target := .local 10, kept := #v[], arity := rfl, guard := some (Fin.last 64) })))))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 43) (testR32R32Effect (π.pc code 43) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (testR32R32Effect (π.pc code 43) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 2, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 9, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 33) (movR64M64Effect (π.pc code 33) 6 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 33) (ForAllInputs (DataLoadPre (π.pc code 33) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 33) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 33) 6 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 34) (movsxdR64R32Effect (π.pc code 34) 3 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (movsxdR64R32Effect (π.pc code 34) 3 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 35) (movR64R64Effect (π.pc code 35) 1 15) (EffectPart.reads (.reg (.gpr 1)) [.gpr 15] []) (.reg (.gpr 1))) #v[15]
    (.letOp (n := 60) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (movR64R64Effect (π.pc code 35) 1 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 61) (.out (π.pc code 36) (leaR64Effect (π.pc code 36) 12 (.sib 14 (some 15) 0 .none)) (EffectPart.reads (.reg (.gpr 12)) [.gpr 14, .gpr 15] []) (.reg (.gpr 12))) #v[14, 15]
    (.letOp (n := 62) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (leaR64Effect (π.pc code 36) 12 (.sib 14 (some 15) 0 .none)) (Reg.operands [.gpr 14, .gpr 15] [])) #v[14, 15]
    (.letOp (n := 63) (.out (π.pc code 37) (movR64M64Effect (π.pc code 37) 2 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 37) (ForAllInputs (DataLoadPre (π.pc code 37) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 37) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 37) 2 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.out (π.pc code 38) (movR64M64Effect (π.pc code 38) 7 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 38) (ForAllInputs (DataLoadPre (π.pc code 38) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 38) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 38) 7 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.out (π.pc code 39) (subR64M64Effect (π.pc code 39) 1 (.sib 6 (some 0) 3 (.d8 0xf0))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 6, .gpr 0] []) (.reg (.gpr 1))) #v[59, 55, 57]
    (.letOp (n := 68) (.exec (π.pc code 39) (ForAllInputs (DataLoadPre (π.pc code 39) (fun s => AddrMode.addr (.sib 6 (some 0) 3 (.d8 0xf0)) s ((π.pc code 39) + BitVec.ofNat 64 5)) 8)) (subR64M64Effect (π.pc code 39) 1 (.sib 6 (some 0) 3 (.d8 0xf0))) (Reg.operands [.gpr 1, .gpr 6, .gpr 0] [])) #v[59, 55, 57]
    (.letOp (n := 69) (.out (π.pc code 40) (addR64R64Effect (π.pc code 40) 14 1) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 1] []) (.reg (.gpr 14))) #v[14, 67]
    (.letOp (n := 70) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (addR64R64Effect (π.pc code 40) 14 1) (Reg.operands [.gpr 14, .gpr 1] [])) #v[14, 67]
    (.letOp (n := 71) (.out (π.pc code 41) (movR64R64Effect (π.pc code 41) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[69]
    (.letOp (n := 72) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (movR64R64Effect (π.pc code 41) 6 14) (Reg.operands [.gpr 14] [])) #v[69]
    (.letOp (n := 73) (.out (π.pc code 42) (callEffect (fun s => (Operand.reg 13 : Operand 64).read s) (π.pc code 43)) (EffectPart.reads (.target) [.gpr 4, .gpr 13] []) (.target)) #v[4, 13]
    (.letOp (n := 74) (.out (π.pc code 42) (callEffect (fun s => (Operand.reg 13 : Operand 64).read s) (π.pc code 43)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[4, 13]
    (.letOp (n := 75) (.exec (π.pc code 42) (ForAllInputs (DataCallPre (π.pc code 42) (fun s => (Operand.reg 13 : Operand 64).read s))) (callEffect (fun s => (Operand.reg 13 : Operand 64).read s) (π.pc code 43)) (Reg.operands [.gpr 4, .gpr 13] [])) #v[4, 13]
    (.letOp (n := 76) (.const ⟨64, π.pc code 43⟩) #v[]
    (.terminate (.switchCall ⟨73, by decide⟩ (VM.functionEdges π ["wrapper_cmp"] (RegMap.args [(0, 57), (1, 67), (2, 63), (3, 3), (4, 74), (5, 5), (6, 71), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 13), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77)) { target := .local 8, kept := #v[], arity := rfl, guard := some (Fin.last 76) })))))))))))))))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (cmpR32Imm8Effect (π.pc code 31) 3 3 0x1) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.out (π.pc code 31) (cmpR32Imm8Effect (π.pc code 31) 3 3 0x1) (EffectPart.reads (.flag .SF) [.gpr 3] []) (.flag .SF)) #v[3]
    (.letOp (n := 57) (.out (π.pc code 31) (cmpR32Imm8Effect (π.pc code 31) 3 3 0x1) (EffectPart.reads (.flag .OF) [.gpr 3] []) (.flag .OF)) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (cmpR32Imm8Effect (π.pc code 31) 3 3 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 11, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 28) (movR64M64Effect (π.pc code 28) 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 28) (ForAllInputs (DataLoadPre (π.pc code 28) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 28) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 28) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 29) (ForAllInputs (DataStorePre (π.pc code 29) (fun s => AddrMode.addr (.sib 0 (some 5) 3 .none) s ((π.pc code 29) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 29) 14 (.sib 0 (some 5) 3 .none)) (Reg.operands [.gpr 14, .gpr 0, .gpr 5] [])) #v[14, 55, 5]
    (.letOp (n := 58) (.out (π.pc code 30) (addR64Imm8Effect (π.pc code 30) 5 0x1) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[5]
    (.letOp (n := 59) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (addR64Imm8Effect (π.pc code 30) 5 0x1) (Reg.operands [.gpr 5] [])) #v[5]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (subR32Imm8Effect (π.pc code 27) 3 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (subR32Imm8Effect (π.pc code 27) 3 3 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 5, RegMap.args [(1, 1), (3, 55), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (testR32R32Effect (π.pc code 25) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (testR32R32Effect (π.pc code 25) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 13, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 21) (movR64M64Effect (π.pc code 21) 2 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 21) (ForAllInputs (DataLoadPre (π.pc code 21) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 21) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 21) 2 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 22) (movR64R64Effect (π.pc code 22) 6 12) (EffectPart.reads (.reg (.gpr 6)) [.gpr 12] []) (.reg (.gpr 6))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR64R64Effect (π.pc code 22) 6 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 23) (movR64R64Effect (π.pc code 23) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (movR64R64Effect (π.pc code 23) 7 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 61) (.out (π.pc code 24) (callEffect (fun s => (Operand.reg 13 : Operand 64).read s) (π.pc code 25)) (EffectPart.reads (.target) [.gpr 4, .gpr 13] []) (.target)) #v[4, 13]
    (.letOp (n := 62) (.out (π.pc code 24) (callEffect (fun s => (Operand.reg 13 : Operand 64).read s) (π.pc code 25)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[4, 13]
    (.letOp (n := 63) (.exec (π.pc code 24) (ForAllInputs (DataCallPre (π.pc code 24) (fun s => (Operand.reg 13 : Operand 64).read s))) (callEffect (fun s => (Operand.reg 13 : Operand 64).read s) (π.pc code 25)) (Reg.operands [.gpr 4, .gpr 13] [])) #v[4, 13]
    (.letOp (n := 64) (.const ⟨64, π.pc code 25⟩) #v[]
    (.terminate (.switchCall ⟨61, by decide⟩ (VM.functionEdges π ["wrapper_cmp"] (RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 62), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65)) { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 64) })))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 11) (ForAllInputs (DataStorePre (π.pc code 11) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 11) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 11) 6 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.letOp (n := 56) (.out (π.pc code 12) (leaR64Effect (π.pc code 12) 0 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (leaR64Effect (π.pc code 12) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 13) (negR64Effect (π.pc code 13) 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 59) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (negR64Effect (π.pc code 13) 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 14) (ForAllInputs (DataStorePre (π.pc code 14) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 14) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 14) 7 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 4]
    (.letOp (n := 61) (.out (π.pc code 15) (movR64R64Effect (π.pc code 15) 15 6) (EffectPart.reads (.reg (.gpr 15)) [.gpr 6] []) (.reg (.gpr 15))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR64R64Effect (π.pc code 15) 15 6) (Reg.operands [.gpr 6] [])) #v[58]
    (.letOp (n := 63) (.exec (π.pc code 16) (ForAllInputs (DataStorePre (π.pc code 16) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 16) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 16) 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 4]
    (.letOp (n := 64) (.exec (π.pc code 17) (ForAllInputs (DataStorePre (π.pc code 17) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 17) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 17) 9 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.letOp (n := 65) (.exec (π.pc code 18) (ForAllInputs (DataStorePre (π.pc code 18) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 18) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 18) 7 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 4]
    (.letOp (n := 66) (.exec (π.pc code 19) (ForAllInputs (DataStorePre (π.pc code 19) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 19) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 19) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[56, 4]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 56), (1, 1), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 14 7) (EffectPart.reads (.reg (.gpr 14)) [.gpr 7] []) (.reg (.gpr 14))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 14 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[57, 13]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[57, 13]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 13 2) (EffectPart.reads (.reg (.gpr 13)) [.gpr 2] []) (.reg (.gpr 13))) #v[2]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 13 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[61, 12]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[61, 12]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[65, 5]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[65, 5]
    (.letOp (n := 69) (.out (π.pc code 7) (movR32Imm32Effect (π.pc code 7) 5 5 0x1) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR32Imm32Effect (π.pc code 7) 5 5 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 71) (.out (π.pc code 8) (pushR64Effect (π.pc code 8) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[67, 3]
    (.letOp (n := 72) (.exec (π.pc code 8) (ForAllInputs (DataPushPre (π.pc code 8))) (pushR64Effect (π.pc code 8) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[67, 3]
    (.letOp (n := 73) (.out (π.pc code 9) (movR32R32Effect (π.pc code 9) 3 3 8) (EffectPart.reads (.reg (.gpr 3)) [.gpr 8] []) (.reg (.gpr 3))) #v[8]
    (.letOp (n := 74) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR32R32Effect (π.pc code 9) 3 3 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 75) (.out (π.pc code 10) (subR64Imm32Effect (π.pc code 10) 4 0x3c8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[71]
    (.letOp (n := 76) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (subR64Imm32Effect (π.pc code 10) 4 0x3c8) (Reg.operands [.gpr 4] [])) #v[71]
    (.terminate (.br ⟨.local 1, RegMap.args [(1, 1), (2, 2), (3, 73), (4, 75), (5, 69), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 63), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩)))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) (.node (b11 π) .nil .nil))
    (.node (b5 π) (.node (b9 π) .nil .nil) (.node (b13 π) .nil .nil))) (.node (b2 π) (.node (b4 π)
    (.node (b8 π) .nil .nil) (.node (b12 π) .nil .nil)) (.node (b6 π) (.node
    (b10 π) .nil .nil) .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"sift", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x41032f : Nat := 0
noncomputable abbrev block_0x41034e : Nat := 1
noncomputable abbrev block_0x410379 : Nat := 2
noncomputable abbrev block_0x410387 : Nat := 3
noncomputable abbrev block_0x41038b : Nat := 4
noncomputable abbrev block_0x41038e : Nat := 5
noncomputable abbrev block_0x41039b : Nat := 6
noncomputable abbrev block_0x4103a0 : Nat := 7
noncomputable abbrev block_0x4103c7 : Nat := 8
noncomputable abbrev block_0x4103cb : Nat := 9
noncomputable abbrev block_0x4103db : Nat := 10
noncomputable abbrev block_0x4103df : Nat := 11
noncomputable abbrev block_0x4103f0 : Nat := 12
noncomputable abbrev block_0x410402 : Nat := 13

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 14 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 14 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.sift
