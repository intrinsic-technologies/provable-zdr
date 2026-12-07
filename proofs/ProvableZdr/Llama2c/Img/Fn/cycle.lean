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
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.cycle

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x83, 0xFA, 0x01, 0x74, 0x75, 0x41, 0x56, 0x48, 0x63, 0xD2, 0x49, 0x89, 0xF6, 0x41, 0x55, 0x49,
    0x89, 0xFD, 0x41, 0x54, 0x4C, 0x8D, 0x24, 0xD6, 0x55, 0x53, 0x48, 0x81, 0xEC, 0x00, 0x01, 0x00,
    0x00, 0x49, 0x89, 0x24, 0x24, 0xEB, 0x1E, 0x48, 0x8B, 0x73, 0x08, 0x48, 0x8B, 0x3B, 0x48, 0x89,
    0xEA, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x01, 0x2B, 0x48, 0x83, 0xC3, 0x08, 0x4C, 0x39, 0xE3,
    0x75, 0xE5, 0x49, 0x29, 0xED, 0x4D, 0x85, 0xED, 0x74, 0x20, 0xBD, 0x00, 0x01, 0x00, 0x00, 0x49,
    0x8B, 0x36, 0x49, 0x8B, 0x3C, 0x24, 0x4C, 0x89, 0xF3, 0x49, 0x39, 0xED, 0x49, 0x0F, 0x46, 0xED,
    0x48, 0x89, 0xEA, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xEB, 0xD3, 0x48, 0x81, 0xC4, 0x00, 0x01, 0x00,
    0x00, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0xC3, 0xC3]
  instrs := [(0x0, 3), (0x3, 2), (0x5, 2), (0x7, 3), (0xa, 3), (0xd, 2), (0xf, 3), (0x12, 2),
    (0x14, 4), (0x18, 1), (0x19, 1), (0x1a, 7), (0x21, 4), (0x25, 2), (0x27, 4), (0x2b, 3),
    (0x2e, 3), (0x31, 5), (0x36, 3), (0x39, 4), (0x3d, 3), (0x40, 2), (0x42, 3), (0x45, 3),
    (0x48, 2), (0x4a, 5), (0x4f, 3), (0x52, 4), (0x56, 3), (0x59, 3), (0x5c, 4), (0x60, 3),
    (0x63, 5), (0x68, 2), (0x6a, 7), (0x71, 1), (0x72, 1), (0x73, 2), (0x75, 2), (0x77, 2),
    (0x79, 1), (0x7a, 1)]
  relocs := [⟨0x32, .plt32, "memcpy", (-4)⟩, ⟨0x64, .plt32, "memcpy", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x3 (.node 0x7 (.node 0x12 (.node 0x2b (.node 0x60 .nil .nil) .nil)
    (.node 0x45 (.node 0x77 .nil .nil) .nil)) (.node 0x1a (.node 0x39 (.node 0x71 .nil .nil) .nil)
    (.node 0x52 .nil .nil))) (.node 0xd (.node 0x18 (.node 0x31 (.node 0x68 .nil .nil) .nil)
    (.node 0x4a (.node 0x7a .nil .nil) .nil)) (.node 0x25 (.node 0x40 (.node 0x73 .nil .nil) .nil)
    (.node 0x59 .nil .nil)))) (.node 0x5 (.node 0xa (.node 0x14 (.node 0x2e
    (.node 0x63 .nil .nil) .nil) (.node 0x48 (.node 0x79 .nil .nil) .nil)) (.node 0x21 (.node 0x3d
    (.node 0x72 .nil .nil) .nil) (.node 0x56 .nil .nil))) (.node 0xf (.node 0x19 (.node 0x36
    (.node 0x6a .nil .nil) .nil) (.node 0x4f .nil .nil)) (.node 0x27 (.node 0x42
    (.node 0x75 .nil .nil) .nil) (.node 0x5c .nil .nil)))))
  firsts := (.node 0x0 (.node 0x2 (.node 0x12 (.node 0x19 .nil .nil) .nil) (.node 0x16
    (.node 0x22 .nil .nil) .nil)) (.node 0xe (.node 0x14 (.node 0x21 .nil .nil) .nil) (.node 0x17
    (.node 0x29 .nil .nil) .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 1] (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 0] (.node [1, 2]
    (.node [2, 2, 2, 2, 3, 2, 2, 3] .nil .nil) .nil) (.node [2]
    (.node [2, 3, 3, 3, 3, 3, 3] .nil .nil) .nil)) (.node [2, 2, 2, 3] (.node [2, 1]
    (.node [0] .nil .nil) .nil) (.node [2, 1] (.node [3] .nil .nil) .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ff13 .nil .nil) .nil) (.node 0x6dff81ffc0fff7
    (.node 0x6dff81ffc08fd7 .nil .nil) .nil)) (.node 0x6dff81ffc0ff3b (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffff .nil .nil) .nil) (.node 0x6dff81ffc0ffd7
    (.node 0x6dff81ffc0ffff .nil .nil) .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 41) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 41) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 41) (ForAllInputs (DataRetPre (π.pc code 41))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 34) (addR64Imm32Effect (π.pc code 34) 4 0x100) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (addR64Imm32Effect (π.pc code 34) 4 0x100) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 35) (popR64Effect (π.pc code 35) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 35) (popR64Effect (π.pc code 35) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 35) (ForAllInputs (DataPopPre (π.pc code 35))) (popR64Effect (π.pc code 35) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 36) (popR64Effect (π.pc code 36) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 36) (popR64Effect (π.pc code 36) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 36) (ForAllInputs (DataPopPre (π.pc code 36))) (popR64Effect (π.pc code 36) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 37) (popR64Effect (π.pc code 37) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 37) (popR64Effect (π.pc code 37) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 37) (ForAllInputs (DataPopPre (π.pc code 37))) (popR64Effect (π.pc code 37) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 38) (popR64Effect (π.pc code 38) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 38) (popR64Effect (π.pc code 38) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 38) (ForAllInputs (DataPopPre (π.pc code 38))) (popR64Effect (π.pc code 38) 2 13) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 39) (popR64Effect (π.pc code 39) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 39) (popR64Effect (π.pc code 39) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 39) (ForAllInputs (DataPopPre (π.pc code 39))) (popR64Effect (π.pc code 39) 2 14) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 40) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[70]
    (.letOp (n := 73) (.out (π.pc code 40) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 40) (ForAllInputs (DataRetPre (π.pc code 40))) (retEffect) (Reg.operands [.gpr 4] [])) #v[70]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 73), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75) (some ⟨72, by decide⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b8 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 4, RegMap.args (entryMap (live 8)) 55⟩)

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (movR32Imm32Effect (π.pc code 25) 5 5 0x100) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (movR32Imm32Effect (π.pc code 25) 5 5 0x100) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 26) (movR64M64Effect (π.pc code 26) 6 (.base 14 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 26) (ForAllInputs (DataLoadPre (π.pc code 26) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 26) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 26) 6 (.base 14 .none)) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 27) (movR64M64Effect (π.pc code 27) 7 (.sib 12 none 0 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 27) (ForAllInputs (DataLoadPre (π.pc code 27) (fun s => AddrMode.addr (.sib 12 none 0 .none) s ((π.pc code 27) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 27) 7 (.sib 12 none 0 .none)) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 61) (.out (π.pc code 28) (movR64R64Effect (π.pc code 28) 3 14) (EffectPart.reads (.reg (.gpr 3)) [.gpr 14] []) (.reg (.gpr 3))) #v[14]
    (.letOp (n := 62) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (movR64R64Effect (π.pc code 28) 3 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 63) (.out (π.pc code 29) (cmpR64R64Effect (π.pc code 29) 13 5) (EffectPart.reads (.flag .CF) [.gpr 13, .gpr 5] []) (.flag .CF)) #v[13, 55]
    (.letOp (n := 64) (.out (π.pc code 29) (cmpR64R64Effect (π.pc code 29) 13 5) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 5] []) (.flag .ZF)) #v[13, 55]
    (.letOp (n := 65) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (cmpR64R64Effect (π.pc code 29) 13 5) (Reg.operands [.gpr 13, .gpr 5] [])) #v[13, 55]
    (.letOp (n := 66) (.out (π.pc code 30) (atFlags (condHolds 6) (cmovR64R64Effect (π.pc code 30) 4 5 13)) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF]) (.reg (.gpr 5))) #v[55, 13, 63, 64]
    (.letOp (n := 67) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (atFlags (condHolds 6) (cmovR64R64Effect (π.pc code 30) 4 5 13)) (Reg.operands [.gpr 5, .gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF])) #v[55, 13, 63, 64]
    (.letOp (n := 68) (.out (π.pc code 31) (movR64R64Effect (π.pc code 31) 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[66]
    (.letOp (n := 69) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (movR64R64Effect (π.pc code 31) 2 5) (Reg.operands [.gpr 5] [])) #v[66]
    (.letOp (n := 70) (.out (π.pc code 32) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 33)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 71) (.exec (π.pc code 32) (ForAllInputs (DataPushPre (π.pc code 32))) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 33)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 72) (.const ⟨64, π.pc code 33⟩) #v[]
    (.terminate (.call ⟨.fn "memcpy", RegMap.args [(0, 0), (1, 1), (2, 68), (3, 61), (4, 70), (5, 66), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ { target := .local 8, kept := #v[], arity := rfl, guard := some (Fin.last 72) })))))))))))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 23) (testR64R64Effect (π.pc code 23) 13 13) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 13] []) (.flag .ZF)) #v[13, 13]
    (.letOp (n := 56) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (testR64R64Effect (π.pc code 23) 13 13) (Reg.operands [.gpr 13, .gpr 13] [])) #v[13, 13]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 22) (subR64R64Effect (π.pc code 22) 13 5) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 5] []) (.reg (.gpr 13))) #v[13, 5]
    (.letOp (n := 56) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (subR64R64Effect (π.pc code 22) 13 5) (Reg.operands [.gpr 13, .gpr 5] [])) #v[13, 5]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (cmpR64R64Effect (π.pc code 20) 3 12) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 12] []) (.flag .ZF)) #v[3, 12]
    (.letOp (n := 56) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (cmpR64R64Effect (π.pc code 20) 3 12) (Reg.operands [.gpr 3, .gpr 12] [])) #v[3, 12]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 18) (ForAllInputs (DataRmwPre (π.pc code 18) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 18) + BitVec.ofNat 64 3)) 8)) (addMREffect (π.pc code 18) 3 64 5 (.base 3 .none)) (Reg.operands [.gpr 5, .gpr 3] [])) #v[5, 3]
    (.letOp (n := 56) (.out (π.pc code 19) (addR64Imm8Effect (π.pc code 19) 3 0x8) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (addR64Imm8Effect (π.pc code 19) 3 0x8) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 56), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 14) (movR64M64Effect (π.pc code 14) 6 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 14) (ForAllInputs (DataLoadPre (π.pc code 14) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 14) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 14) 6 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 15) (movR64M64Effect (π.pc code 15) 7 (.base 3 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 15) (ForAllInputs (DataLoadPre (π.pc code 15) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 15) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 15) 7 (.base 3 .none)) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 16) (movR64R64Effect (π.pc code 16) 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (movR64R64Effect (π.pc code 16) 2 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 61) (.out (π.pc code 17) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 18)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 17) (ForAllInputs (DataPushPre (π.pc code 17))) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 18)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 18⟩) #v[]
    (.terminate (.call ⟨.fn "memcpy", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 61), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[4, 14]
    (.letOp (n := 56) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[4, 14]
    (.letOp (n := 57) (.out (π.pc code 3) (movsxdR64R32Effect (π.pc code 3) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movsxdR64R32Effect (π.pc code 3) 3 2 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 14 6) (EffectPart.reads (.reg (.gpr 14)) [.gpr 6] []) (.reg (.gpr 14))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 14 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 61) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[55, 13]
    (.letOp (n := 62) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[55, 13]
    (.letOp (n := 63) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 13 7) (EffectPart.reads (.reg (.gpr 13)) [.gpr 7] []) (.reg (.gpr 13))) #v[7]
    (.letOp (n := 64) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 13 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 65) (.out (π.pc code 7) (pushR64Effect (π.pc code 7) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[61, 12]
    (.letOp (n := 66) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (pushR64Effect (π.pc code 7) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[61, 12]
    (.letOp (n := 67) (.out (π.pc code 8) (leaR64Effect (π.pc code 8) 12 (.sib 6 (some 2) 3 .none)) (EffectPart.reads (.reg (.gpr 12)) [.gpr 6, .gpr 2] []) (.reg (.gpr 12))) #v[6, 57]
    (.letOp (n := 68) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (leaR64Effect (π.pc code 8) 12 (.sib 6 (some 2) 3 .none)) (Reg.operands [.gpr 6, .gpr 2] [])) #v[6, 57]
    (.letOp (n := 69) (.out (π.pc code 9) (pushR64Effect (π.pc code 9) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[65, 5]
    (.letOp (n := 70) (.exec (π.pc code 9) (ForAllInputs (DataPushPre (π.pc code 9))) (pushR64Effect (π.pc code 9) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[65, 5]
    (.letOp (n := 71) (.out (π.pc code 10) (pushR64Effect (π.pc code 10) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[69, 3]
    (.letOp (n := 72) (.exec (π.pc code 10) (ForAllInputs (DataPushPre (π.pc code 10))) (pushR64Effect (π.pc code 10) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[69, 3]
    (.letOp (n := 73) (.out (π.pc code 11) (subR64Imm32Effect (π.pc code 11) 4 0x100) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[71]
    (.letOp (n := 74) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (subR64Imm32Effect (π.pc code 11) 4 0x100) (Reg.operands [.gpr 4] [])) #v[71]
    (.letOp (n := 75) (.exec (π.pc code 12) (ForAllInputs (DataStorePre (π.pc code 12) (fun s => AddrMode.addr (.sib 12 none 0 .none) s ((π.pc code 12) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 12) 4 (.sib 12 none 0 .none)) (Reg.operands [.gpr 4, .gpr 12] [])) #v[73, 67]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 73), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 67), (13, 63), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (cmpR32Imm8Effect (π.pc code 0) 3 2 0x1) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (cmpR32Imm8Effect (π.pc code 0) 3 2 0x1) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node (b5 π) (.node
    (b9 π) .nil .nil) .nil)) (.node (b2 π) (.node (b4 π) (.node (b8 π) .nil .nil) .nil) (.node
    (b6 π) (.node (b10 π) .nil .nil) .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"cycle", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x4102b4 : Nat := 0
noncomputable abbrev block_0x4102b9 : Nat := 1
noncomputable abbrev block_0x4102db : Nat := 2
noncomputable abbrev block_0x4102ea : Nat := 3
noncomputable abbrev block_0x4102f1 : Nat := 4
noncomputable abbrev block_0x4102f6 : Nat := 5
noncomputable abbrev block_0x4102f9 : Nat := 6
noncomputable abbrev block_0x4102fe : Nat := 7
noncomputable abbrev block_0x41031c : Nat := 8
noncomputable abbrev block_0x41031e : Nat := 9
noncomputable abbrev block_0x41032e : Nat := 10

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 11 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 11 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.cycle
