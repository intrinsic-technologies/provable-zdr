/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Gate.Img.Fn.f_406310

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x56, 0x53, 0x48, 0x83, 0xEC, 0x18, 0x49, 0x89, 0xF6, 0x48, 0x89, 0xFB, 0x48, 0x89, 0xE7,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x80, 0x3C, 0x24, 0x01, 0x75, 0x07, 0x0F, 0xB6, 0x44, 0x24, 0x01,
    0xEB, 0x1C, 0xB0, 0x03, 0x80, 0x7C, 0x24, 0x08, 0x02, 0x75, 0x13, 0x48, 0x8B, 0x44, 0x24, 0x10,
    0x48, 0x3D, 0x00, 0x30, 0x00, 0x00, 0x76, 0x18, 0xC6, 0x43, 0x08, 0x04, 0xEB, 0x03, 0x88, 0x43,
    0x08, 0x48, 0xC7, 0x03, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xC4, 0x18, 0x5B, 0x41, 0x5E, 0xC3,
    0x49, 0x8B, 0x56, 0x08, 0x49, 0x8B, 0x7E, 0x10, 0x48, 0x89, 0xD1, 0x48, 0x29, 0xF9, 0x48, 0x39,
    0xC8, 0x76, 0x06, 0xC6, 0x43, 0x08, 0x01, 0xEB, 0xD8, 0x48, 0x89, 0xFE, 0x48, 0x01, 0xC6, 0x72,
    0x1B, 0x48, 0x39, 0xD6, 0x77, 0x16, 0x49, 0x03, 0x3E, 0x49, 0x89, 0x76, 0x10, 0x48, 0x89, 0x3B,
    0x48, 0x89, 0x43, 0x08, 0x48, 0x83, 0xC4, 0x18, 0x5B, 0x41, 0x5E, 0xC3, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  instrs := [(0x0, 2), (0x2, 1), (0x3, 4), (0x7, 3), (0xa, 3), (0xd, 3), (0x10, 5), (0x15, 4),
    (0x19, 2), (0x1b, 5), (0x20, 2), (0x22, 2), (0x24, 5), (0x29, 2), (0x2b, 5), (0x30, 6),
    (0x36, 2), (0x38, 4), (0x3c, 2), (0x3e, 3), (0x41, 7), (0x48, 4), (0x4c, 1), (0x4d, 2),
    (0x4f, 1), (0x50, 4), (0x54, 4), (0x58, 3), (0x5b, 3), (0x5e, 3), (0x61, 2), (0x63, 4),
    (0x67, 2), (0x69, 3), (0x6c, 3), (0x6f, 2), (0x71, 3), (0x74, 2), (0x76, 3), (0x79, 4),
    (0x7d, 3), (0x80, 4), (0x84, 4), (0x88, 1), (0x89, 2), (0x8b, 1), (0x8c, 5), (0x91, 10)]
  relocs := [⟨0x11, .plt32, "f_405e70", (-4)⟩, ⟨0x8d, .plt32, "f_405e40", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x7 (.node 0x15 (.node 0x30 (.node 0x63 .nil .nil)
    (.node 0x91 .nil .nil)) (.node 0x4d (.node 0x79 .nil .nil) .nil)) (.node 0x22 (.node 0x3e
    (.node 0x6f .nil .nil) .nil) (.node 0x58 (.node 0x88 .nil .nil) .nil))) (.node 0xd (.node 0x1b
    (.node 0x38 (.node 0x69 .nil .nil) .nil) (.node 0x50 (.node 0x80 .nil .nil) .nil)) (.node 0x29
    (.node 0x48 (.node 0x74 .nil .nil) .nil) (.node 0x5e (.node 0x8b .nil .nil) .nil))))
    (.node 0x3 (.node 0xa (.node 0x19 (.node 0x36 (.node 0x67 .nil .nil) .nil) (.node 0x4f
    (.node 0x7d .nil .nil) .nil)) (.node 0x24 (.node 0x41 (.node 0x71 .nil .nil) .nil) (.node 0x5b
    (.node 0x89 .nil .nil) .nil))) (.node 0x10 (.node 0x20 (.node 0x3c
    (.node 0x6c .nil .nil) .nil) (.node 0x54 (.node 0x84 .nil .nil) .nil)) (.node 0x2b (.node 0x4c
    (.node 0x76 .nil .nil) .nil) (.node 0x61 (.node 0x8c .nil .nil) .nil)))))
  firsts := (.node 0x0 (.node 0x7 (.node 0xb (.node 0x14 .nil .nil) (.node 0x24 .nil .nil))
    (.node 0x11 (.node 0x1f .nil .nil) (.node 0x2e .nil .nil))) (.node 0x9 (.node 0xe
    (.node 0x19 .nil .nil) (.node 0x26 .nil .nil)) (.node 0x13 (.node 0x21 .nil .nil)
    (.node 0x2f .nil .nil))))

noncomputable def sig : FnSig := ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 3] (.node [2, 1] (.node [2, 2, 1] (.node [1, 2, 3, 3, 3] .nil .nil)
    (.node [3, 1] .nil .nil)) (.node [1, 0] (.node [1, 0] .nil .nil) (.node [3] .nil .nil)))
    (.node [2, 0] (.node [2, 3, 1] (.node [2, 2, 2, 2, 3, 1] .nil .nil)
    (.node [2, 1, 1, 1, 2, 3, 3, 3] .nil .nil)) (.node [1] (.node [2, 3, 1] .nil .nil)
    (.node [1] .nil .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0ffff (.node 0x6c00807fc0ffff (.node 0x6c00807fc0ffff
    (.node 0x6c00807fc0bfff .nil .nil) (.node 0x6c00807fc0ffff .nil .nil)) (.node 0x6c00807fc0bfff
    (.node 0x6c00807fc0bfff .nil .nil) (.node 0x6c00807fc0ffff .nil .nil)))
    (.node 0x6c00807fc0bffe (.node 0x6c00807fc0fffe (.node 0x6c00807fc0ff79 .nil .nil)
    (.node 0x6c00807fc0ffff .nil .nil)) (.node 0x6c00807fc0bfff (.node 0x6c00807fc0ffbf .nil .nil)
    (.node 0x0 .nil .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 47)

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 46) (callEffect (fun _ => (π.sym "f_405e40")) (π.pc code 47)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 46) (ForAllInputs (DataPushPre (π.pc code 46))) (callEffect (fun _ => (π.sym "f_405e40")) (π.pc code 47)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 47⟩) #v[]
    (.terminate (.call ⟨.fn "f_405e40", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 14, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 38) (addR64M64Effect (π.pc code 38) 7 (.base 14 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 14] []) (.reg (.gpr 7))) #v[7, 14]
    (.letOp (n := 56) (.exec (π.pc code 38) (ForAllInputs (DataLoadPre (π.pc code 38) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 38) + BitVec.ofNat 64 3)) 8)) (addR64M64Effect (π.pc code 38) 7 (.base 14 .none)) (Reg.operands [.gpr 7, .gpr 14] [])) #v[7, 14]
    (.letOp (n := 57) (.exec (π.pc code 39) (ForAllInputs (DataStorePre (π.pc code 39) (fun s => AddrMode.addr (.base 14 (.d8 0x10)) s ((π.pc code 39) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 39) 6 (.base 14 (.d8 0x10))) (Reg.operands [.gpr 6, .gpr 14] [])) #v[6, 14]
    (.letOp (n := 58) (.exec (π.pc code 40) (ForAllInputs (DataStorePre (π.pc code 40) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 40) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 40) 7 (.base 3 .none)) (Reg.operands [.gpr 7, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.exec (π.pc code 41) (ForAllInputs (DataStorePre (π.pc code 41) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 41) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 41) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 60) (.out (π.pc code 42) (addR64Imm8Effect (π.pc code 42) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (addR64Imm8Effect (π.pc code 42) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 62) (.out (π.pc code 43) (popR64Effect (π.pc code 43) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 43) (popR64Effect (π.pc code 43) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 43) (ForAllInputs (DataPopPre (π.pc code 43))) (popR64Effect (π.pc code 43) 1 3) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 44) (popR64Effect (π.pc code 44) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[63]
    (.letOp (n := 66) (.out (π.pc code 44) (popR64Effect (π.pc code 44) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 44) (ForAllInputs (DataPopPre (π.pc code 44))) (popR64Effect (π.pc code 44) 2 14) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 68) (.out (π.pc code 45) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[66]
    (.letOp (n := 69) (.out (π.pc code 45) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 45) (ForAllInputs (DataRetPre (π.pc code 45))) (retEffect) (Reg.operands [.gpr 4] [])) #v[66]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 62), (4, 69), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 71) (some ⟨68, by decide⟩))))))))))))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 36) (cmpR64R64Effect (π.pc code 36) 6 2) (EffectPart.reads (.flag .CF) [.gpr 6, .gpr 2] []) (.flag .CF)) #v[6, 2]
    (.letOp (n := 56) (.out (π.pc code 36) (cmpR64R64Effect (π.pc code 36) 6 2) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 2] []) (.flag .ZF)) #v[6, 2]
    (.letOp (n := 57) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (cmpR64R64Effect (π.pc code 36) 6 2) (Reg.operands [.gpr 6, .gpr 2] [])) #v[6, 2]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 33) (movR64R64Effect (π.pc code 33) 6 7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movR64R64Effect (π.pc code 33) 6 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 34) (addR64R64Effect (π.pc code 34) 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 0] []) (.reg (.gpr 6))) #v[55, 0]
    (.letOp (n := 58) (.out (π.pc code 34) (addR64R64Effect (π.pc code 34) 6 0) (EffectPart.reads (.flag .CF) [.gpr 6, .gpr 0] []) (.flag .CF)) #v[55, 0]
    (.letOp (n := 59) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (addR64R64Effect (π.pc code 34) 6 0) (Reg.operands [.gpr 6, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 60) (.pure (condOp 2)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 31) (ForAllInputs (DataStorePre (π.pc code 31) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 31) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 31) (.base 3 (.d8 0x8)) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (movR64M64Effect (π.pc code 25) 2 (.base 14 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 25) (ForAllInputs (DataLoadPre (π.pc code 25) (fun s => AddrMode.addr (.base 14 (.d8 0x8)) s ((π.pc code 25) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 25) 2 (.base 14 (.d8 0x8))) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 26) (movR64M64Effect (π.pc code 26) 7 (.base 14 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 26) (ForAllInputs (DataLoadPre (π.pc code 26) (fun s => AddrMode.addr (.base 14 (.d8 0x10)) s ((π.pc code 26) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 26) 7 (.base 14 (.d8 0x10))) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 27) (movR64R64Effect (π.pc code 27) 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (movR64R64Effect (π.pc code 27) 1 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 28) (subR64R64Effect (π.pc code 28) 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 7] []) (.reg (.gpr 1))) #v[59, 57]
    (.letOp (n := 62) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (subR64R64Effect (π.pc code 28) 1 7) (Reg.operands [.gpr 1, .gpr 7] [])) #v[59, 57]
    (.letOp (n := 63) (.out (π.pc code 29) (cmpR64R64Effect (π.pc code 29) 0 1) (EffectPart.reads (.flag .CF) [.gpr 0, .gpr 1] []) (.flag .CF)) #v[0, 61]
    (.letOp (n := 64) (.out (π.pc code 29) (cmpR64R64Effect (π.pc code 29) 0 1) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 1] []) (.flag .ZF)) #v[0, 61]
    (.letOp (n := 65) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (cmpR64R64Effect (π.pc code 29) 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[0, 61]
    (.letOp (n := 66) (.pure (condOp 6)) #v[63, 64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 10, RegMap.args [(0, 0), (1, 61), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 9, RegMap.args [(0, 0), (1, 61), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 20) (ForAllInputs (DataStorePre (π.pc code 20) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 20) + BitVec.ofNat 64 7)) 8)) (movM64Imm32Effect (π.pc code 20) (.base 3 .none) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 56) (.out (π.pc code 21) (addR64Imm8Effect (π.pc code 21) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (addR64Imm8Effect (π.pc code 21) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 22) (popR64Effect (π.pc code 22) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[56]
    (.letOp (n := 59) (.out (π.pc code 22) (popR64Effect (π.pc code 22) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 22) (ForAllInputs (DataPopPre (π.pc code 22))) (popR64Effect (π.pc code 22) 1 3) (Reg.operands [.gpr 4] [])) #v[56]
    (.letOp (n := 61) (.out (π.pc code 23) (popR64Effect (π.pc code 23) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[59]
    (.letOp (n := 62) (.out (π.pc code 23) (popR64Effect (π.pc code 23) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 23) (ForAllInputs (DataPopPre (π.pc code 23))) (popR64Effect (π.pc code 23) 2 14) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 64) (.out (π.pc code 24) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[62]
    (.letOp (n := 65) (.out (π.pc code 24) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[62]
    (.letOp (n := 66) (.exec (π.pc code 24) (ForAllInputs (DataRetPre (π.pc code 24))) (retEffect) (Reg.operands [.gpr 4] [])) #v[62]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 58), (4, 65), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 67) (some ⟨64, by decide⟩))))))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 19) (ForAllInputs (DataStorePre (π.pc code 19) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 19) + BitVec.ofNat 64 3)) 1)) (movM8R8Effect (π.pc code 19) 3 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.terminate (.br ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 17) (ForAllInputs (DataStorePre (π.pc code 17) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 17) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 17) (.base 3 (.d8 0x8)) 0x4) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 14) (movR64M64Effect (π.pc code 14) 0 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 14) (ForAllInputs (DataLoadPre (π.pc code 14) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 14) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 14) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 15) (cmpRaxImm32Effect (π.pc code 15) 0x3000) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 15) (cmpRaxImm32Effect (π.pc code 15) 0x3000) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (cmpRaxImm32Effect (π.pc code 15) 0x3000) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 8, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 5, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (movR8Imm8Effect (π.pc code 11) 2 0 0x3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR8Imm8Effect (π.pc code 11) 2 0 0x3) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 12) (cmpM8Imm8Effect (π.pc code 12) 5 (.sib 4 none 0 (.d8 0x8)) 0x2) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 12) (ForAllInputs (DataLoadPre (π.pc code 12) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 12) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 12) 5 (.sib 4 none 0 (.d8 0x8)) 0x2) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 6, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 4, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (movzxR32M8Effect (π.pc code 9) 5 0 (.sib 4 none 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x1)) s ((π.pc code 9) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 9) 5 0 (.sib 4 none 0 (.d8 0x1))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 7) (cmpM8Imm8Effect (π.pc code 7) 4 (.sib 4 none 0 .none) 0x1) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 7) (ForAllInputs (DataLoadPre (π.pc code 7) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 7) + BitVec.ofNat 64 4)) 1)) (cmpM8Imm8Effect (π.pc code 7) 4 (.sib 4 none 0 .none) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[4, 14]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[4, 14]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.out (π.pc code 2) (subR64Imm8Effect (π.pc code 2) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (subR64Imm8Effect (π.pc code 2) 4 0x18) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 3) (movR64R64Effect (π.pc code 3) 14 6) (EffectPart.reads (.reg (.gpr 14)) [.gpr 6] []) (.reg (.gpr 14))) #v[6]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR64R64Effect (π.pc code 3) 14 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 65) (.out (π.pc code 5) (movR64R64Effect (π.pc code 5) 7 4) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[59]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR64R64Effect (π.pc code 5) 7 4) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 67) (.out (π.pc code 6) (callEffect (fun _ => (π.sym "f_405e70")) (π.pc code 7)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (callEffect (fun _ => (π.sym "f_405e70")) (π.pc code 7)) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 69) (.const ⟨64, π.pc code 7⟩) #v[]
    (.terminate (.call ⟨.fn "f_405e70", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 63), (4, 67), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 69) }))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) (.node (b11 π) .nil .nil))
    (.node (b5 π) (.node (b9 π) .nil .nil) (.node (b13 π) .nil .nil))) (.node (b2 π) (.node (b4 π)
    (.node (b8 π) .nil .nil) (.node (b12 π) .nil .nil)) (.node (b6 π) (.node (b10 π) .nil .nil)
    (.node (b14 π) .nil .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"f_406310", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x406310 : Nat := 0
noncomputable abbrev block_0x406325 : Nat := 1
noncomputable abbrev block_0x40632b : Nat := 2
noncomputable abbrev block_0x406332 : Nat := 3
noncomputable abbrev block_0x40633b : Nat := 4
noncomputable abbrev block_0x406348 : Nat := 5
noncomputable abbrev block_0x40634e : Nat := 6
noncomputable abbrev block_0x406351 : Nat := 7
noncomputable abbrev block_0x406360 : Nat := 8
noncomputable abbrev block_0x406373 : Nat := 9
noncomputable abbrev block_0x406379 : Nat := 10
noncomputable abbrev block_0x406381 : Nat := 11
noncomputable abbrev block_0x406386 : Nat := 12
noncomputable abbrev block_0x40639c : Nat := 13
noncomputable abbrev block_0x4063a1 : Nat := 14

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 15 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 15 (by kernel_decide)

end ProvableZdr.Gate.Img.Fn.f_406310
