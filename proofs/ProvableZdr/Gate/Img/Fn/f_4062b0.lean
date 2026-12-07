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
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Gate.Img.Fn.f_4062b0

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x53, 0x48, 0x83, 0xEC, 0x20, 0x48, 0x89, 0xFB, 0x48, 0x8D, 0x7C, 0x24, 0x08, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x80, 0x7C, 0x24, 0x08, 0x01, 0x75, 0x07, 0x0F, 0xB6, 0x44, 0x24, 0x09, 0xEB, 0x1A,
    0xB0, 0x03, 0x80, 0x7C, 0x24, 0x10, 0x05, 0x75, 0x11, 0x48, 0x8B, 0x44, 0x24, 0x18, 0x48, 0x83,
    0xF8, 0x01, 0x76, 0x13, 0xC6, 0x43, 0x01, 0x04, 0xEB, 0x03, 0x88, 0x43, 0x01, 0xB0, 0x01, 0x88,
    0x03, 0x48, 0x83, 0xC4, 0x20, 0x5B, 0xC3, 0x48, 0x89, 0x43, 0x08, 0x31, 0xC0, 0x88, 0x03, 0x48,
    0x83, 0xC4, 0x20, 0x5B, 0xC3]
  instrs := [(0x0, 1), (0x1, 4), (0x5, 3), (0x8, 5), (0xd, 5), (0x12, 5), (0x17, 2), (0x19, 5),
    (0x1e, 2), (0x20, 2), (0x22, 5), (0x27, 2), (0x29, 5), (0x2e, 4), (0x32, 2), (0x34, 4),
    (0x38, 2), (0x3a, 3), (0x3d, 2), (0x3f, 2), (0x41, 4), (0x45, 1), (0x46, 1), (0x47, 4),
    (0x4b, 2), (0x4d, 2), (0x4f, 4), (0x53, 1), (0x54, 1)]
  relocs := [⟨0xe, .plt32, "f_405e70", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x8 (.node 0x19 (.node 0x34 .nil .nil)
    (.node 0x47 .nil .nil)) (.node 0x27 (.node 0x3f .nil .nil) (.node 0x53 .nil .nil)))
    (.node 0x12 (.node 0x20 (.node 0x3a .nil .nil) (.node 0x4d .nil .nil)) (.node 0x2e
    (.node 0x45 .nil .nil) .nil))) (.node 0x5 (.node 0xd (.node 0x1e (.node 0x38 .nil .nil)
    (.node 0x4b .nil .nil)) (.node 0x29 (.node 0x41 .nil .nil) (.node 0x54 .nil .nil)))
    (.node 0x17 (.node 0x22 (.node 0x3d .nil .nil) (.node 0x4f .nil .nil)) (.node 0x32
    (.node 0x46 .nil .nil) .nil))))
  firsts := (.node 0x0 (.node 0x5 (.node 0x9 (.node 0x12 .nil .nil) .nil) (.node 0xf .nil .nil))
    (.node 0x7 (.node 0xc (.node 0x17 .nil .nil) .nil) (.node 0x11 .nil .nil)))

noncomputable def sig : FnSig := ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 3] (.node [2, 1] (.node [2, 2, 1] (.node [2, 1, 2, 3, 3] .nil .nil) .nil)
    (.node [1, 0] .nil .nil)) (.node [2, 0] (.node [2, 3, 1]
    (.node [1, 2, 1, 2, 3, 3] .nil .nil) .nil) (.node [1] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0ffff (.node 0x6c00807fc0ffff (.node 0x6c00807fc0ffff
    (.node 0x6c00807fc0ffff .nil .nil) .nil) (.node 0x6c00807fc0ffff .nil .nil))
    (.node 0x6c00807fc0fffe (.node 0x6c00807fc0fffe (.node 0x6c00807fc0ffff .nil .nil) .nil)
    (.node 0x6c00807fc0ffff .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 23) (ForAllInputs (DataStorePre (π.pc code 23) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 23) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 23) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 56) (.out (π.pc code 24) (xorR32R32Effect (π.pc code 24) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (xorR32R32Effect (π.pc code 24) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.exec (π.pc code 25) (ForAllInputs (DataStorePre (π.pc code 25) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 25) + BitVec.ofNat 64 2)) 1)) (movM8R8Effect (π.pc code 25) 2 0 (.base 3 .none)) (Reg.operands [.gpr 0, .gpr 3] [])) #v[56, 3]
    (.letOp (n := 59) (.out (π.pc code 26) (addR64Imm8Effect (π.pc code 26) 4 0x20) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (addR64Imm8Effect (π.pc code 26) 4 0x20) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 27) (popR64Effect (π.pc code 27) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[59]
    (.letOp (n := 62) (.out (π.pc code 27) (popR64Effect (π.pc code 27) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 27) (ForAllInputs (DataPopPre (π.pc code 27))) (popR64Effect (π.pc code 27) 1 3) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 64) (.out (π.pc code 28) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[62]
    (.letOp (n := 65) (.out (π.pc code 28) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[62]
    (.letOp (n := 66) (.exec (π.pc code 28) (ForAllInputs (DataRetPre (π.pc code 28))) (retEffect) (Reg.operands [.gpr 4] [])) #v[62]
    (.terminate (.ret (RegMap.args [(0, 56), (1, 1), (2, 2), (3, 61), (4, 65), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 67) (some ⟨64, by decide⟩))))))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 18) (movR8Imm8Effect (π.pc code 18) 2 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (movR8Imm8Effect (π.pc code 18) 2 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 19) (ForAllInputs (DataStorePre (π.pc code 19) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 19) + BitVec.ofNat 64 2)) 1)) (movM8R8Effect (π.pc code 19) 2 0 (.base 3 .none)) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 20) (addR64Imm8Effect (π.pc code 20) 4 0x20) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (addR64Imm8Effect (π.pc code 20) 4 0x20) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.out (π.pc code 21) (popR64Effect (π.pc code 21) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 21) (popR64Effect (π.pc code 21) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 21) (ForAllInputs (DataPopPre (π.pc code 21))) (popR64Effect (π.pc code 21) 1 3) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 22) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[61]
    (.letOp (n := 64) (.out (π.pc code 22) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 22) (ForAllInputs (DataRetPre (π.pc code 22))) (retEffect) (Reg.operands [.gpr 4] [])) #v[61]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 60), (4, 64), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66) (some ⟨63, by decide⟩)))))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 17) (ForAllInputs (DataStorePre (π.pc code 17) (fun s => AddrMode.addr (.base 3 (.d8 0x1)) s ((π.pc code 17) + BitVec.ofNat 64 3)) 1)) (movM8R8Effect (π.pc code 17) 3 0 (.base 3 (.d8 0x1))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.terminate (.br ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 15) (ForAllInputs (DataStorePre (π.pc code 15) (fun s => AddrMode.addr (.base 3 (.d8 0x1)) s ((π.pc code 15) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 15) (.base 3 (.d8 0x1)) 0x4) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (movR64M64Effect (π.pc code 12) 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 12) (ForAllInputs (DataLoadPre (π.pc code 12) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 12) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 12) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 13) (cmpR64Imm8Effect (π.pc code 13) 0 0x1) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 13) (cmpR64Imm8Effect (π.pc code 13) 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (cmpR64Imm8Effect (π.pc code 13) 0 0x1) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 8, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 5, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (movR8Imm8Effect (π.pc code 9) 2 0 0x3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR8Imm8Effect (π.pc code 9) 2 0 0x3) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 10) (cmpM8Imm8Effect (π.pc code 10) 5 (.sib 4 none 0 (.d8 0x10)) 0x5) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 10) (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 10) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 10) 5 (.sib 4 none 0 (.d8 0x10)) 0x5) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 6, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 4, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 7) (movzxR32M8Effect (π.pc code 7) 5 0 (.sib 4 none 0 (.d8 0x9))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 7) (ForAllInputs (DataLoadPre (π.pc code 7) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x9)) s ((π.pc code 7) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 7) 5 0 (.sib 4 none 0 (.d8 0x9))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 5) (cmpM8Imm8Effect (π.pc code 5) 5 (.sib 4 none 0 (.d8 0x8)) 0x1) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 5) (ForAllInputs (DataLoadPre (π.pc code 5) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 5) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 5) 5 (.sib 4 none 0 (.d8 0x8)) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 57) (.out (π.pc code 1) (subR64Imm8Effect (π.pc code 1) 4 0x20) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (subR64Imm8Effect (π.pc code 1) 4 0x20) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.out (π.pc code 3) (leaR64Effect (π.pc code 3) 7 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (leaR64Effect (π.pc code 3) 7 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 4) (callEffect (fun _ => (π.sym "f_405e70")) (π.pc code 5)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[57]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (callEffect (fun _ => (π.sym "f_405e70")) (π.pc code 5)) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 65) (.const ⟨64, π.pc code 5⟩) #v[]
    (.terminate (.call ⟨.fn "f_405e70", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 59), (4, 63), (5, 5), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node
    (b5 π) .nil .nil)) (.node (b2 π) (.node (b4 π) (.node (b8 π) .nil .nil) .nil) (.node
    (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"f_4062b0", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x4062b0 : Nat := 0
noncomputable abbrev block_0x4062c2 : Nat := 1
noncomputable abbrev block_0x4062c9 : Nat := 2
noncomputable abbrev block_0x4062d0 : Nat := 3
noncomputable abbrev block_0x4062d9 : Nat := 4
noncomputable abbrev block_0x4062e4 : Nat := 5
noncomputable abbrev block_0x4062ea : Nat := 6
noncomputable abbrev block_0x4062ed : Nat := 7
noncomputable abbrev block_0x4062f7 : Nat := 8

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 9 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 9 (by kernel_decide)

end ProvableZdr.Gate.Img.Fn.f_4062b0
