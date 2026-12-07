/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Punpcklqdq
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__toread

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x8B, 0x97, 0x88, 0x00, 0x00, 0x00, 0x53, 0x48, 0x89, 0xFB, 0x8D, 0x42, 0xFF, 0x09, 0xD0, 0x89,
    0x87, 0x88, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x47, 0x38, 0x48, 0x39, 0x47, 0x28, 0x74, 0x07, 0x31,
    0xD2, 0x31, 0xF6, 0xFF, 0x57, 0x48, 0x8B, 0x03, 0x66, 0x0F, 0xEF, 0xC0, 0x48, 0xC7, 0x43, 0x38,
    0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x43, 0x20, 0xA8, 0x04, 0x75, 0x1F, 0x48, 0x8B, 0x53, 0x60,
    0x48, 0x03, 0x53, 0x58, 0xC1, 0xE8, 0x04, 0x66, 0x48, 0x0F, 0x6E, 0xC2, 0x83, 0xE0, 0x01, 0x66,
    0x0F, 0x6C, 0xC0, 0xF7, 0xD8, 0x0F, 0x11, 0x43, 0x08, 0x5B, 0xC3, 0x83, 0xC8, 0x20, 0x89, 0x03,
    0xB8, 0xFF, 0xFF, 0xFF, 0xFF, 0xEB, 0xF2]
  instrs := [(0x0, 6), (0x6, 1), (0x7, 3), (0xa, 3), (0xd, 2), (0xf, 6), (0x15, 4), (0x19, 4),
    (0x1d, 2), (0x1f, 2), (0x21, 2), (0x23, 3), (0x26, 2), (0x28, 4), (0x2c, 8), (0x34, 4),
    (0x38, 2), (0x3a, 2), (0x3c, 4), (0x40, 4), (0x44, 3), (0x47, 5), (0x4c, 3), (0x4f, 4),
    (0x53, 2), (0x55, 4), (0x59, 1), (0x5a, 1), (0x5b, 3), (0x5e, 2), (0x60, 5), (0x65, 2)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x6 (.node 0xa (.node 0x19 (.node 0x34 (.node 0x65 .nil .nil) .nil)
    (.node 0x4f .nil .nil)) (.node 0x23 (.node 0x40 .nil .nil) (.node 0x5a .nil .nil))) (.node 0xf
    (.node 0x1f (.node 0x3a .nil .nil) (.node 0x55 .nil .nil)) (.node 0x28 (.node 0x47 .nil .nil)
    (.node 0x5e .nil .nil)))) (.node 0x7 (.node 0xd (.node 0x1d (.node 0x38 .nil .nil)
    (.node 0x53 .nil .nil)) (.node 0x26 (.node 0x44 .nil .nil) (.node 0x5b .nil .nil)))
    (.node 0x15 (.node 0x21 (.node 0x3c .nil .nil) (.node 0x59 .nil .nil)) (.node 0x2c
    (.node 0x4c .nil .nil) (.node 0x60 .nil .nil)))))
  firsts := (.node 0x0 (.node 0x9 (.node 0x12 .nil .nil) (.node 0x1c .nil .nil)) (.node 0xc
    (.node 0x1a .nil .nil) .nil))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 1, 2, 2, 1] (.node [2, 2, 4] (.node [2, 2, 2, 2, 2, 2, 2, 1] .nil .nil)
    (.node [2, 1, 2, 0] .nil .nil)) (.node [2, 2, 1, 1, 2, 1] (.node [3, 3] .nil .nil) .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffa (.node 0x6dff81ffc0ffbb (.node 0x6dff81ff40fffb .nil .nil)
    (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x6dff81ffc0fffe
    (.node 0x6dff81ffc0fff7 .nil .nil) .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 28) (orR32Imm8Effect (π.pc code 28) 3 0 0x20) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (orR32Imm8Effect (π.pc code 28) 3 0 0x20) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 29) (ForAllInputs (DataStorePre (π.pc code 29) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 29) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 29) 0 (.base 3 .none)) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 30) (movR32Imm32Effect (π.pc code 30) 5 0 0xffffffff) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (movR32Imm32Effect (π.pc code 30) 5 0 0xffffffff) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 26) (popR64Effect (π.pc code 26) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 56) (.out (π.pc code 26) (popR64Effect (π.pc code 26) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 26) (ForAllInputs (DataPopPre (π.pc code 26))) (popR64Effect (π.pc code 26) 1 3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 27) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[56]
    (.letOp (n := 59) (.out (π.pc code 27) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 27) (ForAllInputs (DataRetPre (π.pc code 27))) (retEffect) (Reg.operands [.gpr 4] [])) #v[56]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61) (some ⟨58, by decide⟩))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 18) (movR64M64Effect (π.pc code 18) 2 (.base 3 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 18) (ForAllInputs (DataLoadPre (π.pc code 18) (fun s => AddrMode.addr (.base 3 (.d8 0x60)) s ((π.pc code 18) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 18) 2 (.base 3 (.d8 0x60))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 19) (addR64M64Effect (π.pc code 19) 2 (.base 3 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 3] []) (.reg (.gpr 2))) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 19) (ForAllInputs (DataLoadPre (π.pc code 19) (fun s => AddrMode.addr (.base 3 (.d8 0x58)) s ((π.pc code 19) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (π.pc code 19) 2 (.base 3 (.d8 0x58))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.out (π.pc code 20) (shrR32Effect (π.pc code 20) 3 0 4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (shrR32Effect (π.pc code 20) 3 0 4) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[0]
    (.letOp (n := 61) (.out (π.pc code 21) (movqXmmR64Effect (π.pc code 21) 5 0 2) (EffectPart.reads (.reg (.xmm 0)) [.gpr 2] []) (.reg (.xmm 0))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movqXmmR64Effect (π.pc code 21) 5 0 2) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 22) (andR32Imm8Effect (π.pc code 22) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (andR32Imm8Effect (π.pc code 22) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 65) (.out (π.pc code 23) (punpcklqdqXmmXmmEffect (π.pc code 23) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[61, 61]
    (.letOp (n := 66) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (punpcklqdqXmmXmmEffect (π.pc code 23) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[61, 61]
    (.letOp (n := 67) (.out (π.pc code 24) (negR32Effect (π.pc code 24) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (negR32Effect (π.pc code 24) 2 0) (Reg.operands [.gpr 0] [])) #v[63]
    (.letOp (n := 69) (.exec (π.pc code 25) (ForAllInputs (DataStorePre (π.pc code 25) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 25) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 25) 4 0 (.base 3 (.d8 0x8))) (Reg.operands [.xmm 0, .gpr 3] [])) #v[65, 3]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 67), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (movR32M32LowEffect (π.pc code 12) 0 (.base 3 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 12) (ForAllInputs (DataLoadPre (π.pc code 12) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 12) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 12) 0 (.base 3 .none)) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 13) (pxorXmmXmmEffect (π.pc code 13) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 58) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (pxorXmmXmmEffect (π.pc code 13) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 59) (.exec (π.pc code 14) (ForAllInputs (DataStorePre (π.pc code 14) (fun s => AddrMode.addr (.base 3 (.d8 0x38)) s ((π.pc code 14) + BitVec.ofNat 64 8)) 8)) (movM64Imm32Effect (π.pc code 14) (.base 3 (.d8 0x38)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 15) (ForAllInputs (DataStorePre (π.pc code 15) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((π.pc code 15) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 15) 4 0 (.base 3 (.d8 0x20))) (Reg.operands [.xmm 0, .gpr 3] [])) #v[57, 3]
    (.letOp (n := 61) (.out (π.pc code 16) (testAlImm8Effect (π.pc code 16) 0x4) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (testAlImm8Effect (π.pc code 16) 0x4) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 63) (.pure (condOp 5)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 5, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 3, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (xorR32R32Effect (π.pc code 9) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (xorR32R32Effect (π.pc code 9) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 10) (xorR32R32Effect (π.pc code 10) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (xorR32R32Effect (π.pc code 10) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 11) (callEffect (callMemPtr (π.pc code 11) (.base 7 (.d8 0x48))) ((π.pc code 11) + BitVec.ofNat 64 (callMemLen (.base 7 (.d8 0x48))))) (EffectPart.reads (.target) [.gpr 4, .gpr 7] []) (.target)) #v[4, 7]
    (.letOp (n := 60) (.out (π.pc code 11) (callEffect (callMemPtr (π.pc code 11) (.base 7 (.d8 0x48))) ((π.pc code 11) + BitVec.ofNat 64 (callMemLen (.base 7 (.d8 0x48))))) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 7] []) (.reg (.gpr 4))) #v[4, 7]
    (.letOp (n := 61) (.exec (π.pc code 11) (ForAllInputs (DataCallMemPre (π.pc code 11) (.base 7 (.d8 0x48)))) (callEffect (callMemPtr (π.pc code 11) (.base 7 (.d8 0x48))) ((π.pc code 11) + BitVec.ofNat 64 (callMemLen (.base 7 (.d8 0x48))))) (Reg.operands [.gpr 4, .gpr 7] [])) #v[4, 7]
    (.letOp (n := 62) (.const ⟨64, π.pc code 12⟩) #v[]
    (.terminate (.switchCall ⟨59, by decide⟩ (VM.functionEdges π ["__stdio_write", "__stdout_write", "sn_write"] (RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 60), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63)) { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 62) })))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movR32M32LowEffect (π.pc code 0) 2 (.base 7 (.d32 0x88))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataLoadPre (π.pc code 0) (fun s => AddrMode.addr (.base 7 (.d32 0x88)) s ((π.pc code 0) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 0) 2 (.base 7 (.d32 0x88))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.out (π.pc code 3) (leaR32Effect (π.pc code 3) 3 0 (.base 2 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (leaR32Effect (π.pc code 3) 3 0 (.base 2 (.d8 0xff))) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 4) (orR32R32Effect (π.pc code 4) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[61, 55]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (orR32R32Effect (π.pc code 4) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[61, 55]
    (.letOp (n := 65) (.exec (π.pc code 5) (ForAllInputs (DataStorePre (π.pc code 5) (fun s => AddrMode.addr (.base 7 (.d32 0x88)) s ((π.pc code 5) + BitVec.ofNat 64 6)) 4)) (movM32R32LowEffect (π.pc code 5) 0 (.base 7 (.d32 0x88))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[63, 7]
    (.letOp (n := 66) (.out (π.pc code 6) (movR64M64Effect (π.pc code 6) 0 (.base 7 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 67) (.exec (π.pc code 6) (ForAllInputs (DataLoadPre (π.pc code 6) (fun s => AddrMode.addr (.base 7 (.d8 0x38)) s ((π.pc code 6) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 6) 0 (.base 7 (.d8 0x38))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 68) (.out (π.pc code 7) (cmpMREffect (π.pc code 7) 4 64 0 (.base 7 (.d8 0x28))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 7] []) (.flag .ZF)) #v[66, 7]
    (.letOp (n := 69) (.exec (π.pc code 7) (ForAllInputs (DataLoadPre (π.pc code 7) (fun s => AddrMode.addr (.base 7 (.d8 0x28)) s ((π.pc code 7) + BitVec.ofNat 64 4)) 8)) (cmpMREffect (π.pc code 7) 4 64 0 (.base 7 (.d8 0x28))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[66, 7]
    (.letOp (n := 70) (.pure (condOp 4)) #v[68]
    (.terminate (.condBr (Fin.last 70) ⟨.local 2, RegMap.args [(0, 66), (1, 1), (2, 55), (3, 59), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ ⟨.local 1, RegMap.args [(0, 66), (1, 1), (2, 55), (3, 59), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) (.node (b5 π) .nil .nil)) (.node (b2 π)
    (.node (b4 π) .nil .nil) .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__toread", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40f15f : Nat := 0
noncomputable abbrev block_0x40f17e : Nat := 1
noncomputable abbrev block_0x40f185 : Nat := 2
noncomputable abbrev block_0x40f19b : Nat := 3
noncomputable abbrev block_0x40f1b8 : Nat := 4
noncomputable abbrev block_0x40f1ba : Nat := 5

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 6 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 6 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__toread
