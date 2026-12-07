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
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Gate.Img.Fn.f_406010

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x48, 0x8B, 0x4E, 0x08, 0x48, 0x8B, 0x46, 0x10, 0x49, 0x89, 0xC8, 0x49, 0x29, 0xC0, 0x4C, 0x39,
    0xC2, 0x76, 0x0C, 0xC6, 0x47, 0x08, 0x01, 0x48, 0xC7, 0x07, 0x00, 0x00, 0x00, 0x00, 0xC3, 0x49,
    0x89, 0xC0, 0x49, 0x01, 0xD0, 0x72, 0x14, 0x49, 0x39, 0xC8, 0x77, 0x0F, 0x48, 0x03, 0x06, 0x4C,
    0x89, 0x46, 0x10, 0x48, 0x89, 0x07, 0x48, 0x89, 0x57, 0x08, 0xC3, 0x50, 0x48, 0x89, 0xC7, 0x4C,
    0x89, 0xC6, 0x48, 0x89, 0xCA, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00]
  instrs := [(0x0, 4), (0x4, 4), (0x8, 3), (0xb, 3), (0xe, 3), (0x11, 2), (0x13, 4), (0x17, 7),
    (0x1e, 1), (0x1f, 3), (0x22, 3), (0x25, 2), (0x27, 3), (0x2a, 2), (0x2c, 3), (0x2f, 4),
    (0x33, 3), (0x36, 4), (0x3a, 1), (0x3b, 1), (0x3c, 3), (0x3f, 3), (0x42, 3), (0x45, 5),
    (0x4a, 6)]
  relocs := [⟨0x46, .plt32, "f_405e40", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x4 (.node 0xb (.node 0x17 (.node 0x2f .nil .nil)
    (.node 0x45 .nil .nil)) (.node 0x25 (.node 0x3b .nil .nil) .nil)) (.node 0x11 (.node 0x1f
    (.node 0x36 .nil .nil) .nil) (.node 0x2a (.node 0x3f .nil .nil) .nil))) (.node 0x8 (.node 0xe
    (.node 0x1e (.node 0x33 .nil .nil) (.node 0x4a .nil .nil)) (.node 0x27
    (.node 0x3c .nil .nil) .nil)) (.node 0x13 (.node 0x22 (.node 0x3a .nil .nil) .nil) (.node 0x2c
    (.node 0x42 .nil .nil) .nil))))
  firsts := (.node 0x0 (.node 0x6 (.node 0xc .nil .nil) (.node 0x13 .nil .nil)) (.node 0x9
    (.node 0xe .nil .nil) (.node 0x18 .nil .nil)))

noncomputable def sig : FnSig := ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 3, 1] (.node [1, 1, 3] (.node [3, 1] .nil .nil)
    (.node [2, 2, 2, 2, 3] .nil .nil)) (.node [2, 3, 1] (.node [2, 1, 1, 1, 3] .nil .nil)
    (.node [1] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0fefc (.node 0x6c00807fc0ffff (.node 0x6c00807fc0ffff .nil .nil)
    (.node 0x6c00807fc0ff3b .nil .nil)) (.node 0x6c00807fc0feff (.node 0x6c00807fc0ffff .nil .nil)
    (.node 0x0 .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 24)

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (pushR64Effect (π.pc code 19) 1 0) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 0] []) (.reg (.gpr 4))) #v[4, 0]
    (.letOp (n := 56) (.exec (π.pc code 19) (ForAllInputs (DataPushPre (π.pc code 19))) (pushR64Effect (π.pc code 19) 1 0) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 0]
    (.letOp (n := 57) (.out (π.pc code 20) (movR64R64Effect (π.pc code 20) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR64R64Effect (π.pc code 20) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 21) (movR64R64Effect (π.pc code 21) 6 8) (EffectPart.reads (.reg (.gpr 6)) [.gpr 8] []) (.reg (.gpr 6))) #v[8]
    (.letOp (n := 60) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR64R64Effect (π.pc code 21) 6 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 61) (.out (π.pc code 22) (movR64R64Effect (π.pc code 22) 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[1]
    (.letOp (n := 62) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR64R64Effect (π.pc code 22) 2 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 63) (.out (π.pc code 23) (callEffect (fun _ => (π.sym "f_405e40")) (π.pc code 24)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 23) (ForAllInputs (DataPushPre (π.pc code 23))) (callEffect (fun _ => (π.sym "f_405e40")) (π.pc code 24)) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 65) (.const ⟨64, π.pc code 24⟩) #v[]
    (.terminate (.call ⟨.fn "f_405e40", RegMap.args [(0, 0), (1, 1), (2, 61), (3, 3), (4, 63), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 14) (addR64M64Effect (π.pc code 14) 0 (.base 6 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 6] []) (.reg (.gpr 0))) #v[0, 6]
    (.letOp (n := 56) (.exec (π.pc code 14) (ForAllInputs (DataLoadPre (π.pc code 14) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 14) + BitVec.ofNat 64 3)) 8)) (addR64M64Effect (π.pc code 14) 0 (.base 6 .none)) (Reg.operands [.gpr 0, .gpr 6] [])) #v[0, 6]
    (.letOp (n := 57) (.exec (π.pc code 15) (ForAllInputs (DataStorePre (π.pc code 15) (fun s => AddrMode.addr (.base 6 (.d8 0x10)) s ((π.pc code 15) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 15) 8 (.base 6 (.d8 0x10))) (Reg.operands [.gpr 8, .gpr 6] [])) #v[8, 6]
    (.letOp (n := 58) (.exec (π.pc code 16) (ForAllInputs (DataStorePre (π.pc code 16) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 16) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 16) 0 (.base 7 .none)) (Reg.operands [.gpr 0, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 59) (.exec (π.pc code 17) (ForAllInputs (DataStorePre (π.pc code 17) (fun s => AddrMode.addr (.base 7 (.d8 0x8)) s ((π.pc code 17) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 17) 2 (.base 7 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 7] [])) #v[2, 7]
    (.letOp (n := 60) (.out (π.pc code 18) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 61) (.out (π.pc code 18) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 18) (ForAllInputs (DataRetPre (π.pc code 18))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63) (some ⟨60, by decide⟩))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (cmpR64R64Effect (π.pc code 12) 8 1) (EffectPart.reads (.flag .CF) [.gpr 8, .gpr 1] []) (.flag .CF)) #v[8, 1]
    (.letOp (n := 56) (.out (π.pc code 12) (cmpR64R64Effect (π.pc code 12) 8 1) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 1] []) (.flag .ZF)) #v[8, 1]
    (.letOp (n := 57) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (cmpR64R64Effect (π.pc code 12) 8 1) (Reg.operands [.gpr 8, .gpr 1] [])) #v[8, 1]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (movR64R64Effect (π.pc code 9) 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR64R64Effect (π.pc code 9) 8 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 10) (addR64R64Effect (π.pc code 10) 8 2) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .gpr 2] []) (.reg (.gpr 8))) #v[55, 2]
    (.letOp (n := 58) (.out (π.pc code 10) (addR64R64Effect (π.pc code 10) 8 2) (EffectPart.reads (.flag .CF) [.gpr 8, .gpr 2] []) (.flag .CF)) #v[55, 2]
    (.letOp (n := 59) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (addR64R64Effect (π.pc code 10) 8 2) (Reg.operands [.gpr 8, .gpr 2] [])) #v[55, 2]
    (.letOp (n := 60) (.pure (condOp 2)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 6) (ForAllInputs (DataStorePre (π.pc code 6) (fun s => AddrMode.addr (.base 7 (.d8 0x8)) s ((π.pc code 6) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 6) (.base 7 (.d8 0x8)) 0x1) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 7) (ForAllInputs (DataStorePre (π.pc code 7) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 7) + BitVec.ofNat 64 7)) 8)) (movM64Imm32Effect (π.pc code 7) (.base 7 .none) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 8) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 8) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 8) (ForAllInputs (DataRetPre (π.pc code 8))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movR64M64Effect (π.pc code 0) 1 (.base 6 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataLoadPre (π.pc code 0) (fun s => AddrMode.addr (.base 6 (.d8 0x8)) s ((π.pc code 0) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 0) 1 (.base 6 (.d8 0x8))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64M64Effect (π.pc code 1) 0 (.base 6 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataLoadPre (π.pc code 1) (fun s => AddrMode.addr (.base 6 (.d8 0x10)) s ((π.pc code 1) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 1) 0 (.base 6 (.d8 0x10))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 8 1) (EffectPart.reads (.reg (.gpr 8)) [.gpr 1] []) (.reg (.gpr 8))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 8 1) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 3) (subR64R64Effect (π.pc code 3) 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .gpr 0] []) (.reg (.gpr 8))) #v[59, 57]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (subR64R64Effect (π.pc code 3) 8 0) (Reg.operands [.gpr 8, .gpr 0] [])) #v[59, 57]
    (.letOp (n := 63) (.out (π.pc code 4) (cmpR64R64Effect (π.pc code 4) 2 8) (EffectPart.reads (.flag .CF) [.gpr 2, .gpr 8] []) (.flag .CF)) #v[2, 61]
    (.letOp (n := 64) (.out (π.pc code 4) (cmpR64R64Effect (π.pc code 4) 2 8) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 8] []) (.flag .ZF)) #v[2, 61]
    (.letOp (n := 65) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (cmpR64R64Effect (π.pc code 4) 2 8) (Reg.operands [.gpr 2, .gpr 8] [])) #v[2, 61]
    (.letOp (n := 66) (.pure (condOp 6)) #v[63, 64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 2, RegMap.args [(0, 57), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 1, RegMap.args [(0, 57), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) (.node (b5 π) .nil .nil)) (.node (b2 π)
    (.node (b4 π) .nil .nil) (.node (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"f_406010", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x406010 : Nat := 0
noncomputable abbrev block_0x406023 : Nat := 1
noncomputable abbrev block_0x40602f : Nat := 2
noncomputable abbrev block_0x406037 : Nat := 3
noncomputable abbrev block_0x40603c : Nat := 4
noncomputable abbrev block_0x40604b : Nat := 5
noncomputable abbrev block_0x40605a : Nat := 6

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 7 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 7 (by kernel_decide)

end ProvableZdr.Gate.Img.Fn.f_406010
