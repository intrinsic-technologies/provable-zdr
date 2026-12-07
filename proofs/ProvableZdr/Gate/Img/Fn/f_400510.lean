/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Gate.Img.Fn.f_400510

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x55, 0x53, 0x48, 0x83, 0xEC, 0x18, 0x89, 0xFD, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xC3,
    0x48, 0x85, 0xC0, 0x78, 0x28, 0xC7, 0x44, 0x24, 0x08, 0x28, 0x00, 0x00, 0x00, 0x89, 0x6C, 0x24,
    0x0C, 0x48, 0xC7, 0x44, 0x24, 0x10, 0x03, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x74, 0x24, 0x08, 0x48,
    0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0xC1, 0xE8, 0x3F, 0xEB, 0x05, 0xB8, 0x01, 0x00,
    0x00, 0x00, 0x48, 0x89, 0xDA, 0x48, 0x83, 0xC4, 0x18, 0x5B, 0x5D, 0xC3]
  instrs := [(0x0, 1), (0x1, 1), (0x2, 4), (0x6, 2), (0x8, 5), (0xd, 3), (0x10, 3), (0x13, 2),
    (0x15, 8), (0x1d, 4), (0x21, 9), (0x2a, 5), (0x2f, 3), (0x32, 5), (0x37, 4), (0x3b, 2),
    (0x3d, 5), (0x42, 3), (0x45, 4), (0x49, 1), (0x4a, 1), (0x4b, 1)]
  relocs := [⟨0x9, .plt32, "f_4001c0", (-4)⟩, ⟨0x33, .plt32, "f_4001e0", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x6 (.node 0x13 (.node 0x3b .nil .nil) .nil) (.node 0x2a
    (.node 0x49 .nil .nil) .nil)) (.node 0xd (.node 0x1d (.node 0x42 .nil .nil) .nil) (.node 0x32
    (.node 0x4b .nil .nil) .nil))) (.node 0x2 (.node 0x8 (.node 0x15 (.node 0x3d .nil .nil) .nil)
    (.node 0x2f (.node 0x4a .nil .nil) .nil)) (.node 0x10 (.node 0x21 (.node 0x45 .nil .nil) .nil)
    (.node 0x37 .nil .nil))))
  firsts := (.node 0x0 (.node 0x5 (.node 0xe .nil .nil) (.node 0x11 .nil .nil)) (.node 0x8
    (.node 0x10 .nil .nil) .nil))

noncomputable def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 3] (.node [2, 2, 1] (.node [2, 0] .nil .nil)
    (.node [2, 2, 3, 3, 3] .nil .nil)) (.node [1, 1, 1, 2, 2, 3] (.node [2] .nil .nil) .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f3ff (.node 0x6c00807fc0fff7 (.node 0x6c00807fc0ffdb .nil .nil)
    (.node 0x6c00807fc0ffdb .nil .nil)) (.node 0x6c00807fc0f33f
    (.node 0x6c00807fc0ffda .nil .nil) .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (movR64R64Effect (π.pc code 17) 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (movR64R64Effect (π.pc code 17) 2 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 18) (addR64Imm8Effect (π.pc code 18) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (addR64Imm8Effect (π.pc code 18) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 19) (popR64Effect (π.pc code 19) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[57]
    (.letOp (n := 60) (.out (π.pc code 19) (popR64Effect (π.pc code 19) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 19) (ForAllInputs (DataPopPre (π.pc code 19))) (popR64Effect (π.pc code 19) 1 3) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 62) (.out (π.pc code 20) (popR64Effect (π.pc code 20) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 20) (popR64Effect (π.pc code 20) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 20) (ForAllInputs (DataPopPre (π.pc code 20))) (popR64Effect (π.pc code 20) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 21) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[63]
    (.letOp (n := 66) (.out (π.pc code 21) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 21) (ForAllInputs (DataRetPre (π.pc code 21))) (retEffect) (Reg.operands [.gpr 4] [])) #v[63]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 55), (3, 59), (4, 66), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 68) (some ⟨65, by decide⟩)))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 16) (movR32Imm32Effect (π.pc code 16) 5 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (movR32Imm32Effect (π.pc code 16) 5 0 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 14) (shrR64Effect (π.pc code 14) 4 0 63) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (shrR64Effect (π.pc code 14) 4 0 63) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[0]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 8) (ForAllInputs (DataStorePre (π.pc code 8) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 8) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 8) 8 (.sib 4 none 0 (.d8 0x8)) 0x28) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 9) (ForAllInputs (DataStorePre (π.pc code 9) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 9) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 9) 5 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 5, .gpr 4] [])) #v[5, 4]
    (.letOp (n := 57) (.exec (π.pc code 10) (ForAllInputs (DataStorePre (π.pc code 10) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 10) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 10) (.sib 4 none 0 (.d8 0x10)) 0x3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 11) (leaR64Effect (π.pc code 11) 6 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (leaR64Effect (π.pc code 11) 6 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.out (π.pc code 12) (movR64R64Effect (π.pc code 12) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 61) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movR64R64Effect (π.pc code 12) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 62) (.out (π.pc code 13) (callEffect (fun _ => (π.sym "f_4001e0")) (π.pc code 14)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 13) (ForAllInputs (DataPushPre (π.pc code 13))) (callEffect (fun _ => (π.sym "f_4001e0")) (π.pc code 14)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.const ⟨64, π.pc code 14⟩) #v[]
    (.terminate (.call ⟨.fn "f_4001e0", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 62), (5, 5), (6, 58), (7, 60), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 64) })))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 5) (movR64R64Effect (π.pc code 5) 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR64R64Effect (π.pc code 5) 3 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 6) (testR64R64Effect (π.pc code 6) 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (testR64R64Effect (π.pc code 6) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 59) (.pure (condOp 8)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[4, 5]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[4, 5]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.out (π.pc code 2) (subR64Imm8Effect (π.pc code 2) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (subR64Imm8Effect (π.pc code 2) 4 0x18) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 3) (movR32R32Effect (π.pc code 3) 2 5 7) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7] []) (.reg (.gpr 5))) #v[7]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR32R32Effect (π.pc code 3) 2 5 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 63) (.out (π.pc code 4) (callEffect (fun _ => (π.sym "f_4001c0")) (π.pc code 5)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (callEffect (fun _ => (π.sym "f_4001c0")) (π.pc code 5)) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 65) (.const ⟨64, π.pc code 5⟩) #v[]
    (.terminate (.call ⟨.fn "f_4001c0", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) (.node (b5 π) .nil .nil)) (.node (b2 π)
    (.node (b4 π) .nil .nil) .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"f_400510", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x400510 : Nat := 0
noncomputable abbrev block_0x40051d : Nat := 1
noncomputable abbrev block_0x400525 : Nat := 2
noncomputable abbrev block_0x400547 : Nat := 3
noncomputable abbrev block_0x40054d : Nat := 4
noncomputable abbrev block_0x400552 : Nat := 5

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 6 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 6 (by kernel_decide)

end ProvableZdr.Gate.Img.Fn.f_400510
