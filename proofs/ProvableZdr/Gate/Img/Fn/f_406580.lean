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
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Gate.Img.Fn.f_406580

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x48, 0x83, 0xEC, 0x18, 0x49, 0x89, 0xF2, 0x48, 0x8B, 0x44, 0x24, 0x20, 0x48, 0x8D, 0x70, 0x10,
    0x4C, 0x39, 0xCE, 0x77, 0x1C, 0x48, 0x89, 0x34, 0x24, 0x4C, 0x89, 0xD6, 0x49, 0x89, 0xC1, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0x89, 0x44, 0x24, 0x14, 0x85, 0xC0, 0x75, 0x0F, 0x48, 0x83, 0xC4, 0x18,
    0xC3, 0x31, 0xFF, 0x4C, 0x89, 0xCA, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x7C, 0x24, 0x14,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  instrs := [(0x0, 4), (0x4, 3), (0x7, 5), (0xc, 4), (0x10, 3), (0x13, 2), (0x15, 4), (0x19, 3),
    (0x1c, 3), (0x1f, 5), (0x24, 4), (0x28, 2), (0x2a, 2), (0x2c, 4), (0x30, 1), (0x31, 2),
    (0x33, 3), (0x36, 5), (0x3b, 5), (0x40, 5), (0x45, 10)]
  relocs := [⟨0x20, .plt32, "aes128gcm_encrypt_in_place", (-4)⟩, ⟨0x37, .plt32, "f_405e40", (-4)⟩,
    ⟨0x41, .plt32, "f_406578", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x4 (.node 0xc (.node 0x19 (.node 0x31 .nil .nil) .nil) (.node 0x28
    (.node 0x40 .nil .nil) .nil)) (.node 0x13 (.node 0x1f (.node 0x36 .nil .nil) .nil)
    (.node 0x2c .nil .nil))) (.node 0x7 (.node 0x10 (.node 0x1c (.node 0x33 .nil .nil) .nil)
    (.node 0x2a (.node 0x45 .nil .nil) .nil)) (.node 0x15 (.node 0x24 (.node 0x3b .nil .nil) .nil)
    (.node 0x30 .nil .nil))))
  firsts := (.node 0x0 (.node 0x6 (.node 0xd .nil .nil) (.node 0x12 .nil .nil)) (.node 0xa
    (.node 0xf .nil .nil) (.node 0x14 .nil .nil)))

noncomputable def sig : FnSig := ⟨0x6c00807fc0fbff, 0x6c00807fc0f7ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 3, 1] (.node [1, 2, 2, 3] (.node [2, 3] .nil .nil) (.node [2, 3] .nil .nil))
    (.node [1, 2, 1] (.node [2, 2, 3] .nil .nil) (.node [1] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0fbfe (.node 0x6c00807fc0f5ff (.node 0x6c00807fc0f7ff .nil .nil)
    (.node 0x6c00807fc0ff7f .nil .nil)) (.node 0x6c00807fc0ffff (.node 0x6c00807fc0ff7b .nil .nil)
    (.node 0x0 .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 20)

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 18) (leaR64Effect (π.pc code 18) 7 (.sib 4 none 0 (.d8 0x14))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (leaR64Effect (π.pc code 18) 7 (.sib 4 none 0 (.d8 0x14))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 19) (callEffect (fun _ => (π.sym "f_406578")) (π.pc code 20)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 19) (ForAllInputs (DataPushPre (π.pc code 19))) (callEffect (fun _ => (π.sym "f_406578")) (π.pc code 20)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 20⟩) #v[]
    (.terminate (.call ⟨.fn "f_406578", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 15) (xorR32R32Effect (π.pc code 15) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (xorR32R32Effect (π.pc code 15) 2 7 7) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 16) (movR64R64Effect (π.pc code 16) 2 9) (EffectPart.reads (.reg (.gpr 2)) [.gpr 9] []) (.reg (.gpr 2))) #v[9]
    (.letOp (n := 58) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (movR64R64Effect (π.pc code 16) 2 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 59) (.out (π.pc code 17) (callEffect (fun _ => (π.sym "f_405e40")) (π.pc code 18)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 17) (ForAllInputs (DataPushPre (π.pc code 17))) (callEffect (fun _ => (π.sym "f_405e40")) (π.pc code 18)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 18⟩) #v[]
    (.terminate (.call ⟨.fn "f_405e40", RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 59), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 5, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (addR64Imm8Effect (π.pc code 13) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (addR64Imm8Effect (π.pc code 13) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 14) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 14) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 14) (ForAllInputs (DataRetPre (π.pc code 14))) (retEffect) (Reg.operands [.gpr 4] [])) #v[55]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 10) (ForAllInputs (DataStorePre (π.pc code 10) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 10) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 10) 0 (.sib 4 none 0 (.d8 0x14))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 56) (.out (π.pc code 11) (testR32R32Effect (π.pc code 11) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 57) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (testR32R32Effect (π.pc code 11) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 58) (.pure (condOp 5)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 6) (ForAllInputs (DataStorePre (π.pc code 6) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 6) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 6) 6 (.sib 4 none 0 .none)) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.letOp (n := 56) (.out (π.pc code 7) (movR64R64Effect (π.pc code 7) 6 10) (EffectPart.reads (.reg (.gpr 6)) [.gpr 10] []) (.reg (.gpr 6))) #v[10]
    (.letOp (n := 57) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR64R64Effect (π.pc code 7) 6 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 58) (.out (π.pc code 8) (movR64R64Effect (π.pc code 8) 9 0) (EffectPart.reads (.reg (.gpr 9)) [.gpr 0] []) (.reg (.gpr 9))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR64R64Effect (π.pc code 8) 9 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 60) (.out (π.pc code 9) (callEffect (fun _ => (π.sym "aes128gcm_encrypt_in_place")) (π.pc code 10)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 9) (ForAllInputs (DataPushPre (π.pc code 9))) (callEffect (fun _ => (π.sym "aes128gcm_encrypt_in_place")) (π.pc code 10)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 62) (.const ⟨64, π.pc code 10⟩) #v[]
    (.terminate (.call ⟨.fn "aes128gcm_encrypt_in_place", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 60), (5, 5), (6, 56), (7, 7), (8, 8), (9, 58), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 62) })))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (subR64Imm8Effect (π.pc code 0) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (subR64Imm8Effect (π.pc code 0) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 10 6) (EffectPart.reads (.reg (.gpr 10)) [.gpr 6] []) (.reg (.gpr 10))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 10 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64M64Effect (π.pc code 2) 0 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataLoadPre (π.pc code 2) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 2) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 2) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 3) (leaR64Effect (π.pc code 3) 6 (.base 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (leaR64Effect (π.pc code 3) 6 (.base 0 (.d8 0x10))) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 4) (cmpR64R64Effect (π.pc code 4) 6 9) (EffectPart.reads (.flag .CF) [.gpr 6, .gpr 9] []) (.flag .CF)) #v[61, 9]
    (.letOp (n := 64) (.out (π.pc code 4) (cmpR64R64Effect (π.pc code 4) 6 9) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 9] []) (.flag .ZF)) #v[61, 9]
    (.letOp (n := 65) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (cmpR64R64Effect (π.pc code 4) 6 9) (Reg.operands [.gpr 6, .gpr 9] [])) #v[61, 9]
    (.letOp (n := 66) (.pure (condOp 7)) #v[63, 64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 4, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 61), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 1, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 61), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) (.node (b5 π) .nil .nil)) (.node (b2 π)
    (.node (b4 π) .nil .nil) (.node (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"f_406580", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x406580 : Nat := 0
noncomputable abbrev block_0x406595 : Nat := 1
noncomputable abbrev block_0x4065a4 : Nat := 2
noncomputable abbrev block_0x4065ac : Nat := 3
noncomputable abbrev block_0x4065b1 : Nat := 4
noncomputable abbrev block_0x4065bb : Nat := 5
noncomputable abbrev block_0x4065c5 : Nat := 6

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 7 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 7 (by kernel_decide)

end ProvableZdr.Gate.Img.Fn.f_406580
