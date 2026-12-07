/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Stos
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.Lift.Rep
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Gate.Img.Fn.f_400014

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x54, 0x49, 0x89, 0xE4, 0x48, 0x8D, 0x25, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x4C, 0x89, 0xE4, 0x41, 0x5C, 0x49, 0x89, 0xC3, 0x48, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00,
    0xB9, 0x00, 0x80, 0x00, 0x00, 0x31, 0xC0, 0xF3, 0x48, 0xAB, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C,
    0x89, 0xD8, 0xC3]
  instrs := [(0x0, 2), (0x2, 3), (0x5, 7), (0xc, 5), (0x11, 3), (0x14, 2), (0x16, 3), (0x19, 7),
    (0x20, 5), (0x25, 2), (0x27, 3), (0x2a, 5), (0x2f, 3), (0x32, 1)]
  relocs := [⟨0x8, .pc32, "*ABS*", 4489212⟩, ⟨0xd, .plt32, "f_4011a0", (-4)⟩,
    ⟨0x1c, .pc32, "*ABS*", 4227068⟩, ⟨0x2b, .plt32, "f_400047", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0xc (.node 0x19 .nil .nil) (.node 0x2a .nil .nil))
    (.node 0x14 (.node 0x25 .nil .nil) (.node 0x32 .nil .nil))) (.node 0x5 (.node 0x11
    (.node 0x20 .nil .nil) (.node 0x2f .nil .nil)) (.node 0x16 (.node 0x27 .nil .nil) .nil)))
  firsts := (.node 0x0 (.node 0x4 (.node 0xb .nil .nil) .nil) (.node 0xa
    (.node 0xc .nil .nil) .nil))

noncomputable def sig : FnSig := ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 3] (.node [2, 3, 2, 2, 2, 2] (.node [3] .nil .nil) .nil) (.node [4]
    (.node [2, 3] .nil .nil) .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0ffff (.node 0x6c00807fc0f76d (.node 0x6c00807fc0ffff .nil .nil) .nil)
    (.node 0x6c00807fc0ffff (.node 0x6c00807fc0fffe .nil .nil) .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (movR64R64Effect (π.pc code 12) 0 11) (EffectPart.reads (.reg (.gpr 0)) [.gpr 11] []) (.reg (.gpr 0))) #v[11]
    (.letOp (n := 56) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movR64R64Effect (π.pc code 12) 0 11) (Reg.operands [.gpr 11] [])) #v[11]
    (.letOp (n := 57) (.out (π.pc code 13) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 13) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 13) (ForAllInputs (DataRetPre (π.pc code 13))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (callEffect (fun _ => (π.sym "f_400047")) (π.pc code 12)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 11) (ForAllInputs (DataPushPre (π.pc code 11))) (callEffect (fun _ => (π.sym "f_400047")) (π.pc code 12)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 12⟩) #v[]
    (.terminate (.call ⟨.fn "f_400047", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 4, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (repStosStepEffect 64 (π.pc code 10) 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 7))) #v[0, 7, 1, 22]
    (.letOp (n := 56) (.out (π.pc code 10) (repStosStepEffect 64 (π.pc code 10) 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 1))) #v[0, 7, 1, 22]
    (.letOp (n := 57) (.exec (π.pc code 10) (ForAllInputs (RepStosStepPre (π.pc code 10) 8)) (repStosStepEffect 64 (π.pc code 10) 3) (Reg.operands [.gpr 0, .gpr 7, .gpr 1, .df] [])) #v[0, 7, 1, 22]
    (.letOp (n := 58) (.pure nonzeroOp) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 2, RegMap.args [(0, 0), (1, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 4 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 12] []) (.reg (.gpr 4))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 4 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 5) (popR64Effect (π.pc code 5) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 5) (popR64Effect (π.pc code 5) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 5) (ForAllInputs (DataPopPre (π.pc code 5))) (popR64Effect (π.pc code 5) 2 12) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 11 0) (EffectPart.reads (.reg (.gpr 11)) [.gpr 0] []) (.reg (.gpr 11))) #v[0]
    (.letOp (n := 61) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 11 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 62) (.out (π.pc code 7) (leaR64Effect (π.pc code 7) 7 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 63) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (leaR64Effect (π.pc code 7) 7 (.rip (π.rel32 code 2))) (Reg.operands [] [])) #v[]
    (.letOp (n := 64) (.out (π.pc code 8) (movR32Imm32Effect (π.pc code 8) 5 1 0x8000) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 65) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR32Imm32Effect (π.pc code 8) 5 1 0x8000) (Reg.operands [] [])) #v[]
    (.letOp (n := 66) (.out (π.pc code 9) (xorR32R32Effect (π.pc code 9) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 67) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (xorR32R32Effect (π.pc code 9) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 66), (1, 64), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 62), (8, 8), (9, 9), (10, 10), (11, 60), (12, 57), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[4, 12]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[4, 12]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 12 4) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 12 4) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 2) (leaR64Effect (π.pc code 2) 4 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 4)) [] []) (.reg (.gpr 4))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (leaR64Effect (π.pc code 2) 4 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 3) (callEffect (fun _ => (π.sym "f_4011a0")) (π.pc code 4)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (callEffect (fun _ => (π.sym "f_4011a0")) (π.pc code 4)) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 63) (.const ⟨64, π.pc code 4⟩) #v[]
    (.terminate (.call ⟨.fn "f_4011a0", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) .nil) (.node (b2 π) (.node
    (b4 π) .nil .nil) .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"f_400014", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x400014 : Nat := 0
noncomputable abbrev block_0x400025 : Nat := 1
noncomputable abbrev block_0x40003b : Nat := 2
noncomputable abbrev block_0x40003e : Nat := 3
noncomputable abbrev block_0x400043 : Nat := 4

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 5 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 5 (by kernel_decide)

end ProvableZdr.Gate.Img.Fn.f_400014
