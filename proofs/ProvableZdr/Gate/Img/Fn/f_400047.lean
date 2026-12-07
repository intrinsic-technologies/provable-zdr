/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Stos
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.Lift.Rep
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Gate.Img.Fn.f_400047

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x31, 0xC0, 0x48, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x0D, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x29, 0xF9, 0xF3, 0xAA, 0x48, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x0D, 0x00,
    0x00, 0x00, 0x00, 0x48, 0x29, 0xF9, 0xF3, 0xAA, 0x48, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x8D, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x48, 0x29, 0xF9, 0xF3, 0xAA, 0xC3]
  instrs := [(0x0, 2), (0x2, 7), (0x9, 7), (0x10, 3), (0x13, 2), (0x15, 7), (0x1c, 7), (0x23, 3),
    (0x26, 2), (0x28, 7), (0x2f, 7), (0x36, 3), (0x39, 2), (0x3b, 1)]
  relocs := [⟨0x5, .pc32, "*ABS*", 3145724⟩, ⟨0xc, .pc32, "*ABS*", 3215356⟩,
    ⟨0x18, .pc32, "*ABS*", 570425340⟩, ⟨0x1f, .pc32, "*ABS*", 570429436⟩,
    ⟨0x2b, .pc32, "*ABS*", 838860796⟩, ⟨0x32, .pc32, "*ABS*", 838864892⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x10 (.node 0x23 .nil .nil) (.node 0x36 .nil .nil))
    (.node 0x15 (.node 0x28 .nil .nil) (.node 0x3b .nil .nil))) (.node 0x9 (.node 0x13
    (.node 0x26 .nil .nil) (.node 0x39 .nil .nil)) (.node 0x1c (.node 0x2f .nil .nil) .nil)))
  firsts := (.node 0x0 (.node 0x4 (.node 0x8 .nil .nil) (.node 0xc .nil .nil)) (.node 0x5
    (.node 0x9 .nil .nil) (.node 0xd .nil .nil)))

noncomputable def sig : FnSig := ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2] (.node [4] (.node [4] .nil .nil) (.node [4] .nil .nil)) (.node [2, 2, 2]
    (.node [2, 2, 2] .nil .nil) (.node [3] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0ff7c (.node 0x6c00807fc0ffff (.node 0x6c00807fc0ffff .nil .nil)
    (.node 0x6c00807fc0ffff .nil .nil)) (.node 0x6c00807fc0ff7d (.node 0x6c00807fc0ff7d .nil .nil)
    (.node 0x6c00807fc0ffff .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 13) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 13) (ForAllInputs (DataRetPre (π.pc code 13))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (repStosStepEffect 8 (π.pc code 12) 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 7))) #v[0, 7, 1, 22]
    (.letOp (n := 56) (.out (π.pc code 12) (repStosStepEffect 8 (π.pc code 12) 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 1))) #v[0, 7, 1, 22]
    (.letOp (n := 57) (.exec (π.pc code 12) (ForAllInputs (RepStosStepPre (π.pc code 12) 1)) (repStosStepEffect 8 (π.pc code 12) 2) (Reg.operands [.gpr 0, .gpr 7, .gpr 1, .df] [])) #v[0, 7, 1, 22]
    (.letOp (n := 58) (.pure nonzeroOp) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 5, RegMap.args [(0, 0), (1, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (leaR64Effect (π.pc code 9) 7 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (leaR64Effect (π.pc code 9) 7 (.rip (π.rel32 code 4))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 10) (leaR64Effect (π.pc code 10) 1 (.rip (π.rel32 code 5))) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (leaR64Effect (π.pc code 10) 1 (.rip (π.rel32 code 5))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 11) (subR64R64Effect (π.pc code 11) 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 7] []) (.reg (.gpr 1))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (subR64R64Effect (π.pc code 11) 1 7) (Reg.operands [.gpr 1, .gpr 7] [])) #v[57, 55]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (repStosStepEffect 8 (π.pc code 8) 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 7))) #v[0, 7, 1, 22]
    (.letOp (n := 56) (.out (π.pc code 8) (repStosStepEffect 8 (π.pc code 8) 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 1))) #v[0, 7, 1, 22]
    (.letOp (n := 57) (.exec (π.pc code 8) (ForAllInputs (RepStosStepPre (π.pc code 8) 1)) (repStosStepEffect 8 (π.pc code 8) 2) (Reg.operands [.gpr 0, .gpr 7, .gpr 1, .df] [])) #v[0, 7, 1, 22]
    (.letOp (n := 58) (.pure nonzeroOp) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 3, RegMap.args [(0, 0), (1, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 5) (leaR64Effect (π.pc code 5) 7 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (leaR64Effect (π.pc code 5) 7 (.rip (π.rel32 code 2))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 6) (leaR64Effect (π.pc code 6) 1 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (leaR64Effect (π.pc code 6) 1 (.rip (π.rel32 code 3))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 7) (subR64R64Effect (π.pc code 7) 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 7] []) (.reg (.gpr 1))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (subR64R64Effect (π.pc code 7) 1 7) (Reg.operands [.gpr 1, .gpr 7] [])) #v[57, 55]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 0), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 4) (repStosStepEffect 8 (π.pc code 4) 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 7))) #v[0, 7, 1, 22]
    (.letOp (n := 56) (.out (π.pc code 4) (repStosStepEffect 8 (π.pc code 4) 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 1))) #v[0, 7, 1, 22]
    (.letOp (n := 57) (.exec (π.pc code 4) (ForAllInputs (RepStosStepPre (π.pc code 4) 1)) (repStosStepEffect 8 (π.pc code 4) 2) (Reg.operands [.gpr 0, .gpr 7, .gpr 1, .df] [])) #v[0, 7, 1, 22]
    (.letOp (n := 58) (.pure nonzeroOp) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 1, RegMap.args [(0, 0), (1, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (xorR32R32Effect (π.pc code 0) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (xorR32R32Effect (π.pc code 0) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 1) (leaR64Effect (π.pc code 1) 7 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (leaR64Effect (π.pc code 1) 7 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 2) (leaR64Effect (π.pc code 2) 1 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (leaR64Effect (π.pc code 2) 1 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 3) (subR64R64Effect (π.pc code 3) 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 7] []) (.reg (.gpr 1))) #v[59, 57]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (subR64R64Effect (π.pc code 3) 1 7) (Reg.operands [.gpr 1, .gpr 7] [])) #v[59, 57]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 55), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) (.node (b5 π) .nil .nil)) (.node (b2 π)
    (.node (b4 π) .nil .nil) (.node (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"f_400047", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x400047 : Nat := 0
noncomputable abbrev block_0x40005a : Nat := 1
noncomputable abbrev block_0x40005c : Nat := 2
noncomputable abbrev block_0x40006d : Nat := 3
noncomputable abbrev block_0x40006f : Nat := 4
noncomputable abbrev block_0x400080 : Nat := 5
noncomputable abbrev block_0x400082 : Nat := 6

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 7 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 7 (by kernel_decide)

end ProvableZdr.Gate.Img.Fn.f_400047
