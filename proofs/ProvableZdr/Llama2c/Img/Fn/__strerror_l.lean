/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__strerror_l

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x48, 0x8D, 0x05, 0x00, 0x00, 0x00, 0x00, 0x81, 0xFF, 0x83, 0x00, 0x00, 0x00, 0x77, 0x11, 0x48,
    0x63, 0xFF, 0x48, 0x8D, 0x15, 0x00, 0x00, 0x00, 0x00, 0x0F, 0xB7, 0x14, 0x7A, 0x48, 0x01, 0xD0,
    0x48, 0x8B, 0x76, 0x28, 0x48, 0x89, 0xC7, 0xE9, 0x00, 0x00, 0x00, 0x00]
  instrs := [(0x0, 7), (0x7, 6), (0xd, 2), (0xf, 3), (0x12, 7), (0x19, 4), (0x1d, 3), (0x20, 4),
    (0x24, 3), (0x27, 5)]
  relocs := [⟨0x3, .pc32, "errmsgstr", (-4)⟩, ⟨0x15, .pc32, "errmsgidx", (-4)⟩,
    ⟨0x28, .plt32, "__lctrans", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x7 (.node 0xf (.node 0x20 .nil .nil) .nil) (.node 0x19
    (.node 0x27 .nil .nil) .nil)) (.node 0xd (.node 0x12 (.node 0x24 .nil .nil) .nil)
    (.node 0x1d .nil .nil)))
  firsts := (.node 0x0 (.node 0x3 .nil .nil) (.node 0x7 .nil .nil))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0f7ff, 0x6dff81ffc0f7ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 3, 1] (.node [2, 2, 2, 2] .nil .nil) (.node [2, 2, 0] .nil .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0f7fe (.node 0x6dff81ffc0f7fb .nil .nil) (.node 0x6dff81ffc0f77f .nil .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 7) (movR64M64Effect (π.pc code 7) 6 (.base 6 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 7) (ForAllInputs (DataLoadPre (π.pc code 7) (fun s => AddrMode.addr (.base 6 (.d8 0x28)) s ((π.pc code 7) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 7) 6 (.base 6 (.d8 0x28))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 8) (movR64R64Effect (π.pc code 8) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR64R64Effect (π.pc code 8) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.fn "__lctrans", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 3) (movsxdR64R32Effect (π.pc code 3) 3 7 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movsxdR64R32Effect (π.pc code 3) 3 7 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 4) (leaR64Effect (π.pc code 4) 2 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (leaR64Effect (π.pc code 4) 2 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 5) (movzxR32M16Effect (π.pc code 5) 4 2 (.sib 2 (some 7) 1 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 7] []) (.reg (.gpr 2))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 5) (ForAllInputs (DataLoadPre (π.pc code 5) (fun s => AddrMode.addr (.sib 2 (some 7) 1 .none) s ((π.pc code 5) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 5) 4 2 (.sib 2 (some 7) 1 .none)) (Reg.operands [.gpr 2, .gpr 7] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 6) (addR64R64Effect (π.pc code 6) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[0, 59]
    (.letOp (n := 62) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (addR64R64Effect (π.pc code 6) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 59]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 61), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (leaR64Effect (π.pc code 0) 0 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (leaR64Effect (π.pc code 0) 0 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 1) (cmpR32Imm32Effect (π.pc code 1) 6 7 0x83) (EffectPart.reads (.flag .CF) [.gpr 7] []) (.flag .CF)) #v[7]
    (.letOp (n := 58) (.out (π.pc code 1) (cmpR32Imm32Effect (π.pc code 1) 6 7 0x83) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 59) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (cmpR32Imm32Effect (π.pc code 1) 6 7 0x83) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 2, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 1, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) .nil .nil) (.node (b2 π) .nil .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__strerror_l", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40cadf : Nat := 0
noncomputable abbrev block_0x40caee : Nat := 1
noncomputable abbrev block_0x40caff : Nat := 2

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 3 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 3 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__strerror_l
