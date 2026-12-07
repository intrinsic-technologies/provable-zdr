/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__stdio_exit

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x53, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x18, 0xEB, 0x0C, 0x48, 0x89, 0xDF, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x48, 0x8B, 0x5B, 0x70, 0x48, 0x85, 0xDB, 0x75, 0xEF, 0x48, 0x8B, 0x3D, 0x00,
    0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x3D, 0x00, 0x00, 0x00, 0x00, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x5B, 0xE9, 0x00, 0x00, 0x00,
    0x00]
  instrs := [(0x0, 1), (0x1, 5), (0x6, 3), (0x9, 2), (0xb, 3), (0xe, 5), (0x13, 4), (0x17, 3),
    (0x1a, 2), (0x1c, 7), (0x23, 5), (0x28, 7), (0x2f, 5), (0x34, 7), (0x3b, 1), (0x3c, 5)]
  relocs := [⟨0x2, .plt32, "__ofl_lock", (-4)⟩, ⟨0xf, .plt32, "close_file", (-4)⟩,
    ⟨0x1f, .pc32, "__stdin_used", (-4)⟩, ⟨0x24, .plt32, "close_file", (-4)⟩,
    ⟨0x2b, .pc32, "__stdout_used", (-4)⟩, ⟨0x30, .plt32, "close_file", (-4)⟩,
    ⟨0x37, .pc32, "__stderr_used", (-4)⟩, ⟨0x3d, .plt32, "close_file", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x9 (.node 0x17 (.node 0x3c .nil .nil) .nil)
    (.node 0x28 .nil .nil)) (.node 0xe (.node 0x1c .nil .nil) (.node 0x34 .nil .nil))) (.node 0x6
    (.node 0xb (.node 0x1a .nil .nil) (.node 0x2f .nil .nil)) (.node 0x13 (.node 0x23 .nil .nil)
    (.node 0x3b .nil .nil))))
  firsts := (.node 0x0 (.node 0x2 (.node 0x6 (.node 0xd .nil .nil) .nil) (.node 0x9 .nil .nil))
    (.node 0x4 (.node 0x7 .nil .nil) (.node 0xb .nil .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 3] (.node [2, 0] (.node [2] (.node [2, 3, 0] .nil .nil) .nil)
    (.node [2, 3] .nil .nil)) (.node [2, 3] (.node [2, 1] .nil .nil) (.node [2, 3] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff77 (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0ff77 .nil .nil) .nil) (.node 0x6dff81ffc0ff7f .nil .nil))
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7f .nil .nil) (.node 0x6dff81ffc0ff7f .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (movR64M64Effect (π.pc code 13) 7 (.rip (π.rel32 code 6))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 13) (ForAllInputs (DataLoadPre (π.pc code 13) (fun s => AddrMode.addr (.rip (π.rel32 code 6)) s ((π.pc code 13) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 13) 7 (.rip (π.rel32 code 6))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 14) (popR64Effect (π.pc code 14) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 58) (.out (π.pc code 14) (popR64Effect (π.pc code 14) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 14) (ForAllInputs (DataPopPre (π.pc code 14))) (popR64Effect (π.pc code 14) 1 3) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.fn "close_file", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (movR64M64Effect (π.pc code 11) 7 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 11) (ForAllInputs (DataLoadPre (π.pc code 11) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 11) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 11) 7 (.rip (π.rel32 code 4))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 12) (callEffect (fun _ => (π.sym "close_file")) (π.pc code 13)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 12) (ForAllInputs (DataPushPre (π.pc code 12))) (callEffect (fun _ => (π.sym "close_file")) (π.pc code 13)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 13⟩) #v[]
    (.terminate (.call ⟨.fn "close_file", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 7, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (movR64M64Effect (π.pc code 9) 7 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 9) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 9) 7 (.rip (π.rel32 code 2))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 10) (callEffect (fun _ => (π.sym "close_file")) (π.pc code 11)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 10) (ForAllInputs (DataPushPre (π.pc code 10))) (callEffect (fun _ => (π.sym "close_file")) (π.pc code 11)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 11⟩) #v[]
    (.terminate (.call ⟨.fn "close_file", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 7) (testR64R64Effect (π.pc code 7) 3 3) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 3] []) (.flag .ZF)) #v[3, 3]
    (.letOp (n := 56) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (testR64R64Effect (π.pc code 7) 3 3) (Reg.operands [.gpr 3, .gpr 3] [])) #v[3, 3]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 6) (movR64M64Effect (π.pc code 6) 3 (.base 3 (.d8 0x70))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 6) (ForAllInputs (DataLoadPre (π.pc code 6) (fun s => AddrMode.addr (.base 3 (.d8 0x70)) s ((π.pc code 6) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 6) 3 (.base 3 (.d8 0x70))) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 5) (callEffect (fun _ => (π.sym "close_file")) (π.pc code 6)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (callEffect (fun _ => (π.sym "close_file")) (π.pc code 6)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 6⟩) #v[]
    (.terminate (.call ⟨.fn "close_file", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 2) (movR64M64Effect (π.pc code 2) 3 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 2) (ForAllInputs (DataLoadPre (π.pc code 2) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 2) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 2) 3 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 57) (.out (π.pc code 1) (callEffect (fun _ => (π.sym "__ofl_lock")) (π.pc code 2)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (callEffect (fun _ => (π.sym "__ofl_lock")) (π.pc code 2)) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 59) (.const ⟨64, π.pc code 2⟩) #v[]
    (.terminate (.call ⟨.fn "__ofl_lock", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node
    (b5 π) .nil .nil)) (.node (b2 π) (.node (b4 π) .nil .nil) (.node (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__stdio_exit", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x411b16 : Nat := 0
noncomputable abbrev block_0x411b1c : Nat := 1
noncomputable abbrev block_0x411b21 : Nat := 2
noncomputable abbrev block_0x411b29 : Nat := 3
noncomputable abbrev block_0x411b2d : Nat := 4
noncomputable abbrev block_0x411b32 : Nat := 5
noncomputable abbrev block_0x411b3e : Nat := 6
noncomputable abbrev block_0x411b4a : Nat := 7

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 8 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 8 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__stdio_exit
