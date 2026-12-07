/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__do_global_dtors_aux

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0xF3, 0x0F, 0x1E, 0xFA, 0x80, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x00, 0x75, 0x2B, 0x55, 0x48, 0x83,
    0x3D, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xE5, 0x74, 0x0C, 0x48, 0x8B, 0x3D, 0x00, 0x00,
    0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00,
    0x00, 0x00, 0x01, 0x5D, 0xC3, 0x0F, 0x1F, 0x00, 0xC3]
  instrs := [(0x0, 4), (0x4, 7), (0xb, 2), (0xd, 1), (0xe, 8), (0x16, 3), (0x19, 2), (0x1b, 7),
    (0x22, 5), (0x27, 5), (0x2c, 7), (0x33, 1), (0x34, 1), (0x38, 1)]
  relocs := [⟨0x6, .pc32, "__bss_start", (-5)⟩, ⟨0x11, .pc32, ".got", (-5)⟩,
    ⟨0x1e, .pc32, "__dso_handle", (-4)⟩, ⟨0x23, .plt32, "fn_0", (-4)⟩,
    ⟨0x28, .plt32, "deregister_tm_clones", (-4)⟩, ⟨0x2e, .pc32, "__bss_start", (-5)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x4 (.node 0xd (.node 0x1b .nil .nil) (.node 0x33 .nil .nil))
    (.node 0x16 (.node 0x27 .nil .nil) (.node 0x38 .nil .nil))) (.node 0xb (.node 0xe
    (.node 0x22 .nil .nil) (.node 0x34 .nil .nil)) (.node 0x19 (.node 0x2c .nil .nil) .nil)))
  firsts := (.node 0x0 (.node 0x3 (.node 0x9 .nil .nil) (.node 0xd .nil .nil)) (.node 0x7
    (.node 0xa .nil .nil) .nil))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [1, 2, 1] (.node [2, 2, 2, 1] (.node [3] .nil .nil) (.node [3] .nil .nil)) (.node [2, 3]
    (.node [1, 3, 3] .nil .nil) .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff .nil .nil)
    (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x6c00807fc0f37f
    (.node 0x6dff81ffc0ffdf .nil .nil) .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 13) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 13) (ForAllInputs (DataRetPre (π.pc code 13))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 10) (ForAllInputs (DataStorePre (π.pc code 10) (fun s => AddrMode.addr (.rip (π.rel32 code 5)) s ((π.pc code 10) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 10) (.rip (π.rel32 code 5)) 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 56) (.out (π.pc code 11) (popR64Effect (π.pc code 11) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[4]
    (.letOp (n := 57) (.out (π.pc code 11) (popR64Effect (π.pc code 11) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 11) (ForAllInputs (DataPopPre (π.pc code 11))) (popR64Effect (π.pc code 11) 1 5) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 12) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[57]
    (.letOp (n := 60) (.out (π.pc code 12) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 12) (ForAllInputs (DataRetPre (π.pc code 12))) (retEffect) (Reg.operands [.gpr 4] [])) #v[57]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 60), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62) (some ⟨59, by decide⟩)))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (callEffect (fun _ => (π.sym "deregister_tm_clones")) (π.pc code 10)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 9) (ForAllInputs (DataPushPre (π.pc code 9))) (callEffect (fun _ => (π.sym "deregister_tm_clones")) (π.pc code 10)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 10⟩) #v[]
    (.terminate (.call ⟨.fn "deregister_tm_clones", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 4, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 7) (movR64M64Effect (π.pc code 7) 7 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 7) (ForAllInputs (DataLoadPre (π.pc code 7) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 7) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 7) 7 (.rip (π.rel32 code 2))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 8) (callEffect (fun _ => (π.sym "fn_0")) (π.pc code 9)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 8) (ForAllInputs (DataPushPre (π.pc code 8))) (callEffect (fun _ => (π.sym "fn_0")) (π.pc code 9)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 9⟩) #v[]
    (.terminate (.call ⟨.fn "fn_0", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[4, 5]
    (.letOp (n := 56) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[4, 5]
    (.letOp (n := 57) (.out (π.pc code 4) (cmpMImm8Effect (π.pc code 4) 8 64 (.rip (π.rel32 code 1)) 0x0) (EffectPart.reads (.flag .ZF) [] []) (.flag .ZF)) #v[]
    (.letOp (n := 58) (.exec (π.pc code 4) (ForAllInputs (DataLoadPre (π.pc code 4) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 4) + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect (π.pc code 4) 8 64 (.rip (π.rel32 code 1)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 5) (movR64R64Effect (π.pc code 5) 5 4) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR64R64Effect (π.pc code 5) 5 4) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 61) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 61) ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 0) (ForAllInputs (fun s => s.RIP = (π.pc code 0))) (fun _ => nopEffect (π.pc code 0) 4) (Reg.operands [] [])) #v[]
    (.letOp (n := 56) (.out (π.pc code 1) (cmpM8Imm8Effect (π.pc code 1) 7 (.rip (π.rel32 code 0)) 0x0) (EffectPart.reads (.flag .ZF) [] []) (.flag .ZF)) #v[]
    (.letOp (n := 57) (.exec (π.pc code 1) (ForAllInputs (DataLoadPre (π.pc code 1) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 1) + BitVec.ofNat 64 7)) 1)) (cmpM8Imm8Effect (π.pc code 1) 7 (.rip (π.rel32 code 0)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.pure (condOp 5)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) (.node (b5 π) .nil .nil)) (.node (b2 π)
    (.node (b4 π) .nil .nil) .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__do_global_dtors_aux", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x4014d0 : Nat := 0
noncomputable abbrev block_0x4014dd : Nat := 1
noncomputable abbrev block_0x4014eb : Nat := 2
noncomputable abbrev block_0x4014f7 : Nat := 3
noncomputable abbrev block_0x4014fc : Nat := 4
noncomputable abbrev block_0x401508 : Nat := 5

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 6 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 6 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__do_global_dtors_aux
