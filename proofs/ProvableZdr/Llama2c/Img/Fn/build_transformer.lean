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
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.build_transformer

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x53, 0x48, 0x89, 0xFB, 0x48, 0x89, 0xF7, 0x48, 0x8D, 0x8B, 0x08, 0x01, 0x00, 0x00, 0x48, 0x89,
    0xDE, 0x48, 0x8D, 0x53, 0x20, 0x4C, 0x8D, 0x8B, 0x18, 0x01, 0x00, 0x00, 0x4C, 0x8D, 0x83, 0x10,
    0x01, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8D, 0xBB, 0x88, 0x00, 0x00, 0x00, 0x48,
    0x89, 0xDE, 0x5B, 0xE9, 0x00, 0x00, 0x00, 0x00]
  instrs := [(0x0, 1), (0x1, 3), (0x4, 3), (0x7, 7), (0xe, 3), (0x11, 4), (0x15, 7), (0x1c, 7),
    (0x23, 5), (0x28, 7), (0x2f, 3), (0x32, 1), (0x33, 5)]
  relocs := [⟨0x24, .plt32, "read_checkpoint", (-4)⟩, ⟨0x34, .plt32, "malloc_run_state", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x7 (.node 0x1c .nil .nil) (.node 0x32 .nil .nil))
    (.node 0x11 (.node 0x28 .nil .nil) .nil)) (.node 0x4 (.node 0xe (.node 0x23 .nil .nil)
    (.node 0x33 .nil .nil)) (.node 0x15 (.node 0x2f .nil .nil) .nil)))
  firsts := (.node 0x0 (.node 0x9 .nil .nil) .nil)

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 3] (.node [2, 2, 3, 0] .nil .nil) .nil)

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fcf9 (.node 0x6dff81ffc0ff3f .nil .nil) .nil)

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (leaR64Effect (π.pc code 9) 7 (.base 3 (.d32 0x88))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (leaR64Effect (π.pc code 9) 7 (.base 3 (.d32 0x88))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 10) (movR64R64Effect (π.pc code 10) 6 3) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (movR64R64Effect (π.pc code 10) 6 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 11) (popR64Effect (π.pc code 11) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 60) (.out (π.pc code 11) (popR64Effect (π.pc code 11) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 11) (ForAllInputs (DataPopPre (π.pc code 11))) (popR64Effect (π.pc code 11) 1 3) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.fn "malloc_run_state", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 59), (4, 60), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 7 6) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6] []) (.reg (.gpr 7))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 7 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 61) (.out (π.pc code 3) (leaR64Effect (π.pc code 3) 1 (.base 3 (.d32 0x108))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (leaR64Effect (π.pc code 3) 1 (.base 3 (.d32 0x108))) (Reg.operands [.gpr 3] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 6 3) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[57]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 6 3) (Reg.operands [.gpr 3] [])) #v[57]
    (.letOp (n := 65) (.out (π.pc code 5) (leaR64Effect (π.pc code 5) 2 (.base 3 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (leaR64Effect (π.pc code 5) 2 (.base 3 (.d8 0x20))) (Reg.operands [.gpr 3] [])) #v[57]
    (.letOp (n := 67) (.out (π.pc code 6) (leaR64Effect (π.pc code 6) 9 (.base 3 (.d32 0x118))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 3] []) (.reg (.gpr 9))) #v[57]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (leaR64Effect (π.pc code 6) 9 (.base 3 (.d32 0x118))) (Reg.operands [.gpr 3] [])) #v[57]
    (.letOp (n := 69) (.out (π.pc code 7) (leaR64Effect (π.pc code 7) 8 (.base 3 (.d32 0x110))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 3] []) (.reg (.gpr 8))) #v[57]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (leaR64Effect (π.pc code 7) 8 (.base 3 (.d32 0x110))) (Reg.operands [.gpr 3] [])) #v[57]
    (.letOp (n := 71) (.out (π.pc code 8) (callEffect (fun _ => (π.sym "read_checkpoint")) (π.pc code 9)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 72) (.exec (π.pc code 8) (ForAllInputs (DataPushPre (π.pc code 8))) (callEffect (fun _ => (π.sym "read_checkpoint")) (π.pc code 9)) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 73) (.const ⟨64, π.pc code 9⟩) #v[]
    (.terminate (.call ⟨.fn "read_checkpoint", RegMap.args [(0, 0), (1, 61), (2, 65), (3, 57), (4, 71), (5, 5), (6, 63), (7, 59), (8, 69), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 73) }))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) .nil .nil) .nil)

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"build_transformer", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x4021a0 : Nat := 0
noncomputable abbrev block_0x4021c8 : Nat := 1

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 2 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 2 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.build_transformer
