/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__ofl_add

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x53, 0x48, 0x89, 0xFB, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x10, 0x48, 0x89, 0x53, 0x70,
    0x48, 0x85, 0xD2, 0x74, 0x04, 0x48, 0x89, 0x5A, 0x68, 0x48, 0x89, 0x18, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x48, 0x89, 0xD8, 0x5B, 0xC3]
  instrs := [(0x0, 1), (0x1, 3), (0x4, 5), (0x9, 3), (0xc, 4), (0x10, 3), (0x13, 2), (0x15, 4),
    (0x19, 3), (0x1c, 5), (0x21, 3), (0x24, 1), (0x25, 1)]
  relocs := [⟨0x5, .plt32, "__ofl_lock", (-4)⟩, ⟨0x1d, .plt32, "__ofl_unlock", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x9 (.node 0x15 .nil .nil) (.node 0x24 .nil .nil))
    (.node 0x10 (.node 0x1c .nil .nil) .nil)) (.node 0x4 (.node 0xc (.node 0x19 .nil .nil)
    (.node 0x25 .nil .nil)) (.node 0x13 (.node 0x21 .nil .nil) .nil)))
  firsts := (.node 0x0 (.node 0x3 (.node 0x8 .nil .nil) .nil) (.node 0x7
    (.node 0xa .nil .nil) .nil))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 3] (.node [2, 1, 2, 1] (.node [1, 3] .nil .nil) .nil) (.node [1]
    (.node [2, 3, 3] .nil .nil) .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc0ffff .nil .nil) .nil)
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fffe .nil .nil) .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (movR64R64Effect (π.pc code 10) 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (movR64R64Effect (π.pc code 10) 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 11) (popR64Effect (π.pc code 11) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 58) (.out (π.pc code 11) (popR64Effect (π.pc code 11) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 11) (ForAllInputs (DataPopPre (π.pc code 11))) (popR64Effect (π.pc code 11) 1 3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.out (π.pc code 12) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[58]
    (.letOp (n := 61) (.out (π.pc code 12) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 12) (ForAllInputs (DataRetPre (π.pc code 12))) (retEffect) (Reg.operands [.gpr 4] [])) #v[58]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 57), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63) (some ⟨60, by decide⟩))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 8) (ForAllInputs (DataStorePre (π.pc code 8) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 8) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 8) 3 (.base 0 .none)) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.letOp (n := 56) (.out (π.pc code 9) (callEffect (fun _ => (π.sym "__ofl_unlock")) (π.pc code 10)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 9) (ForAllInputs (DataPushPre (π.pc code 9))) (callEffect (fun _ => (π.sym "__ofl_unlock")) (π.pc code 10)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.const ⟨64, π.pc code 10⟩) #v[]
    (.terminate (.call ⟨.fn "__ofl_unlock", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ { target := .local 4, kept := #v[], arity := rfl, guard := some (Fin.last 58) })))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 7) (ForAllInputs (DataStorePre (π.pc code 7) (fun s => AddrMode.addr (.base 2 (.d8 0x68)) s ((π.pc code 7) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 7) 3 (.base 2 (.d8 0x68))) (Reg.operands [.gpr 3, .gpr 2] [])) #v[3, 2]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 3) (movR64M64Effect (π.pc code 3) 2 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 3) (ForAllInputs (DataLoadPre (π.pc code 3) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 3) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 3) 2 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 4) (ForAllInputs (DataStorePre (π.pc code 4) (fun s => AddrMode.addr (.base 3 (.d8 0x70)) s ((π.pc code 4) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 4) 2 (.base 3 (.d8 0x70))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 5) (testR64R64Effect (π.pc code 5) 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 59) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (testR64R64Effect (π.pc code 5) 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[55, 55]
    (.letOp (n := 60) (.pure (condOp 4)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 2) (callEffect (fun _ => (π.sym "__ofl_lock")) (π.pc code 3)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (callEffect (fun _ => (π.sym "__ofl_lock")) (π.pc code 3)) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 61) (.const ⟨64, π.pc code 3⟩) #v[]
    (.terminate (.call ⟨.fn "__ofl_lock", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) .nil) (.node (b2 π) (.node
    (b4 π) .nil .nil) .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__ofl_add", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40f257 : Nat := 0
noncomputable abbrev block_0x40f260 : Nat := 1
noncomputable abbrev block_0x40f26c : Nat := 2
noncomputable abbrev block_0x40f270 : Nat := 3
noncomputable abbrev block_0x40f278 : Nat := 4

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 5 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 5 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__ofl_add
