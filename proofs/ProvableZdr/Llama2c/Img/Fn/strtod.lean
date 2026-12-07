/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import LinuxUserProofs.Lift.X87
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movsd
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.strtod

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x48, 0x83, 0xEC, 0x18, 0xBA, 0x01, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xDD, 0x5C,
    0x24, 0x08, 0xF2, 0x0F, 0x10, 0x44, 0x24, 0x08, 0x48, 0x83, 0xC4, 0x18, 0xC3]
  instrs := [(0x0, 4), (0x4, 5), (0x9, 5), (0xe, 4), (0x12, 6), (0x18, 4), (0x1c, 1)]
  relocs := [⟨0xa, .plt32, "strtox", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x4 (.node 0xe .nil .nil) (.node 0x18 .nil .nil)) (.node 0x9
    (.node 0x12 .nil .nil) (.node 0x1c .nil .nil)))
  firsts := (.node 0x0 (.node 0x3 .nil .nil) .nil)

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 3] (.node [3, 2, 2, 3] .nil .nil) .nil)

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffb (.node 0x6dff81ff40ffff .nil .nil) .nil)

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 3) (fstp64Effect (π.pc code 3) 4 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.ftw)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.ftw))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 56) (.out (π.pc code 3) (fstp64Effect (π.pc code 3) 4 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.fsw)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fsw))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 57) (.exec (π.pc code 3) (X87Guard true (ForAllInputs (DataStorePre (π.pc code 3) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 3) + BitVec.ofNat 64 4)) 8))) (fstp64Effect (π.pc code 3) 4 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] [])) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 58) (.out (π.pc code 4) (movsdXmmM64Effect (π.pc code 4) 6 0 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 4] []) (.reg (.xmm 0))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 4) (ForAllInputs (DataLoadPre (π.pc code 4) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 4) + BitVec.ofNat 64 6)) 8)) (movsdXmmM64Effect (π.pc code 4) 6 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.out (π.pc code 5) (addR64Imm8Effect (π.pc code 5) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (addR64Imm8Effect (π.pc code 5) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 62) (.out (π.pc code 6) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[60]
    (.letOp (n := 63) (.out (π.pc code 6) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 6) (ForAllInputs (DataRetPre (π.pc code 6))) (retEffect) (Reg.operands [.gpr 4] [])) #v[60]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 56), (50, 55), (51, 51), (53, 53), (54, 54)] 65) (some ⟨62, by decide⟩))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (subR64Imm8Effect (π.pc code 0) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (subR64Imm8Effect (π.pc code 0) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1) (movR32Imm32Effect (π.pc code 1) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR32Imm32Effect (π.pc code 1) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 2) (callEffect (fun _ => (π.sym "strtox")) (π.pc code 3)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (callEffect (fun _ => (π.sym "strtox")) (π.pc code 3)) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 61) (.const ⟨64, π.pc code 3⟩) #v[]
    (.terminate (.call ⟨.fn "strtox", RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) .nil .nil) .nil)

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"strtod", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40c126 : Nat := 0
noncomputable abbrev block_0x40c134 : Nat := 1

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 2 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 2 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.strtod
