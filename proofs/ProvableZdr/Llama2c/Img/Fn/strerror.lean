/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Instructions.MovSeg.Triple
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Literal
import X86Proofs.Lift.Seg
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.strerror

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x64, 0x48, 0x8B, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0xB0, 0xA8, 0x00, 0x00, 0x00,
    0xE9, 0x00, 0x00, 0x00, 0x00]
  instrs := [(0x0, 9), (0x9, 7), (0x10, 5)]
  relocs := [⟨0x11, .plt32, "__strerror_l", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x9 .nil .nil) (.node 0x10 .nil .nil))
  firsts := (.node 0x0 .nil .nil)

noncomputable def sig : FnSig := ⟨0x6dff81ffc0f7ff, 0x6dff81ffc0f7ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 0] .nil .nil)

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0f7be .nil .nil)

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movR64SegM64Effect (π.pc code 0) 9 .fs 0 (.abs none 0 0x0)) (EffectPart.reads (.reg (.gpr 0)) [.fsBase] []) (.reg (.gpr 0))) #v[53]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataLoadPre (π.pc code 0) (fun s => segBase (SegReg.read .fs s) + AddrMode.addr (.abs none 0 0x0) s ((π.pc code 0) + BitVec.ofNat 64 9)) 8)) (movR64SegM64Effect (π.pc code 0) 9 .fs 0 (.abs none 0 0x0)) (Reg.operands [.fsBase] [])) #v[53]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64M64Effect (π.pc code 1) 6 (.base 0 (.d32 0xa8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataLoadPre (π.pc code 1) (fun s => AddrMode.addr (.base 0 (.d32 0xa8)) s ((π.pc code 1) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1) 6 (.base 0 (.d32 0xa8))) (Reg.operands [.gpr 0] [])) #v[55]
    (.terminate (.br ⟨.fn "__strerror_l", RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) .nil .nil)

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"strerror", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40cb0b : Nat := 0

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 1 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 1 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.strerror
