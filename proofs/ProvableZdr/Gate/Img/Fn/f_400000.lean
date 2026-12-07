/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Gate.Img.Fn.f_400000

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x48, 0x89, 0xE7, 0x48, 0x8D, 0x25, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xE9,
    0x00, 0x00, 0x00, 0x00]
  instrs := [(0x0, 3), (0x3, 7), (0xa, 5), (0xf, 5)]
  relocs := [⟨0x6, .pc32, "*ABS*", 4505596⟩, ⟨0xb, .plt32, "f_400980", (-4)⟩,
    ⟨0x10, .plt32, "f_400083", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x3 (.node 0xf .nil .nil) .nil) (.node 0xa .nil .nil))
  firsts := (.node 0x0 (.node 0x3 .nil .nil) .nil)

noncomputable def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 3] (.node [0] .nil .nil) .nil)

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f37f (.node 0x6c00807fc0ffff .nil .nil) .nil)

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b1 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.fn "f_400083", RegMap.args (entryMap (live 1)) 55⟩)

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movR64R64Effect (π.pc code 0) 7 4) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movR64R64Effect (π.pc code 0) 7 4) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1) (leaR64Effect (π.pc code 1) 4 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 4)) [] []) (.reg (.gpr 4))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (leaR64Effect (π.pc code 1) 4 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 2) (callEffect (fun _ => (π.sym "f_400980")) (π.pc code 3)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (callEffect (fun _ => (π.sym "f_400980")) (π.pc code 3)) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 61) (.const ⟨64, π.pc code 3⟩) #v[]
    (.terminate (.call ⟨.fn "f_400980", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) .nil .nil) .nil)

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"f_400000", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x400000 : Nat := 0
noncomputable abbrev block_0x40000f : Nat := 1

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 2 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 2 (by kernel_decide)

end ProvableZdr.Gate.Img.Fn.f_400000
