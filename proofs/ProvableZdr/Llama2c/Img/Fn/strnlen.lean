/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.strnlen

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x55, 0x48, 0x89, 0xF2, 0x48, 0x89, 0xFD, 0x53, 0x48, 0x89, 0xF3, 0x31, 0xF6, 0x48, 0x83, 0xEC,
    0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xC2, 0x48, 0x29, 0xEA, 0x48, 0x85, 0xC0, 0x48,
    0x89, 0xD8, 0x48, 0x0F, 0x45, 0xC2, 0x48, 0x83, 0xC4, 0x08, 0x5B, 0x5D, 0xC3]
  instrs := [(0x0, 1), (0x1, 3), (0x4, 3), (0x7, 1), (0x8, 3), (0xb, 2), (0xd, 4), (0x11, 5),
    (0x16, 3), (0x19, 3), (0x1c, 3), (0x1f, 3), (0x22, 4), (0x26, 4), (0x2a, 1), (0x2b, 1),
    (0x2c, 1)]
  relocs := [⟨0x12, .plt32, "memchr", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x7 (.node 0x11 (.node 0x2b .nil .nil) .nil)
    (.node 0x1f .nil .nil)) (.node 0xb (.node 0x19 .nil .nil) (.node 0x26 .nil .nil))) (.node 0x4
    (.node 0x8 (.node 0x16 (.node 0x2c .nil .nil) .nil) (.node 0x22 .nil .nil)) (.node 0xd
    (.node 0x1c .nil .nil) (.node 0x2a .nil .nil))))
  firsts := (.node 0x0 (.node 0x8 .nil .nil) .nil)

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 3] (.node [2, 2, 2, 2, 2, 2, 3, 3, 3] .nil .nil) .nil)

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc0f3fb .nil .nil) .nil)

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (movR64R64Effect (π.pc code 8) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR64R64Effect (π.pc code 8) 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 9) (subR64R64Effect (π.pc code 9) 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 5] []) (.reg (.gpr 2))) #v[55, 5]
    (.letOp (n := 58) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (subR64R64Effect (π.pc code 9) 2 5) (Reg.operands [.gpr 2, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 59) (.out (π.pc code 10) (testR64R64Effect (π.pc code 10) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 60) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (testR64R64Effect (π.pc code 10) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 61) (.out (π.pc code 11) (movR64R64Effect (π.pc code 11) 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR64R64Effect (π.pc code 11) 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 63) (.out (π.pc code 12) (atFlags (condHolds 5) (cmovR64R64Effect (π.pc code 12) 4 0 2)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 0))) #v[61, 57, 59]
    (.letOp (n := 64) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (atFlags (condHolds 5) (cmovR64R64Effect (π.pc code 12) 4 0 2)) (Reg.operands [.gpr 0, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[61, 57, 59]
    (.letOp (n := 65) (.out (π.pc code 13) (addR64Imm8Effect (π.pc code 13) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (addR64Imm8Effect (π.pc code 13) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.out (π.pc code 14) (popR64Effect (π.pc code 14) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[65]
    (.letOp (n := 68) (.out (π.pc code 14) (popR64Effect (π.pc code 14) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[65]
    (.letOp (n := 69) (.exec (π.pc code 14) (ForAllInputs (DataPopPre (π.pc code 14))) (popR64Effect (π.pc code 14) 1 3) (Reg.operands [.gpr 4] [])) #v[65]
    (.letOp (n := 70) (.out (π.pc code 15) (popR64Effect (π.pc code 15) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[68]
    (.letOp (n := 71) (.out (π.pc code 15) (popR64Effect (π.pc code 15) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[68]
    (.letOp (n := 72) (.exec (π.pc code 15) (ForAllInputs (DataPopPre (π.pc code 15))) (popR64Effect (π.pc code 15) 1 5) (Reg.operands [.gpr 4] [])) #v[68]
    (.letOp (n := 73) (.out (π.pc code 16) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[71]
    (.letOp (n := 74) (.out (π.pc code 16) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[71]
    (.letOp (n := 75) (.exec (π.pc code 16) (ForAllInputs (DataRetPre (π.pc code 16))) (retEffect) (Reg.operands [.gpr 4] [])) #v[71]
    (.terminate (.ret (RegMap.args [(0, 63), (1, 1), (2, 57), (3, 67), (4, 74), (5, 70), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76) (some ⟨73, by decide⟩)))))))))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[4, 5]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[4, 5]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 2 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 5 7) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7] []) (.reg (.gpr 5))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 5 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[55, 3]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 3 6) (EffectPart.reads (.reg (.gpr 3)) [.gpr 6] []) (.reg (.gpr 3))) #v[6]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 3 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 65) (.out (π.pc code 5) (xorR32R32Effect (π.pc code 5) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (xorR32R32Effect (π.pc code 5) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.out (π.pc code 6) (subR64Imm8Effect (π.pc code 6) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (subR64Imm8Effect (π.pc code 6) 4 0x8) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 69) (.out (π.pc code 7) (callEffect (fun _ => (π.sym "memchr")) (π.pc code 8)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (callEffect (fun _ => (π.sym "memchr")) (π.pc code 8)) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 71) (.const ⟨64, π.pc code 8⟩) #v[]
    (.terminate (.call ⟨.fn "memchr", RegMap.args [(0, 0), (1, 1), (2, 57), (3, 63), (4, 69), (5, 59), (6, 65), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 71) }))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) .nil .nil) .nil)

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"strnlen", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40c46d : Nat := 0
noncomputable abbrev block_0x40c483 : Nat := 1

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 2 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 2 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.strnlen
