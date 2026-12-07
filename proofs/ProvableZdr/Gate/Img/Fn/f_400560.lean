/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Gate.Img.Fn.f_400560

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x56, 0x53, 0x50, 0x48, 0x89, 0xFB, 0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xBA, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0xDF, 0x48, 0xC7, 0xC6, 0x4E, 0x71, 0x40, 0x00, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xF8, 0xFC, 0x74, 0xE6, 0x48, 0x83, 0xF8, 0x01, 0x75, 0x4C,
    0xC6, 0x44, 0x24, 0x07, 0x00, 0x4C, 0x8D, 0x74, 0x24, 0x07, 0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00,
    0xBA, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0xDF, 0x4C, 0x89, 0xF6, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x83, 0xF8, 0xFC, 0x74, 0xEA, 0x48, 0x89, 0xC1, 0xB0, 0x01, 0x48, 0x83, 0xF9, 0x01, 0x75,
    0x13, 0x80, 0x7C, 0x24, 0x07, 0xB7, 0x75, 0x0C, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x48, 0xC1, 0xE8, 0x3F, 0x48, 0x83, 0xC4, 0x08, 0x5B, 0x41, 0x5E, 0xC3, 0xB0, 0x01, 0x48, 0x83,
    0xC4, 0x08, 0x5B, 0x41, 0x5E, 0xC3]
  instrs := [(0x0, 2), (0x2, 1), (0x3, 1), (0x4, 3), (0x7, 9), (0x10, 5), (0x15, 3), (0x18, 7),
    (0x1f, 5), (0x24, 4), (0x28, 2), (0x2a, 4), (0x2e, 2), (0x30, 5), (0x35, 5), (0x3a, 6),
    (0x40, 5), (0x45, 3), (0x48, 3), (0x4b, 5), (0x50, 4), (0x54, 2), (0x56, 3), (0x59, 2),
    (0x5b, 4), (0x5f, 2), (0x61, 5), (0x66, 2), (0x68, 3), (0x6b, 5), (0x70, 4), (0x74, 4),
    (0x78, 1), (0x79, 2), (0x7b, 1), (0x7c, 2), (0x7e, 4), (0x82, 1), (0x83, 2), (0x85, 1)]
  relocs := [⟨0x20, .plt32, "f_400160", (-4)⟩, ⟨0x4c, .plt32, "f_4000c0", (-4)⟩,
    ⟨0x6c, .plt32, "f_400220", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x4 (.node 0x18 (.node 0x3a (.node 0x74 .nil .nil) .nil)
    (.node 0x59 (.node 0x85 .nil .nil) .nil)) (.node 0x2a (.node 0x4b (.node 0x7c .nil .nil) .nil)
    (.node 0x66 .nil .nil))) (.node 0x10 (.node 0x24 (.node 0x45 (.node 0x79 .nil .nil) .nil)
    (.node 0x5f .nil .nil)) (.node 0x30 (.node 0x54 (.node 0x82 .nil .nil) .nil)
    (.node 0x6b .nil .nil)))) (.node 0x3 (.node 0x7 (.node 0x1f (.node 0x40
    (.node 0x78 .nil .nil) .nil) (.node 0x5b .nil .nil)) (.node 0x2e (.node 0x50
    (.node 0x7e .nil .nil) .nil) (.node 0x68 .nil .nil))) (.node 0x15 (.node 0x28 (.node 0x48
    (.node 0x7b .nil .nil) .nil) (.node 0x61 .nil .nil)) (.node 0x35 (.node 0x56
    (.node 0x83 .nil .nil) .nil) (.node 0x70 .nil .nil)))))
  firsts := (.node 0x0 (.node 0x5 (.node 0xb (.node 0x16 .nil .nil) (.node 0x1f .nil .nil))
    (.node 0x10 (.node 0x1c .nil .nil) .nil)) (.node 0x9 (.node 0xd (.node 0x1a .nil .nil)
    (.node 0x23 .nil .nil)) (.node 0x14 (.node 0x1e .nil .nil) .nil)))

noncomputable def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 1] (.node [2, 2, 2, 3] (.node [2, 1] (.node [2, 2, 2, 1] .nil .nil)
    (.node [2, 3, 3, 3] .nil .nil)) (.node [2, 2, 2, 3] (.node [2, 3] .nil .nil) .nil))
    (.node [2, 1] (.node [1, 2, 1] (.node [2, 1] .nil .nil) (.node [2, 2, 3, 3, 3] .nil .nil))
    (.node [2, 1] (.node [2] .nil .nil) .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f3bb (.node 0x6c00807fc0f33b (.node 0x6c00807fc0bfff
    (.node 0x6c00807fc0fffd .nil .nil) (.node 0x6c00807fc0bff7 .nil .nil)) (.node 0x6c00807fc0f33b
    (.node 0x6c00807fc0f37f .nil .nil) .nil)) (.node 0x6c00807fc0ffff (.node 0x6c00807fc0b33b
    (.node 0x6c00807fc0ffff .nil .nil) (.node 0x6c00807fc0bff7 .nil .nil)) (.node 0x6c00807fc0ffff
    (.node 0x6c00807fc0bff7 .nil .nil) .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 35) (movR8Imm8Effect (π.pc code 35) 2 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (movR8Imm8Effect (π.pc code 35) 2 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 36) (addR64Imm8Effect (π.pc code 36) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (addR64Imm8Effect (π.pc code 36) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 37) (popR64Effect (π.pc code 37) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[57]
    (.letOp (n := 60) (.out (π.pc code 37) (popR64Effect (π.pc code 37) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 37) (ForAllInputs (DataPopPre (π.pc code 37))) (popR64Effect (π.pc code 37) 1 3) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 62) (.out (π.pc code 38) (popR64Effect (π.pc code 38) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 38) (popR64Effect (π.pc code 38) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 38) (ForAllInputs (DataPopPre (π.pc code 38))) (popR64Effect (π.pc code 38) 2 14) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 39) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[63]
    (.letOp (n := 66) (.out (π.pc code 39) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 39) (ForAllInputs (DataRetPre (π.pc code 39))) (retEffect) (Reg.operands [.gpr 4] [])) #v[63]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 59), (4, 66), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 62), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 68) (some ⟨65, by decide⟩)))))))))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (addR64Imm8Effect (π.pc code 31) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (addR64Imm8Effect (π.pc code 31) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 32) (popR64Effect (π.pc code 32) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 32) (popR64Effect (π.pc code 32) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 32) (ForAllInputs (DataPopPre (π.pc code 32))) (popR64Effect (π.pc code 32) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 33) (popR64Effect (π.pc code 33) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 33) (popR64Effect (π.pc code 33) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 33) (ForAllInputs (DataPopPre (π.pc code 33))) (popR64Effect (π.pc code 33) 2 14) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 34) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[61]
    (.letOp (n := 64) (.out (π.pc code 34) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 34) (ForAllInputs (DataRetPre (π.pc code 34))) (retEffect) (Reg.operands [.gpr 4] [])) #v[61]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 64), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 60), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66) (some ⟨63, by decide⟩)))))))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 30) (shrR64Effect (π.pc code 30) 4 0 63) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (shrR64Effect (π.pc code 30) 4 0 63) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[0]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 28) (movR64R64Effect (π.pc code 28) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (movR64R64Effect (π.pc code 28) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 29) (callEffect (fun _ => (π.sym "f_400220")) (π.pc code 30)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 29) (ForAllInputs (DataPushPre (π.pc code 29))) (callEffect (fun _ => (π.sym "f_400220")) (π.pc code 30)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 30⟩) #v[]
    (.terminate (.call ⟨.fn "f_400220", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 10, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 26) (cmpM8Imm8Effect (π.pc code 26) 5 (.sib 4 none 0 (.d8 0x7)) 0xb7) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 26) (ForAllInputs (DataLoadPre (π.pc code 26) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x7)) s ((π.pc code 26) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 26) 5 (.sib 4 none 0 (.d8 0x7)) 0xb7) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 22) (movR64R64Effect (π.pc code 22) 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR64R64Effect (π.pc code 22) 1 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 23) (movR8Imm8Effect (π.pc code 23) 2 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (movR8Imm8Effect (π.pc code 23) 2 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 24) (cmpR64Imm8Effect (π.pc code 24) 1 0x1) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (cmpR64Imm8Effect (π.pc code 24) 1 0x1) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 11, RegMap.args [(0, 57), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 8, RegMap.args [(0, 57), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (cmpR64Imm8Effect (π.pc code 20) 0 0xfc) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (cmpR64Imm8Effect (π.pc code 20) 0 0xfc) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 16) (movR32Imm32Effect (π.pc code 16) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (movR32Imm32Effect (π.pc code 16) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 17) (movR64R64Effect (π.pc code 17) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (movR64R64Effect (π.pc code 17) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 18) (movR64R64Effect (π.pc code 18) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (movR64R64Effect (π.pc code 18) 6 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 61) (.out (π.pc code 19) (callEffect (fun _ => (π.sym "f_4000c0")) (π.pc code 20)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 19) (ForAllInputs (DataPushPre (π.pc code 19))) (callEffect (fun _ => (π.sym "f_4000c0")) (π.pc code 20)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 20⟩) #v[]
    (.terminate (.call ⟨.fn "f_4000c0", RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 61), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 13) (ForAllInputs (DataStorePre (π.pc code 13) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x7)) s ((π.pc code 13) + BitVec.ofNat 64 5)) 1)) (movM8Imm8Effect (π.pc code 13) (.sib 4 none 0 (.d8 0x7)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.out (π.pc code 14) (leaR64Effect (π.pc code 14) 14 (.sib 4 none 0 (.d8 0x7))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (leaR64Effect (π.pc code 14) 14 (.sib 4 none 0 (.d8 0x7))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (fun _ => nopEffect (π.pc code 15) 6) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 56), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (cmpR64Imm8Effect (π.pc code 11) 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (cmpR64Imm8Effect (π.pc code 11) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (cmpR64Imm8Effect (π.pc code 9) 0 0xfc) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (cmpR64Imm8Effect (π.pc code 9) 0 0xfc) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 5) (movR32Imm32Effect (π.pc code 5) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR32Imm32Effect (π.pc code 5) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 7) (movR64Imm32Effect (π.pc code 7) 6 0x40714e) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR64Imm32Effect (π.pc code 7) 6 0x40714e) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 8) (callEffect (fun _ => (π.sym "f_400160")) (π.pc code 9)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 8) (ForAllInputs (DataPushPre (π.pc code 8))) (callEffect (fun _ => (π.sym "f_400160")) (π.pc code 9)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 9⟩) #v[]
    (.terminate (.call ⟨.fn "f_400160", RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 61), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[4, 14]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[4, 14]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 1 0) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 0] []) (.reg (.gpr 4))) #v[57, 0]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 1 0) (Reg.operands [.gpr 4, .gpr 0] [])) #v[57, 0]
    (.letOp (n := 61) (.out (π.pc code 3) (movR64R64Effect (π.pc code 3) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR64R64Effect (π.pc code 3) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 63) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (fun _ => nopEffect (π.pc code 4) 9) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 0), (1, 1), (3, 61), (4, 59), (5, 5), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) (.node (b11 π) .nil .nil))
    (.node (b5 π) (.node (b9 π) .nil .nil) .nil)) (.node (b2 π) (.node (b4 π) (.node
    (b8 π) .nil .nil) (.node (b12 π) .nil .nil)) (.node (b6 π) (.node (b10 π) .nil .nil) .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"f_400560", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x400560 : Nat := 0
noncomputable abbrev block_0x400570 : Nat := 1
noncomputable abbrev block_0x400584 : Nat := 2
noncomputable abbrev block_0x40058a : Nat := 3
noncomputable abbrev block_0x400590 : Nat := 4
noncomputable abbrev block_0x4005a0 : Nat := 5
noncomputable abbrev block_0x4005b0 : Nat := 6
noncomputable abbrev block_0x4005b6 : Nat := 7
noncomputable abbrev block_0x4005c1 : Nat := 8
noncomputable abbrev block_0x4005c8 : Nat := 9
noncomputable abbrev block_0x4005d0 : Nat := 10
noncomputable abbrev block_0x4005d4 : Nat := 11
noncomputable abbrev block_0x4005dc : Nat := 12

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 13 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 13 (by kernel_decide)

end ProvableZdr.Gate.Img.Fn.f_400560
