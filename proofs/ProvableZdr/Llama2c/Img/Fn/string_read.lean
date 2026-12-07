/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.string_read

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x57, 0x49, 0x89, 0xD7, 0x41, 0x56, 0x41, 0x55, 0x49, 0x89, 0xF5, 0x31, 0xF6, 0x41, 0x54,
    0x55, 0x48, 0x89, 0xFD, 0x53, 0x48, 0x8D, 0x9A, 0x00, 0x01, 0x00, 0x00, 0x48, 0x89, 0xDA, 0x48,
    0x83, 0xEC, 0x08, 0x4C, 0x8B, 0xB7, 0x98, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xF7, 0x4D, 0x8D, 0x24,
    0x1E, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xC0, 0x74, 0x09, 0x48, 0x89, 0xC3, 0x49, 0x89,
    0xC4, 0x4C, 0x29, 0xF3, 0x4C, 0x39, 0xFB, 0x4C, 0x89, 0xF6, 0x4C, 0x89, 0xEF, 0x49, 0x0F, 0x47,
    0xDF, 0x49, 0x01, 0xDE, 0x48, 0x89, 0xDA, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x89, 0x75, 0x08,
    0x48, 0x89, 0xD8, 0x4C, 0x89, 0x65, 0x10, 0x4C, 0x89, 0xA5, 0x98, 0x00, 0x00, 0x00, 0x48, 0x83,
    0xC4, 0x08, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F, 0xC3]
  instrs := [(0x0, 2), (0x2, 3), (0x5, 2), (0x7, 2), (0x9, 3), (0xc, 2), (0xe, 2), (0x10, 1),
    (0x11, 3), (0x14, 1), (0x15, 7), (0x1c, 3), (0x1f, 4), (0x23, 7), (0x2a, 3), (0x2d, 4),
    (0x31, 5), (0x36, 3), (0x39, 2), (0x3b, 3), (0x3e, 3), (0x41, 3), (0x44, 3), (0x47, 3),
    (0x4a, 3), (0x4d, 4), (0x51, 3), (0x54, 3), (0x57, 5), (0x5c, 4), (0x60, 3), (0x63, 4),
    (0x67, 7), (0x6e, 4), (0x72, 1), (0x73, 1), (0x74, 2), (0x76, 2), (0x78, 2), (0x7a, 2),
    (0x7c, 1)]
  relocs := [⟨0x32, .plt32, "memchr", (-4)⟩, ⟨0x58, .plt32, "memcpy", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x7 (.node 0x10 (.node 0x2d (.node 0x63 .nil .nil) .nil)
    (.node 0x47 (.node 0x7a .nil .nil) .nil)) (.node 0x1c (.node 0x3b (.node 0x73 .nil .nil) .nil)
    (.node 0x54 .nil .nil))) (.node 0xc (.node 0x14 (.node 0x36 (.node 0x6e .nil .nil) .nil)
    (.node 0x4d .nil .nil)) (.node 0x23 (.node 0x41 (.node 0x76 .nil .nil) .nil)
    (.node 0x5c .nil .nil)))) (.node 0x5 (.node 0x9 (.node 0x11 (.node 0x31
    (.node 0x67 .nil .nil) .nil) (.node 0x4a (.node 0x7c .nil .nil) .nil)) (.node 0x1f (.node 0x3e
    (.node 0x74 .nil .nil) .nil) (.node 0x57 .nil .nil))) (.node 0xe (.node 0x15 (.node 0x39
    (.node 0x72 .nil .nil) .nil) (.node 0x51 .nil .nil)) (.node 0x2a (.node 0x44
    (.node 0x78 .nil .nil) .nil) (.node 0x60 .nil .nil)))))
  firsts := (.node 0x0 (.node 0x9 (.node 0x13 .nil .nil) (.node 0x1d .nil .nil)) (.node 0x11
    (.node 0x16 .nil .nil) .nil))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2] (.node [2, 2, 2, 2, 2, 2, 2, 3] (.node [2, 2, 2] .nil .nil)
    (.node [1, 2, 1, 1, 2, 3, 3, 3, 3, 3, 3, 3] .nil .nil)) (.node [2, 1]
    (.node [3, 2, 2, 2, 2, 2, 3] .nil .nil) .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0afff (.node 0x6dff81ffc0ef33 .nil .nil)
    (.node 0x6dff81ffc05ffe .nil .nil)) (.node 0x6dff81ffc0ff3b
    (.node 0x6dff81ffc0ff3b .nil .nil) .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 29) (ForAllInputs (DataStorePre (π.pc code 29) (fun s => AddrMode.addr (.base 5 (.d8 0x8)) s ((π.pc code 29) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 29) 14 (.base 5 (.d8 0x8))) (Reg.operands [.gpr 14, .gpr 5] [])) #v[14, 5]
    (.letOp (n := 56) (.out (π.pc code 30) (movR64R64Effect (π.pc code 30) 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (movR64R64Effect (π.pc code 30) 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 31) (ForAllInputs (DataStorePre (π.pc code 31) (fun s => AddrMode.addr (.base 5 (.d8 0x10)) s ((π.pc code 31) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 31) 12 (.base 5 (.d8 0x10))) (Reg.operands [.gpr 12, .gpr 5] [])) #v[12, 5]
    (.letOp (n := 59) (.exec (π.pc code 32) (ForAllInputs (DataStorePre (π.pc code 32) (fun s => AddrMode.addr (.base 5 (.d32 0x98)) s ((π.pc code 32) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 32) 12 (.base 5 (.d32 0x98))) (Reg.operands [.gpr 12, .gpr 5] [])) #v[12, 5]
    (.letOp (n := 60) (.out (π.pc code 33) (addR64Imm8Effect (π.pc code 33) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (addR64Imm8Effect (π.pc code 33) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 62) (.out (π.pc code 34) (popR64Effect (π.pc code 34) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 34) (popR64Effect (π.pc code 34) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 34) (ForAllInputs (DataPopPre (π.pc code 34))) (popR64Effect (π.pc code 34) 1 3) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 35) (popR64Effect (π.pc code 35) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[63]
    (.letOp (n := 66) (.out (π.pc code 35) (popR64Effect (π.pc code 35) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 35) (ForAllInputs (DataPopPre (π.pc code 35))) (popR64Effect (π.pc code 35) 1 5) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 68) (.out (π.pc code 36) (popR64Effect (π.pc code 36) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[66]
    (.letOp (n := 69) (.out (π.pc code 36) (popR64Effect (π.pc code 36) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 36) (ForAllInputs (DataPopPre (π.pc code 36))) (popR64Effect (π.pc code 36) 2 12) (Reg.operands [.gpr 4] [])) #v[66]
    (.letOp (n := 71) (.out (π.pc code 37) (popR64Effect (π.pc code 37) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[69]
    (.letOp (n := 72) (.out (π.pc code 37) (popR64Effect (π.pc code 37) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 73) (.exec (π.pc code 37) (ForAllInputs (DataPopPre (π.pc code 37))) (popR64Effect (π.pc code 37) 2 13) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 74) (.out (π.pc code 38) (popR64Effect (π.pc code 38) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[72]
    (.letOp (n := 75) (.out (π.pc code 38) (popR64Effect (π.pc code 38) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[72]
    (.letOp (n := 76) (.exec (π.pc code 38) (ForAllInputs (DataPopPre (π.pc code 38))) (popR64Effect (π.pc code 38) 2 14) (Reg.operands [.gpr 4] [])) #v[72]
    (.letOp (n := 77) (.out (π.pc code 39) (popR64Effect (π.pc code 39) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[75]
    (.letOp (n := 78) (.out (π.pc code 39) (popR64Effect (π.pc code 39) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[75]
    (.letOp (n := 79) (.exec (π.pc code 39) (ForAllInputs (DataPopPre (π.pc code 39))) (popR64Effect (π.pc code 39) 2 15) (Reg.operands [.gpr 4] [])) #v[75]
    (.letOp (n := 80) (.out (π.pc code 40) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[78]
    (.letOp (n := 81) (.out (π.pc code 40) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[78]
    (.letOp (n := 82) (.exec (π.pc code 40) (ForAllInputs (DataRetPre (π.pc code 40))) (retEffect) (Reg.operands [.gpr 4] [])) #v[78]
    (.terminate (.ret (RegMap.args [(0, 56), (1, 1), (2, 2), (3, 62), (4, 81), (5, 65), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 68), (13, 71), (14, 74), (15, 77), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 83) (some ⟨80, by decide⟩))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 22) (cmpR64R64Effect (π.pc code 22) 3 15) (EffectPart.reads (.flag .CF) [.gpr 3, .gpr 15] []) (.flag .CF)) #v[3, 15]
    (.letOp (n := 56) (.out (π.pc code 22) (cmpR64R64Effect (π.pc code 22) 3 15) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 15] []) (.flag .ZF)) #v[3, 15]
    (.letOp (n := 57) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (cmpR64R64Effect (π.pc code 22) 3 15) (Reg.operands [.gpr 3, .gpr 15] [])) #v[3, 15]
    (.letOp (n := 58) (.out (π.pc code 23) (movR64R64Effect (π.pc code 23) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[14]
    (.letOp (n := 59) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (movR64R64Effect (π.pc code 23) 6 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 60) (.out (π.pc code 24) (movR64R64Effect (π.pc code 24) 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 61) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (movR64R64Effect (π.pc code 24) 7 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 62) (.out (π.pc code 25) (atFlags (condHolds 7) (cmovR64R64Effect (π.pc code 25) 4 3 15)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF]) (.reg (.gpr 3))) #v[3, 15, 55, 56]
    (.letOp (n := 63) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (atFlags (condHolds 7) (cmovR64R64Effect (π.pc code 25) 4 3 15)) (Reg.operands [.gpr 3, .gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF])) #v[3, 15, 55, 56]
    (.letOp (n := 64) (.out (π.pc code 26) (addR64R64Effect (π.pc code 26) 14 3) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 3] []) (.reg (.gpr 14))) #v[14, 62]
    (.letOp (n := 65) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (addR64R64Effect (π.pc code 26) 14 3) (Reg.operands [.gpr 14, .gpr 3] [])) #v[14, 62]
    (.letOp (n := 66) (.out (π.pc code 27) (movR64R64Effect (π.pc code 27) 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[62]
    (.letOp (n := 67) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (movR64R64Effect (π.pc code 27) 2 3) (Reg.operands [.gpr 3] [])) #v[62]
    (.letOp (n := 68) (.out (π.pc code 28) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 29)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 69) (.exec (π.pc code 28) (ForAllInputs (DataPushPre (π.pc code 28))) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 29)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 70) (.const ⟨64, π.pc code 29⟩) #v[]
    (.terminate (.call ⟨.fn "memcpy", RegMap.args [(0, 0), (1, 1), (2, 66), (3, 62), (4, 68), (5, 5), (6, 58), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ { target := .local 5, kept := #v[], arity := rfl, guard := some (Fin.last 70) })))))))))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (movR64R64Effect (π.pc code 19) 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR64R64Effect (π.pc code 19) 3 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 20) (movR64R64Effect (π.pc code 20) 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 0] []) (.reg (.gpr 12))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR64R64Effect (π.pc code 20) 12 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 21) (subR64R64Effect (π.pc code 21) 3 14) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 14] []) (.reg (.gpr 3))) #v[55, 14]
    (.letOp (n := 60) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (subR64R64Effect (π.pc code 21) 3 14) (Reg.operands [.gpr 3, .gpr 14] [])) #v[55, 14]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (1, 1), (3, 59), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (testR64R64Effect (π.pc code 17) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (testR64R64Effect (π.pc code 17) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (pushR64Effect (π.pc code 9) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 56) (.exec (π.pc code 9) (ForAllInputs (DataPushPre (π.pc code 9))) (pushR64Effect (π.pc code 9) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 57) (.out (π.pc code 10) (leaR64Effect (π.pc code 10) 3 (.base 2 (.d32 0x100))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 2] []) (.reg (.gpr 3))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (leaR64Effect (π.pc code 10) 3 (.base 2 (.d32 0x100))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 11) (movR64R64Effect (π.pc code 11) 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR64R64Effect (π.pc code 11) 2 3) (Reg.operands [.gpr 3] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 12) (subR64Imm8Effect (π.pc code 12) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (subR64Imm8Effect (π.pc code 12) 4 0x8) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 13) (movR64M64Effect (π.pc code 13) 14 (.base 7 (.d32 0x98))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 7] []) (.reg (.gpr 14))) #v[7]
    (.letOp (n := 64) (.exec (π.pc code 13) (ForAllInputs (DataLoadPre (π.pc code 13) (fun s => AddrMode.addr (.base 7 (.d32 0x98)) s ((π.pc code 13) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 13) 14 (.base 7 (.d32 0x98))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 65) (.out (π.pc code 14) (movR64R64Effect (π.pc code 14) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (movR64R64Effect (π.pc code 14) 7 14) (Reg.operands [.gpr 14] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 15) (leaR64Effect (π.pc code 15) 12 (.sib 14 (some 3) 0 .none)) (EffectPart.reads (.reg (.gpr 12)) [.gpr 14, .gpr 3] []) (.reg (.gpr 12))) #v[63, 57]
    (.letOp (n := 68) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (leaR64Effect (π.pc code 15) 12 (.sib 14 (some 3) 0 .none)) (Reg.operands [.gpr 14, .gpr 3] [])) #v[63, 57]
    (.letOp (n := 69) (.out (π.pc code 16) (callEffect (fun _ => (π.sym "memchr")) (π.pc code 17)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 70) (.exec (π.pc code 16) (ForAllInputs (DataPushPre (π.pc code 16))) (callEffect (fun _ => (π.sym "memchr")) (π.pc code 17)) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 71) (.const ⟨64, π.pc code 17⟩) #v[]
    (.terminate (.call ⟨.fn "memchr", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 57), (4, 69), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 67), (13, 13), (14, 63), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 71) }))))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 15 2) (EffectPart.reads (.reg (.gpr 15)) [.gpr 2] []) (.reg (.gpr 15))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 15 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[59, 13]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[59, 13]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 13 6) (EffectPart.reads (.reg (.gpr 13)) [.gpr 6] []) (.reg (.gpr 13))) #v[6]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 13 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 65) (.out (π.pc code 5) (xorR32R32Effect (π.pc code 5) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (xorR32R32Effect (π.pc code 5) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[61, 12]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[61, 12]
    (.letOp (n := 69) (.out (π.pc code 7) (pushR64Effect (π.pc code 7) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[67, 5]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (pushR64Effect (π.pc code 7) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[67, 5]
    (.letOp (n := 71) (.out (π.pc code 8) (movR64R64Effect (π.pc code 8) 5 7) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7] []) (.reg (.gpr 5))) #v[7]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR64R64Effect (π.pc code 8) 5 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 71), (6, 65), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 63), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) (.node (b5 π) .nil .nil)) (.node (b2 π)
    (.node (b4 π) .nil .nil) .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"string_read", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40bec5 : Nat := 0
noncomputable abbrev block_0x40bed9 : Nat := 1
noncomputable abbrev block_0x40befb : Nat := 2
noncomputable abbrev block_0x40bf00 : Nat := 3
noncomputable abbrev block_0x40bf09 : Nat := 4
noncomputable abbrev block_0x40bf21 : Nat := 5

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 6 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 6 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.string_read
