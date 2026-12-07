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
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__overflow

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x53, 0x48, 0x89, 0xFB, 0x48, 0x83, 0xEC, 0x10, 0x48, 0x8B, 0x47, 0x20, 0x40, 0x88, 0x74, 0x24,
    0x0F, 0x48, 0x85, 0xC0, 0x74, 0x22, 0x48, 0x8B, 0x53, 0x28, 0x48, 0x39, 0xC2, 0x74, 0x2F, 0x0F,
    0xB6, 0x44, 0x24, 0x0F, 0x3B, 0x83, 0x90, 0x00, 0x00, 0x00, 0x74, 0x22, 0x48, 0x8D, 0x72, 0x01,
    0x48, 0x89, 0x73, 0x28, 0x88, 0x02, 0xEB, 0x31, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x85, 0xC0, 0x75,
    0x06, 0x48, 0x8B, 0x43, 0x20, 0xEB, 0xCF, 0xB8, 0xFF, 0xFF, 0xFF, 0xFF, 0xEB, 0x1B, 0x48, 0x8D,
    0x74, 0x24, 0x0F, 0xBA, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0xDF, 0xFF, 0x53, 0x48, 0x48, 0x83,
    0xF8, 0x01, 0x75, 0xE3, 0x0F, 0xB6, 0x44, 0x24, 0x0F, 0x48, 0x83, 0xC4, 0x10, 0x5B, 0xC3]
  instrs := [(0x0, 1), (0x1, 3), (0x4, 4), (0x8, 4), (0xc, 5), (0x11, 3), (0x14, 2), (0x16, 4),
    (0x1a, 3), (0x1d, 2), (0x1f, 5), (0x24, 6), (0x2a, 2), (0x2c, 4), (0x30, 4), (0x34, 2),
    (0x36, 2), (0x38, 5), (0x3d, 2), (0x3f, 2), (0x41, 4), (0x45, 2), (0x47, 5), (0x4c, 2),
    (0x4e, 5), (0x53, 5), (0x58, 3), (0x5b, 3), (0x5e, 4), (0x62, 2), (0x64, 5), (0x69, 4),
    (0x6d, 1), (0x6e, 1)]
  relocs := [⟨0x39, .plt32, "__towrite", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x8 (.node 0x16 (.node 0x34 (.node 0x69 .nil .nil) .nil)
    (.node 0x4c .nil .nil)) (.node 0x24 (.node 0x3f .nil .nil) (.node 0x5b .nil .nil)))
    (.node 0x11 (.node 0x1d (.node 0x38 (.node 0x6e .nil .nil) .nil) (.node 0x53 .nil .nil))
    (.node 0x2c (.node 0x45 .nil .nil) (.node 0x62 .nil .nil)))) (.node 0x4 (.node 0xc (.node 0x1a
    (.node 0x36 (.node 0x6d .nil .nil) .nil) (.node 0x4e .nil .nil)) (.node 0x2a
    (.node 0x41 .nil .nil) (.node 0x5e .nil .nil))) (.node 0x14 (.node 0x1f (.node 0x3d .nil .nil)
    (.node 0x58 .nil .nil)) (.node 0x30 (.node 0x47 .nil .nil) (.node 0x64 .nil .nil)))))
  firsts := (.node 0x0 (.node 0x7 (.node 0xd (.node 0x16 .nil .nil) (.node 0x1f .nil .nil))
    (.node 0x12 (.node 0x1c .nil .nil) .nil)) (.node 0xa (.node 0x11 (.node 0x18 .nil .nil) .nil)
    (.node 0x14 (.node 0x1e .nil .nil) .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 1, 2, 1] (.node [2, 2, 1] (.node [2, 1, 1, 0] (.node [2, 0] .nil .nil)
    (.node [2, 3, 3] .nil .nil)) (.node [2, 1] (.node [2, 1] .nil .nil) .nil)) (.node [2, 2, 1]
    (.node [3] (.node [2, 2, 2, 4] .nil .nil) .nil) (.node [2, 0] (.node [2] .nil .nil) .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ffbb (.node 0x6dff81ffc0ffbf
    (.node 0x6dff81ffc0fff6 .nil .nil) (.node 0x6dff81ffc0fff7 .nil .nil)) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0fff7 .nil .nil) .nil)) (.node 0x6dff81ffc0ffbe (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ff3b .nil .nil) .nil) (.node 0x6dff81ffc0ffba
    (.node 0x6dff81ffc0fff6 .nil .nil) .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (addR64Imm8Effect (π.pc code 31) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (addR64Imm8Effect (π.pc code 31) 4 0x10) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 32) (popR64Effect (π.pc code 32) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 32) (popR64Effect (π.pc code 32) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 32) (ForAllInputs (DataPopPre (π.pc code 32))) (popR64Effect (π.pc code 32) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 33) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[58]
    (.letOp (n := 61) (.out (π.pc code 33) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 33) (ForAllInputs (DataRetPre (π.pc code 33))) (retEffect) (Reg.operands [.gpr 4] [])) #v[58]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63) (some ⟨60, by decide⟩))))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 30) (movzxR32M8Effect (π.pc code 30) 5 0 (.sib 4 none 0 (.d8 0xf))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 30) (ForAllInputs (DataLoadPre (π.pc code 30) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xf)) s ((π.pc code 30) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 30) 5 0 (.sib 4 none 0 (.d8 0xf))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 28) (cmpR64Imm8Effect (π.pc code 28) 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (cmpR64Imm8Effect (π.pc code 28) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 24) (leaR64Effect (π.pc code 24) 6 (.sib 4 none 0 (.d8 0xf))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (leaR64Effect (π.pc code 24) 6 (.sib 4 none 0 (.d8 0xf))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 25) (movR32Imm32Effect (π.pc code 25) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (movR32Imm32Effect (π.pc code 25) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 26) (movR64R64Effect (π.pc code 26) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (movR64R64Effect (π.pc code 26) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 27) (callEffect (callMemPtr (π.pc code 27) (.base 3 (.d8 0x48))) ((π.pc code 27) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x48))))) (EffectPart.reads (.target) [.gpr 4, .gpr 3] []) (.target)) #v[4, 3]
    (.letOp (n := 62) (.out (π.pc code 27) (callEffect (callMemPtr (π.pc code 27) (.base 3 (.d8 0x48))) ((π.pc code 27) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x48))))) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 63) (.exec (π.pc code 27) (ForAllInputs (DataCallMemPre (π.pc code 27) (.base 3 (.d8 0x48)))) (callEffect (callMemPtr (π.pc code 27) (.base 3 (.d8 0x48))) ((π.pc code 27) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x48))))) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 64) (.const ⟨64, π.pc code 28⟩) #v[]
    (.terminate (.switchCall ⟨61, by decide⟩ (VM.functionEdges π ["__stdio_write", "__stdout_write", "sn_write"] (RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 62), (5, 5), (6, 55), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65)) { target := .local 9, kept := #v[], arity := rfl, guard := some (Fin.last 64) })))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 22) (movR32Imm32Effect (π.pc code 22) 5 0 0xffffffff) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR32Imm32Effect (π.pc code 22) 5 0 0xffffffff) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (movR64M64Effect (π.pc code 20) 0 (.base 3 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 20) (ForAllInputs (DataLoadPre (π.pc code 20) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((π.pc code 20) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 20) 0 (.base 3 (.d8 0x20))) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 18) (testR32R32Effect (π.pc code 18) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (testR32R32Effect (π.pc code 18) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (callEffect (fun _ => (π.sym "__towrite")) (π.pc code 18)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 17) (ForAllInputs (DataPushPre (π.pc code 17))) (callEffect (fun _ => (π.sym "__towrite")) (π.pc code 18)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 18⟩) #v[]
    (.terminate (.call ⟨.fn "__towrite", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 5, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (leaR64Effect (π.pc code 13) 6 (.base 2 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 2] []) (.reg (.gpr 6))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (leaR64Effect (π.pc code 13) 6 (.base 2 (.d8 0x1))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 14) (ForAllInputs (DataStorePre (π.pc code 14) (fun s => AddrMode.addr (.base 3 (.d8 0x28)) s ((π.pc code 14) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 14) 6 (.base 3 (.d8 0x28))) (Reg.operands [.gpr 6, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 15) (ForAllInputs (DataStorePre (π.pc code 15) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 15) + BitVec.ofNat 64 2)) 1)) (movM8R8Effect (π.pc code 15) 2 0 (.base 2 .none)) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 2]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (movzxR32M8Effect (π.pc code 10) 5 0 (.sib 4 none 0 (.d8 0xf))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 10) (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xf)) s ((π.pc code 10) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 10) 5 0 (.sib 4 none 0 (.d8 0xf))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 11) (cmpR32M32Effect (π.pc code 11) 6 0 (.base 3 (.d32 0x90))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 11) (ForAllInputs (DataLoadPre (π.pc code 11) (fun s => AddrMode.addr (.base 3 (.d32 0x90)) s ((π.pc code 11) + BitVec.ofNat 64 6)) 4)) (cmpR32M32Effect (π.pc code 11) 6 0 (.base 3 (.d32 0x90))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 8, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 3, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 7) (movR64M64Effect (π.pc code 7) 2 (.base 3 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 7) (ForAllInputs (DataLoadPre (π.pc code 7) (fun s => AddrMode.addr (.base 3 (.d8 0x28)) s ((π.pc code 7) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 7) 2 (.base 3 (.d8 0x28))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 8) (cmpR64R64Effect (π.pc code 8) 2 0) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 0] []) (.flag .ZF)) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (cmpR64R64Effect (π.pc code 8) 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 2) (subR64Imm8Effect (π.pc code 2) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (subR64Imm8Effect (π.pc code 2) 4 0x10) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 3) (movR64M64Effect (π.pc code 3) 0 (.base 7 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataLoadPre (π.pc code 3) (fun s => AddrMode.addr (.base 7 (.d8 0x20)) s ((π.pc code 3) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 3) 0 (.base 7 (.d8 0x20))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 63) (.exec (π.pc code 4) (ForAllInputs (DataStorePre (π.pc code 4) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xf)) s ((π.pc code 4) + BitVec.ofNat 64 5)) 1)) (movM8R8Effect (π.pc code 4) 5 6 (.sib 4 none 0 (.d8 0xf))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 59]
    (.letOp (n := 64) (.out (π.pc code 5) (testR64R64Effect (π.pc code 5) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[61, 61]
    (.letOp (n := 65) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (testR64R64Effect (π.pc code 5) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[61, 61]
    (.letOp (n := 66) (.pure (condOp 4)) #v[64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 4, RegMap.args [(0, 61), (1, 1), (2, 2), (3, 57), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 1, RegMap.args [(0, 61), (1, 1), (2, 2), (3, 57), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) (.node (b11 π) .nil .nil))
    (.node (b5 π) (.node (b9 π) .nil .nil) .nil)) (.node (b2 π) (.node (b4 π) (.node
    (b8 π) .nil .nil) .nil) (.node (b6 π) (.node (b10 π) .nil .nil) .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__overflow", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40ee97 : Nat := 0
noncomputable abbrev block_0x40eead : Nat := 1
noncomputable abbrev block_0x40eeb6 : Nat := 2
noncomputable abbrev block_0x40eec3 : Nat := 3
noncomputable abbrev block_0x40eecf : Nat := 4
noncomputable abbrev block_0x40eed4 : Nat := 5
noncomputable abbrev block_0x40eed8 : Nat := 6
noncomputable abbrev block_0x40eede : Nat := 7
noncomputable abbrev block_0x40eee5 : Nat := 8
noncomputable abbrev block_0x40eef5 : Nat := 9
noncomputable abbrev block_0x40eefb : Nat := 10
noncomputable abbrev block_0x40ef00 : Nat := 11

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 12 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 12 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__overflow
