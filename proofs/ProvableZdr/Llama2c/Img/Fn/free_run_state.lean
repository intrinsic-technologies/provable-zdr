/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.free_run_state

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x53, 0x48, 0x89, 0xFB, 0x48, 0x8B, 0x3F, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x7B, 0x08,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x7B, 0x10, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B,
    0x7B, 0x18, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x7B, 0x20, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x8B, 0x7B, 0x28, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x7B, 0x30, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x48, 0x8B, 0x7B, 0x38, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x7B, 0x40, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x7B, 0x48, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x7B,
    0x50, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x7B, 0x58, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x8B, 0x7B, 0x60, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x7B, 0x68, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x48, 0x8B, 0x7B, 0x70, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x7B, 0x78, 0x5B, 0xE9,
    0x00, 0x00, 0x00, 0x00]
  instrs := [(0x0, 1), (0x1, 3), (0x4, 3), (0x7, 5), (0xc, 4), (0x10, 5), (0x15, 4), (0x19, 5),
    (0x1e, 4), (0x22, 5), (0x27, 4), (0x2b, 5), (0x30, 4), (0x34, 5), (0x39, 4), (0x3d, 5),
    (0x42, 4), (0x46, 5), (0x4b, 4), (0x4f, 5), (0x54, 4), (0x58, 5), (0x5d, 4), (0x61, 5),
    (0x66, 4), (0x6a, 5), (0x6f, 4), (0x73, 5), (0x78, 4), (0x7c, 5), (0x81, 4), (0x85, 5),
    (0x8a, 4), (0x8e, 1), (0x8f, 5)]
  relocs := [⟨0x8, .plt32, "free", (-4)⟩, ⟨0x11, .plt32, "free", (-4)⟩,
    ⟨0x1a, .plt32, "free", (-4)⟩, ⟨0x23, .plt32, "free", (-4)⟩, ⟨0x2c, .plt32, "free", (-4)⟩,
    ⟨0x35, .plt32, "free", (-4)⟩, ⟨0x3e, .plt32, "free", (-4)⟩, ⟨0x47, .plt32, "free", (-4)⟩,
    ⟨0x50, .plt32, "free", (-4)⟩, ⟨0x59, .plt32, "free", (-4)⟩, ⟨0x62, .plt32, "free", (-4)⟩,
    ⟨0x6b, .plt32, "free", (-4)⟩, ⟨0x74, .plt32, "free", (-4)⟩, ⟨0x7d, .plt32, "free", (-4)⟩,
    ⟨0x86, .plt32, "free", (-4)⟩, ⟨0x90, .plt32, "free", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x7 (.node 0x19 (.node 0x3d (.node 0x85 .nil .nil) .nil)
    (.node 0x61 .nil .nil)) (.node 0x2b (.node 0x4f .nil .nil) (.node 0x73 .nil .nil)))
    (.node 0x10 (.node 0x22 (.node 0x46 (.node 0x8e .nil .nil) .nil) (.node 0x6a .nil .nil))
    (.node 0x34 (.node 0x58 .nil .nil) (.node 0x7c .nil .nil)))) (.node 0x4 (.node 0xc (.node 0x1e
    (.node 0x42 (.node 0x8a .nil .nil) .nil) (.node 0x66 .nil .nil)) (.node 0x30
    (.node 0x54 .nil .nil) (.node 0x78 .nil .nil))) (.node 0x15 (.node 0x27 (.node 0x4b
    (.node 0x8f .nil .nil) .nil) (.node 0x6f .nil .nil)) (.node 0x39 (.node 0x5d .nil .nil)
    (.node 0x81 .nil .nil)))))
  firsts := (.node 0x0 (.node 0x4 (.node 0x8 (.node 0x10 (.node 0x20 .nil .nil) .nil)
    (.node 0x18 .nil .nil)) (.node 0xc (.node 0x14 .nil .nil) (.node 0x1c .nil .nil))) (.node 0x6
    (.node 0xa (.node 0x12 .nil .nil) (.node 0x1a .nil .nil)) (.node 0xe (.node 0x16 .nil .nil)
    (.node 0x1e .nil .nil))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 3] (.node [2, 3] (.node [2, 3] (.node [2, 3] (.node [2, 3, 0] .nil .nil) .nil)
    (.node [2, 3] .nil .nil)) (.node [2, 3] (.node [2, 3] .nil .nil) (.node [2, 3] .nil .nil)))
    (.node [2, 3] (.node [2, 3] (.node [2, 3] .nil .nil) (.node [2, 3] .nil .nil)) (.node [2, 3]
    (.node [2, 3] .nil .nil) (.node [2, 3] .nil .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0ff7f .nil .nil) .nil) (.node 0x6dff81ffc0ff7f .nil .nil))
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7f .nil .nil)
    (.node 0x6dff81ffc0ff7f .nil .nil))) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0ff7f .nil .nil) (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0ff7f .nil .nil) (.node 0x6dff81ffc0ff7f .nil .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 32) (movR64M64Effect (π.pc code 32) 7 (.base 3 (.d8 0x78))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 32) (ForAllInputs (DataLoadPre (π.pc code 32) (fun s => AddrMode.addr (.base 3 (.d8 0x78)) s ((π.pc code 32) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 32) 7 (.base 3 (.d8 0x78))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 33) (popR64Effect (π.pc code 33) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 58) (.out (π.pc code 33) (popR64Effect (π.pc code 33) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 33) (ForAllInputs (DataPopPre (π.pc code 33))) (popR64Effect (π.pc code 33) 1 3) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 30) (movR64M64Effect (π.pc code 30) 7 (.base 3 (.d8 0x70))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 30) (ForAllInputs (DataLoadPre (π.pc code 30) (fun s => AddrMode.addr (.base 3 (.d8 0x70)) s ((π.pc code 30) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 30) 7 (.base 3 (.d8 0x70))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 31) (callEffect (fun _ => (π.sym "free")) (π.pc code 32)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 31) (ForAllInputs (DataPushPre (π.pc code 31))) (callEffect (fun _ => (π.sym "free")) (π.pc code 32)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 32⟩) #v[]
    (.terminate (.call ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 15, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 28) (movR64M64Effect (π.pc code 28) 7 (.base 3 (.d8 0x68))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 28) (ForAllInputs (DataLoadPre (π.pc code 28) (fun s => AddrMode.addr (.base 3 (.d8 0x68)) s ((π.pc code 28) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 28) 7 (.base 3 (.d8 0x68))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 29) (callEffect (fun _ => (π.sym "free")) (π.pc code 30)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 29) (ForAllInputs (DataPushPre (π.pc code 29))) (callEffect (fun _ => (π.sym "free")) (π.pc code 30)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 30⟩) #v[]
    (.terminate (.call ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 14, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 26) (movR64M64Effect (π.pc code 26) 7 (.base 3 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 26) (ForAllInputs (DataLoadPre (π.pc code 26) (fun s => AddrMode.addr (.base 3 (.d8 0x60)) s ((π.pc code 26) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 26) 7 (.base 3 (.d8 0x60))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 27) (callEffect (fun _ => (π.sym "free")) (π.pc code 28)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 27) (ForAllInputs (DataPushPre (π.pc code 27))) (callEffect (fun _ => (π.sym "free")) (π.pc code 28)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 28⟩) #v[]
    (.terminate (.call ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 13, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 24) (movR64M64Effect (π.pc code 24) 7 (.base 3 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 24) (ForAllInputs (DataLoadPre (π.pc code 24) (fun s => AddrMode.addr (.base 3 (.d8 0x58)) s ((π.pc code 24) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 24) 7 (.base 3 (.d8 0x58))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 25) (callEffect (fun _ => (π.sym "free")) (π.pc code 26)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 25) (ForAllInputs (DataPushPre (π.pc code 25))) (callEffect (fun _ => (π.sym "free")) (π.pc code 26)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 26⟩) #v[]
    (.terminate (.call ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 12, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 22) (movR64M64Effect (π.pc code 22) 7 (.base 3 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 22) (ForAllInputs (DataLoadPre (π.pc code 22) (fun s => AddrMode.addr (.base 3 (.d8 0x50)) s ((π.pc code 22) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 22) 7 (.base 3 (.d8 0x50))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 23) (callEffect (fun _ => (π.sym "free")) (π.pc code 24)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 23) (ForAllInputs (DataPushPre (π.pc code 23))) (callEffect (fun _ => (π.sym "free")) (π.pc code 24)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 24⟩) #v[]
    (.terminate (.call ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 11, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (movR64M64Effect (π.pc code 20) 7 (.base 3 (.d8 0x48))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 20) (ForAllInputs (DataLoadPre (π.pc code 20) (fun s => AddrMode.addr (.base 3 (.d8 0x48)) s ((π.pc code 20) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 20) 7 (.base 3 (.d8 0x48))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 21) (callEffect (fun _ => (π.sym "free")) (π.pc code 22)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 21) (ForAllInputs (DataPushPre (π.pc code 21))) (callEffect (fun _ => (π.sym "free")) (π.pc code 22)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 22⟩) #v[]
    (.terminate (.call ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 10, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 18) (movR64M64Effect (π.pc code 18) 7 (.base 3 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 18) (ForAllInputs (DataLoadPre (π.pc code 18) (fun s => AddrMode.addr (.base 3 (.d8 0x40)) s ((π.pc code 18) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 18) 7 (.base 3 (.d8 0x40))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 19) (callEffect (fun _ => (π.sym "free")) (π.pc code 20)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 19) (ForAllInputs (DataPushPre (π.pc code 19))) (callEffect (fun _ => (π.sym "free")) (π.pc code 20)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 20⟩) #v[]
    (.terminate (.call ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 9, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 16) (movR64M64Effect (π.pc code 16) 7 (.base 3 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 16) (ForAllInputs (DataLoadPre (π.pc code 16) (fun s => AddrMode.addr (.base 3 (.d8 0x38)) s ((π.pc code 16) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 16) 7 (.base 3 (.d8 0x38))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 17) (callEffect (fun _ => (π.sym "free")) (π.pc code 18)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 17) (ForAllInputs (DataPushPre (π.pc code 17))) (callEffect (fun _ => (π.sym "free")) (π.pc code 18)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 18⟩) #v[]
    (.terminate (.call ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 8, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 14) (movR64M64Effect (π.pc code 14) 7 (.base 3 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 14) (ForAllInputs (DataLoadPre (π.pc code 14) (fun s => AddrMode.addr (.base 3 (.d8 0x30)) s ((π.pc code 14) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 14) 7 (.base 3 (.d8 0x30))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 15) (callEffect (fun _ => (π.sym "free")) (π.pc code 16)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 15) (ForAllInputs (DataPushPre (π.pc code 15))) (callEffect (fun _ => (π.sym "free")) (π.pc code 16)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 16⟩) #v[]
    (.terminate (.call ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 7, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (movR64M64Effect (π.pc code 12) 7 (.base 3 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 12) (ForAllInputs (DataLoadPre (π.pc code 12) (fun s => AddrMode.addr (.base 3 (.d8 0x28)) s ((π.pc code 12) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 12) 7 (.base 3 (.d8 0x28))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 13) (callEffect (fun _ => (π.sym "free")) (π.pc code 14)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 13) (ForAllInputs (DataPushPre (π.pc code 13))) (callEffect (fun _ => (π.sym "free")) (π.pc code 14)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 14⟩) #v[]
    (.terminate (.call ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (movR64M64Effect (π.pc code 10) 7 (.base 3 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 10) (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((π.pc code 10) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 10) 7 (.base 3 (.d8 0x20))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 11) (callEffect (fun _ => (π.sym "free")) (π.pc code 12)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 11) (ForAllInputs (DataPushPre (π.pc code 11))) (callEffect (fun _ => (π.sym "free")) (π.pc code 12)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 12⟩) #v[]
    (.terminate (.call ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 5, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (movR64M64Effect (π.pc code 8) 7 (.base 3 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 8) (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.base 3 (.d8 0x18)) s ((π.pc code 8) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 8) 7 (.base 3 (.d8 0x18))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 9) (callEffect (fun _ => (π.sym "free")) (π.pc code 10)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 9) (ForAllInputs (DataPushPre (π.pc code 9))) (callEffect (fun _ => (π.sym "free")) (π.pc code 10)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 10⟩) #v[]
    (.terminate (.call ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 4, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 6) (movR64M64Effect (π.pc code 6) 7 (.base 3 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 6) (ForAllInputs (DataLoadPre (π.pc code 6) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 6) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 6) 7 (.base 3 (.d8 0x10))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 7) (callEffect (fun _ => (π.sym "free")) (π.pc code 8)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (callEffect (fun _ => (π.sym "free")) (π.pc code 8)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 8⟩) #v[]
    (.terminate (.call ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 4) (movR64M64Effect (π.pc code 4) 7 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 4) (ForAllInputs (DataLoadPre (π.pc code 4) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 4) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 4) 7 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 5) (callEffect (fun _ => (π.sym "free")) (π.pc code 6)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (callEffect (fun _ => (π.sym "free")) (π.pc code 6)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 6⟩) #v[]
    (.terminate (.call ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64M64Effect (π.pc code 2) 7 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataLoadPre (π.pc code 2) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 2) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 2) 7 (.base 7 .none)) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.out (π.pc code 3) (callEffect (fun _ => (π.sym "free")) (π.pc code 4)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (callEffect (fun _ => (π.sym "free")) (π.pc code 4)) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 63) (.const ⟨64, π.pc code 4⟩) #v[]
    (.terminate (.call ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 61), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) .nil .nil) .nil) (.node
    (b11 π) .nil .nil)) (.node (b5 π) (.node (b9 π) .nil .nil) (.node (b13 π) .nil .nil))) (.node
    (b2 π) (.node (b4 π) (.node (b8 π) .nil .nil) (.node (b12 π) .nil .nil)) (.node (b6 π) (.node
    (b10 π) .nil .nil) (.node (b14 π) .nil .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"free_run_state", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x4017c0 : Nat := 0
noncomputable abbrev block_0x4017cc : Nat := 1
noncomputable abbrev block_0x4017d5 : Nat := 2
noncomputable abbrev block_0x4017de : Nat := 3
noncomputable abbrev block_0x4017e7 : Nat := 4
noncomputable abbrev block_0x4017f0 : Nat := 5
noncomputable abbrev block_0x4017f9 : Nat := 6
noncomputable abbrev block_0x401802 : Nat := 7
noncomputable abbrev block_0x40180b : Nat := 8
noncomputable abbrev block_0x401814 : Nat := 9
noncomputable abbrev block_0x40181d : Nat := 10
noncomputable abbrev block_0x401826 : Nat := 11
noncomputable abbrev block_0x40182f : Nat := 12
noncomputable abbrev block_0x401838 : Nat := 13
noncomputable abbrev block_0x401841 : Nat := 14
noncomputable abbrev block_0x40184a : Nat := 15

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 16 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 16 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.free_run_state
