/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.scanexp
import ProvableZdr.Llama2c.Img.Fn.scanexp.Instrs.Part1
import ProvableZdr.Llama2c.Img.Fn.scanexp.Instrs.Part2
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.scanexp

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def instrs_b0 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x41, 0x56] (o_b0_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) [0x41, 0x55] (o_b0_1 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) [0x49, 0x89, 0xFD] (o_b0_2 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 3) [0x41, 0x54] (o_b0_3 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 4) [0x55] (o_b0_4 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 5) [0x89, 0xF5] (o_b0_5 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 63), (5, 65), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 6) [0x53] (o_b0_6 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 67), (5, 65), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 7) [0x48, 0x8B, 0x47, 0x08] (o_b0_7 π)
    (.cons rmap%[(0, 69), (1, 1), (2, 2), (3, 3), (4, 67), (5, 65), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 8) [0x48, 0x3B, 0x87, 0xB8, 0x00, 0x00, 0x00] (o_b0_8 π)
    (.last rmap%[(0, 69), (1, 1), (2, 2), (3, 3), (4, 67), (5, 65), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 9) [0x74, 0x42] 1 (t_b0 π))))))))))

theorem instrs_b0_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b0 place_scanexp) :=
  .cons (instr_b0_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_8 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b0 cm blockCode) (List.cons_ne_nil _ _))))))))))

theorem code_b0 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 0) (instrs_b0 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbb36 26 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 0 (b0 place_scanexp) (instrs_b0 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep cm _, fun x hx => hcode x (code_b0 x hx)⟩

noncomputable def instrs_b1 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 1)) (π.pc code 10) [0x48, 0x8D, 0x50, 0x01] (o_b1_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 11) [0x48, 0x89, 0x57, 0x08] (o_b1_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 12) [0x0F, 0xB6, 0x18] 1 (t_b1 π)))

theorem instrs_b1_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b1 place_scanexp) :=
  .cons (instr_b1_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b1 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b1 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 1) (instrs_b1 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbb50 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 1 (b1 place_scanexp) (instrs_b1 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b1_lockstep cm _, fun x hx => hcode x (code_b1 x hx)⟩

noncomputable def instrs_b2 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 2)) (π.pc code 13) [0x8D, 0x43, 0xD5] (o_b2_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 14) [0x83, 0xE0, 0xFD] (o_b2_1 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 15) [0x75, 0x72] 1 (t_b2 π)))

theorem instrs_b2_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b2 place_scanexp) :=
  .cons (instr_b2_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b2 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b2 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 2) (instrs_b2 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbb5b 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 2 (b2 place_scanexp) (instrs_b2 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b2_lockstep cm _, fun x hx => hcode x (code_b2 x hx)⟩

noncomputable def instrs_b3 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 3)) (π.pc code 16) [0x49, 0x8B, 0x45, 0x08] (o_b3_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 17) [0x49, 0x3B, 0x85, 0xB8, 0x00, 0x00, 0x00] (o_b3_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 18) [0x74, 0x2C] 1 (t_b3 π)))

theorem instrs_b3_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b3 place_scanexp) :=
  .cons (instr_b3_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b3 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b3 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 3) (instrs_b3 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbb63 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 3 (b3 place_scanexp) (instrs_b3 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b3_lockstep cm _, fun x hx => hcode x (code_b3 x hx)⟩

noncomputable def instrs_b4 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 4)) (π.pc code 19) [0x48, 0x8D, 0x50, 0x01] (o_b4_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 20) [0x49, 0x89, 0x55, 0x08] (o_b4_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 21) [0x0F, 0xB6, 0x10] 1 (t_b4 π)))

theorem instrs_b4_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b4 place_scanexp) :=
  .cons (instr_b4_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b4 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b4 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 4) (instrs_b4 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbb70 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 4 (b4 place_scanexp) (instrs_b4 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b4_lockstep cm _, fun x hx => hcode x (code_b4 x hx)⟩

noncomputable def instrs_b5 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 5)) (π.pc code 22) [0x8D, 0x42, 0xD0] (o_b5_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 23) [0x83, 0xF8, 0x09] (o_b5_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 24) [0x77, 0x25] 1 (t_b5 π)))

theorem instrs_b5_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b5 place_scanexp) :=
  .cons (instr_b5_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b5 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b5 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 5) (instrs_b5 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbb7b 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 5 (b5 place_scanexp) (instrs_b5 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b5_lockstep cm _, fun x hx => hcode x (code_b5 x hx)⟩

noncomputable def instrs_b6 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 6)) (π.pc code 25) [0x45, 0x31, 0xE4] (o_b6_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 26) [0x83, 0xFB, 0x2D] (o_b6_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 27) [0x48, 0x63, 0xDA] (o_b6_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 59), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 28) [0x41, 0x0F, 0x94, 0xC4] (o_b6_3 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 59), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 29) [0xEB, 0x4E] 1 (t_b6 π)))))

theorem instrs_b6_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b6 place_scanexp) :=
  .cons (instr_b6_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b6_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b6_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b6_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b6 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b6 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 6) (instrs_b6 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbb83 15 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 6 (b6 place_scanexp) (instrs_b6 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b6_lockstep cm _, fun x hx => hcode x (code_b6 x hx)⟩

noncomputable def instrs_b7 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 7)) (π.pc code 30) [0xE8, 0xBA, 0x17, 0x00, 0x00] 1 (t_b7 π)

theorem instrs_b7_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b7 place_scanexp) :=
  .last (last_b7 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b7 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 7) (instrs_b7 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbb92 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 7 (b7 place_scanexp) (instrs_b7 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b7_lockstep cm _, fun x hx => hcode x (code_b7 x hx)⟩

noncomputable def instrs_b8 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 8)) (π.pc code 31) [0x48, 0x63, 0xD8] (o_b8_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 32) [0xEB, 0xBF] 1 (t_b8 π))

theorem instrs_b8_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b8 place_scanexp) :=
  .cons (instr_b8_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b8 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b8 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 8) (instrs_b8 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbb97 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 8 (b8 place_scanexp) (instrs_b8 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b8_lockstep cm _, fun x hx => hcode x (code_b8 x hx)⟩

noncomputable def instrs_b9 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 9)) (π.pc code 33) [0x4C, 0x89, 0xEF] (o_b9_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 34) [0xE8, 0xAD, 0x17, 0x00, 0x00] 1 (t_b9 π))

theorem instrs_b9_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b9 place_scanexp) :=
  .cons (instr_b9_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b9 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b9 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 9) (instrs_b9 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbb9c 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b9 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 9 (b9 place_scanexp) (instrs_b9 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b9_lockstep cm _, fun x hx => hcode x (code_b9 x hx)⟩

noncomputable def instrs_b10 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 10)) (π.pc code 35) [0x89, 0xC2] (o_b10_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 36) [0xEB, 0xD3] 1 (t_b10 π))

theorem instrs_b10_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b10 place_scanexp) :=
  .cons (instr_b10_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b10 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b10 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 10) (instrs_b10 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbba4 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b10 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 10 (b10 place_scanexp) (instrs_b10 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b10_lockstep cm _, fun x hx => hcode x (code_b10 x hx)⟩

noncomputable def instrs_b11 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 11)) (π.pc code 37) [0x85, 0xED] (o_b11_0 π)
    (.last rmap%[(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 38) [0x74, 0x38] 1 (t_b11 π))

theorem instrs_b11_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b11 place_scanexp) :=
  .cons (instr_b11_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b11 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b11 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 11) (instrs_b11 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbba8 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b11 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 11 (b11 place_scanexp) (instrs_b11 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b11_lockstep cm _, fun x hx => hcode x (code_b11 x hx)⟩

noncomputable def instrs_b12 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 12)) (π.pc code 39) [0x49, 0x83, 0xBD, 0xC0, 0x00, 0x00, 0x00, 0x00] (o_b12_0 π)
    (.last rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 40) [0x78, 0x10] 1 (t_b12 π))

theorem instrs_b12_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b12 place_scanexp) :=
  .cons (instr_b12_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b12 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b12 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 12) (instrs_b12 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbbac 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b12 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 12 (b12 place_scanexp) (instrs_b12 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b12_lockstep cm _, fun x hx => hcode x (code_b12 x hx)⟩

noncomputable def instrs_b13 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 13)) (π.pc code 41) [0x49, 0x8B, 0x45, 0x08] (o_b13_0 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 42) [0x48, 0x83, 0xE8, 0x01] 1 (t_b13 π))

theorem instrs_b13_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b13 place_scanexp) :=
  .cons (instr_b13_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b13 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b13 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 13) (instrs_b13 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbbb6 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b13 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 13 (b13 place_scanexp) (instrs_b13 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b13_lockstep cm _, fun x hx => hcode x (code_b13 x hx)⟩

noncomputable def instrs_b14 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 14)) (π.pc code 43) [0x48, 0x83, 0xE8, 0x01] (o_b14_0 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 44) [0x49, 0x89, 0x45, 0x08] 1 (t_b14 π))

theorem instrs_b14_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b14 place_scanexp) :=
  .cons (instr_b14_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b14 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b14 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 14) (instrs_b14 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbbbe 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b14 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 14 (b14 place_scanexp) (instrs_b14 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b14_lockstep cm _, fun x hx => hcode x (code_b14 x hx)⟩

noncomputable def instrs_b15 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 15)) (π.pc code 45) [0x48, 0xBD, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80] (o_b15_0 π)
    (.last rmap%[(1, 1), (2, 2), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 46) [0xE9, 0xEF, 0x00, 0x00, 0x00] 1 (t_b15 π))

theorem instrs_b15_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b15 place_scanexp) :=
  .cons (instr_b15_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b15 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b15 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 15) (instrs_b15 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbbc6 15 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b15 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 15 (b15 place_scanexp) (instrs_b15 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b15_lockstep cm _, fun x hx => hcode x (code_b15 x hx)⟩

noncomputable def instrs_b16 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 16)) (π.pc code 47) [0x8D, 0x43, 0xD0] (o_b16_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 48) [0x83, 0xF8, 0x09] (o_b16_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 49) [0x77, 0x07] 1 (t_b16 π)))

theorem instrs_b16_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b16 place_scanexp) :=
  .cons (instr_b16_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b16_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b16 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b16 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 16) (instrs_b16 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbbd5 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b16 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 16 (b16 place_scanexp) (instrs_b16 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b16_lockstep cm _, fun x hx => hcode x (code_b16 x hx)⟩

noncomputable def instrs_b17 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 17)) (π.pc code 50) [0x45, 0x31, 0xE4] 1 (t_b17 π)

theorem instrs_b17_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b17 place_scanexp) :=
  .last (last_b17 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b17 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 17) (instrs_b17 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbbdd 3 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b17 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 17 (b17 place_scanexp) (instrs_b17 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b17_lockstep cm _, fun x hx => hcode x (code_b17 x hx)⟩

noncomputable def instrs_b18 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 18)) (π.pc code 51) [0x31, 0xED] (o_b18_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 52) [0xEB, 0x1E] 1 (t_b18 π))

theorem instrs_b18_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b18 place_scanexp) :=
  .cons (instr_b18_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b18 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b18 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 18) (instrs_b18 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbbe0 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b18 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 18 (b18 place_scanexp) (instrs_b18 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b18_lockstep cm _, fun x hx => hcode x (code_b18 x hx)⟩

noncomputable def instrs_b19 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 19)) (π.pc code 53) [0x49, 0x83, 0xBD, 0xC0, 0x00, 0x00, 0x00, 0x00] (o_b19_0 π)
    (.last rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 54) [0x78, 0xD8] 1 (t_b19 π))

theorem instrs_b19_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b19 place_scanexp) :=
  .cons (instr_b19_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b19 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b19 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 19) (instrs_b19 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbbe4 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b19 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 19 (b19 place_scanexp) (instrs_b19 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b19_lockstep cm _, fun x hx => hcode x (code_b19 x hx)⟩

noncomputable def instrs_b20 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 20)) (π.pc code 55) [0x49, 0x8B, 0x45, 0x08] (o_b20_0 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 56) [0xEB, 0xCA] 1 (t_b20 π))

theorem instrs_b20_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b20 place_scanexp) :=
  .cons (instr_b20_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b20 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b20 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 20) (instrs_b20 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbbee 6 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b20 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 20 (b20 place_scanexp) (instrs_b20 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b20_lockstep cm _, fun x hx => hcode x (code_b20 x hx)⟩

noncomputable def instrs_b21 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 21)) (π.pc code 57) [0x4C, 0x89, 0xEF] (o_b21_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 58) [0xE8, 0x55, 0x17, 0x00, 0x00] 1 (t_b21 π))

theorem instrs_b21_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b21 place_scanexp) :=
  .cons (instr_b21_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b21 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b21 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 21) (instrs_b21 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbbf4 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b21 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 21 (b21 place_scanexp) (instrs_b21 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b21_lockstep cm _, fun x hx => hcode x (code_b21 x hx)⟩

noncomputable def instrs_b22 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 22)) (π.pc code 59) [0x48, 0x63, 0xD8] 1 (t_b22 π)

theorem instrs_b22_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b22 place_scanexp) :=
  .last (last_b22 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b22 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 22) (instrs_b22 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbbfc 3 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b22 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 22 (b22 place_scanexp) (instrs_b22 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b22_lockstep cm _, fun x hx => hcode x (code_b22 x hx)⟩

noncomputable def instrs_b23 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 23)) (π.pc code 60) [0x8D, 0x43, 0xD0] 1 (t_b23 π)

theorem instrs_b23_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b23 place_scanexp) :=
  .last (last_b23 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b23 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 23) (instrs_b23 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbbff 3 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b23 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 23 (b23 place_scanexp) (instrs_b23 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b23_lockstep cm _, fun x hx => hcode x (code_b23 x hx)⟩

noncomputable def instrs_b24 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 24)) (π.pc code 61) [0x83, 0xF8, 0x09] (o_b24_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 62) [0x77, 0x2A] 1 (t_b24 π))

theorem instrs_b24_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b24 place_scanexp) :=
  .cons (instr_b24_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b24 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b24 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 24) (instrs_b24 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbc02 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b24 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 24 (b24 place_scanexp) (instrs_b24 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b24_lockstep cm _, fun x hx => hcode x (code_b24 x hx)⟩

noncomputable def instrs_b25 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 25)) (π.pc code 63) [0x81, 0xFD, 0xCB, 0xCC, 0xCC, 0x0C] (o_b25_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 64) [0x7F, 0x22] 1 (t_b25 π))

theorem instrs_b25_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b25 place_scanexp) :=
  .cons (instr_b25_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b25 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b25 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 25) (instrs_b25 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbc07 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b25 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 25 (b25 place_scanexp) (instrs_b25 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b25_lockstep cm _, fun x hx => hcode x (code_b25 x hx)⟩

noncomputable def instrs_b26 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 26)) (π.pc code 65) [0x8D, 0x44, 0xAD, 0x00] (o_b26_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 66) [0x8D, 0x6C, 0x43, 0xD0] (o_b26_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 67) [0x49, 0x8B, 0x45, 0x08] (o_b26_2 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 68) [0x49, 0x3B, 0x85, 0xB8, 0x00, 0x00, 0x00] (o_b26_3 π)
    (.last rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 69) [0x74, 0xD0] 1 (t_b26 π)))))

theorem instrs_b26_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b26 place_scanexp) :=
  .cons (instr_b26_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b26 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b26 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 26) (instrs_b26 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbc0f 21 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b26 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 26 (b26 place_scanexp) (instrs_b26 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b26_lockstep cm _, fun x hx => hcode x (code_b26 x hx)⟩

noncomputable def instrs_b27 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 27)) (π.pc code 70) [0x48, 0x8D, 0x50, 0x01] (o_b27_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 71) [0x49, 0x89, 0x55, 0x08] (o_b27_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 72) [0x0F, 0xB6, 0x18] (o_b27_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 55), (3, 58), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 73) [0xEB, 0xCE] 1 (t_b27 π))))

theorem instrs_b27_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b27 place_scanexp) :=
  .cons (instr_b27_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b27_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b27_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b27 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b27 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 27) (instrs_b27 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbc24 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b27 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 27 (b27 place_scanexp) (instrs_b27 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b27_lockstep cm _, fun x hx => hcode x (code_b27 x hx)⟩

noncomputable def instrs_b28 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 28)) (π.pc code 74) [0x49, 0xBE, 0xAD, 0x47, 0xE1, 0x7A, 0x14, 0xAE, 0x47, 0x01] (o_b28_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 75) [0x48, 0x63, 0xED] (o_b28_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 76) [0xEB, 0x0E] 1 (t_b28 π)))

theorem instrs_b28_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b28 place_scanexp) :=
  .cons (instr_b28_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b28_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b28 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b28 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 28) (instrs_b28 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbc31 15 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b28 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 28 (b28 place_scanexp) (instrs_b28 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b28_lockstep cm _, fun x hx => hcode x (code_b28 x hx)⟩

noncomputable def instrs_b29 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 29)) (π.pc code 77) [0x4C, 0x89, 0xEF] (o_b29_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 78) [0xE8, 0x09, 0x17, 0x00, 0x00] 1 (t_b29 π))

theorem instrs_b29_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b29 place_scanexp) :=
  .cons (instr_b29_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b29 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b29 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 29) (instrs_b29 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbc40 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b29 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 29 (b29 place_scanexp) (instrs_b29 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b29_lockstep cm _, fun x hx => hcode x (code_b29 x hx)⟩

noncomputable def instrs_b30 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 30)) (π.pc code 79) [0x48, 0x63, 0xD8] 1 (t_b30 π)

theorem instrs_b30_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b30 place_scanexp) :=
  .last (last_b30 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b30 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 30) (instrs_b30 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbc48 3 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b30 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 30 (b30 place_scanexp) (instrs_b30 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b30_lockstep cm _, fun x hx => hcode x (code_b30 x hx)⟩

noncomputable def instrs_b31 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 31)) (π.pc code 80) [0x8D, 0x43, 0xD0] 1 (t_b31 π)

theorem instrs_b31_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b31 place_scanexp) :=
  .last (last_b31 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b31 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 31) (instrs_b31 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbc4b 3 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b31 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 31 (b31 place_scanexp) (instrs_b31 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b31_lockstep cm _, fun x hx => hcode x (code_b31 x hx)⟩

noncomputable def instrs_b32 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 32)) (π.pc code 81) [0x83, 0xF8, 0x09] (o_b32_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 82) [0x77, 0x55] 1 (t_b32 π))

theorem instrs_b32_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b32 place_scanexp) :=
  .cons (instr_b32_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b32 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b32 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 32) (instrs_b32 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbc4e 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b32 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 32 (b32 place_scanexp) (instrs_b32 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b32_lockstep cm _, fun x hx => hcode x (code_b32 x hx)⟩

noncomputable def instrs_b33 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 33)) (π.pc code 83) [0x4C, 0x39, 0xF5] (o_b33_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 84) [0x7F, 0x31] 1 (t_b33 π))

theorem instrs_b33_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b33 place_scanexp) :=
  .cons (instr_b33_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b33 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b33 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 33) (instrs_b33 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbc53 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b33 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 33 (b33 place_scanexp) (instrs_b33 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b33_lockstep cm _, fun x hx => hcode x (code_b33 x hx)⟩

noncomputable def instrs_b34 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 34)) (π.pc code 85) [0x48, 0x8D, 0x44, 0xAD, 0x00] (o_b34_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 86) [0x48, 0x8D, 0x6C, 0x43, 0xD0] (o_b34_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 87) [0x49, 0x8B, 0x45, 0x08] (o_b34_2 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 88) [0x49, 0x3B, 0x85, 0xB8, 0x00, 0x00, 0x00] (o_b34_3 π)
    (.last rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 89) [0x74, 0xD1] 1 (t_b34 π)))))

theorem instrs_b34_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b34 place_scanexp) :=
  .cons (instr_b34_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b34_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b34_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b34_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b34 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b34 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 34) (instrs_b34 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbc58 23 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b34 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 34 (b34 place_scanexp) (instrs_b34 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b34_lockstep cm _, fun x hx => hcode x (code_b34 x hx)⟩

noncomputable def instrs_b35 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 35)) (π.pc code 90) [0x48, 0x8D, 0x50, 0x01] (o_b35_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 91) [0x49, 0x89, 0x55, 0x08] (o_b35_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 92) [0x0F, 0xB6, 0x18] (o_b35_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 55), (3, 58), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 93) [0xEB, 0xCF] 1 (t_b35 π))))

theorem instrs_b35_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b35 place_scanexp) :=
  .cons (instr_b35_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b35_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b35_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b35 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b35 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 35) (instrs_b35 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbc6f 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b35 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 35 (b35 place_scanexp) (instrs_b35 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b35_lockstep cm _, fun x hx => hcode x (code_b35 x hx)⟩

noncomputable def instrs_b36 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 36)) (π.pc code 94) [0x4C, 0x89, 0xEF] (o_b36_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 95) [0xE8, 0xCD, 0x16, 0x00, 0x00] 1 (t_b36 π))

theorem instrs_b36_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b36 place_scanexp) :=
  .cons (instr_b36_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b36 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b36 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 36) (instrs_b36 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbc7c 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b36 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 36 (b36 place_scanexp) (instrs_b36 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b36_lockstep cm _, fun x hx => hcode x (code_b36 x hx)⟩

noncomputable def instrs_b37 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 37)) (π.pc code 96) [0x89, 0xC3] 1 (t_b37 π)

theorem instrs_b37_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b37 place_scanexp) :=
  .last (last_b37 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b37 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 37) (instrs_b37 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbc84 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b37 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 37 (b37 place_scanexp) (instrs_b37 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b37_lockstep cm _, fun x hx => hcode x (code_b37 x hx)⟩

noncomputable def instrs_b38 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 38)) (π.pc code 97) [0x8D, 0x43, 0xD0] 1 (t_b38 π)

theorem instrs_b38_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b38 place_scanexp) :=
  .last (last_b38 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b38 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 38) (instrs_b38 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbc86 3 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b38 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 38 (b38 place_scanexp) (instrs_b38 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b38_lockstep cm _, fun x hx => hcode x (code_b38 x hx)⟩

noncomputable def instrs_b39 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 39)) (π.pc code 98) [0x83, 0xF8, 0x09] (o_b39_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 99) [0x77, 0x1A] 1 (t_b39 π))

theorem instrs_b39_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b39 place_scanexp) :=
  .cons (instr_b39_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b39 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b39 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 39) (instrs_b39 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbc89 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b39 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 39 (b39 place_scanexp) (instrs_b39 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b39_lockstep cm _, fun x hx => hcode x (code_b39 x hx)⟩

noncomputable def instrs_b40 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 40)) (π.pc code 100) [0x49, 0x8B, 0x45, 0x08] (o_b40_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 101) [0x49, 0x3B, 0x85, 0xB8, 0x00, 0x00, 0x00] (o_b40_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 102) [0x74, 0xE1] 1 (t_b40 π)))

theorem instrs_b40_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b40 place_scanexp) :=
  .cons (instr_b40_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b40_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b40 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b40 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 40) (instrs_b40 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbc8e 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b40 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 40 (b40 place_scanexp) (instrs_b40 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b40_lockstep cm _, fun x hx => hcode x (code_b40 x hx)⟩

noncomputable def instrs_b41 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 41)) (π.pc code 103) [0x48, 0x8D, 0x50, 0x01] (o_b41_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 104) [0x49, 0x89, 0x55, 0x08] (o_b41_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 105) [0x0F, 0xB6, 0x18] (o_b41_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 55), (3, 58), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 106) [0xEB, 0xDE] 1 (t_b41 π))))

theorem instrs_b41_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b41 place_scanexp) :=
  .cons (instr_b41_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b41 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b41 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 41) (instrs_b41 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbc9b 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b41 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 41 (b41 place_scanexp) (instrs_b41 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b41_lockstep cm _, fun x hx => hcode x (code_b41 x hx)⟩

noncomputable def instrs_b42 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 42)) (π.pc code 107) [0x49, 0x83, 0xBD, 0xC0, 0x00, 0x00, 0x00, 0x00] (o_b42_0 π)
    (.last rmap%[(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 108) [0x78, 0x05] 1 (t_b42 π))

theorem instrs_b42_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b42 place_scanexp) :=
  .cons (instr_b42_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b42 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b42 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 42) (instrs_b42 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbca8 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b42 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 42 (b42 place_scanexp) (instrs_b42 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b42_lockstep cm _, fun x hx => hcode x (code_b42 x hx)⟩

noncomputable def instrs_b43 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 43)) (π.pc code 109) [0x49, 0x83, 0x6D, 0x08, 0x01] 1 (t_b43 π)

theorem instrs_b43_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b43 place_scanexp) :=
  .last (last_b43 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b43 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 43) (instrs_b43 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbcb2 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b43 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 43 (b43 place_scanexp) (instrs_b43 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b43_lockstep cm _, fun x hx => hcode x (code_b43 x hx)⟩

noncomputable def instrs_b44 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 44)) (π.pc code 110) [0x48, 0x89, 0xE8] (o_b44_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 111) [0x48, 0xF7, 0xD8] (o_b44_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 112) [0x45, 0x85, 0xE4] (o_b44_2 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 113) [0x48, 0x0F, 0x45, 0xE8] 1 (t_b44 π))))

theorem instrs_b44_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b44 place_scanexp) :=
  .cons (instr_b44_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b44_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b44_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b44 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b44 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 44) (instrs_b44 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbcb7 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b44 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 44 (b44 place_scanexp) (instrs_b44 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b44_lockstep cm _, fun x hx => hcode x (code_b44 x hx)⟩

noncomputable def instrs_b45 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 45)) (π.pc code 114) [0x5B] (o_b45_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 55), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 115) [0x48, 0x89, 0xE8] (o_b45_1 π)
    (.cons rmap%[(0, 58), (1, 1), (2, 2), (3, 55), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 116) [0x5D] (o_b45_2 π)
    (.cons rmap%[(0, 58), (1, 1), (2, 2), (3, 55), (4, 61), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 117) [0x41, 0x5C] (o_b45_3 π)
    (.cons rmap%[(0, 58), (1, 1), (2, 2), (3, 55), (4, 64), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 118) [0x41, 0x5D] (o_b45_4 π)
    (.cons rmap%[(0, 58), (1, 1), (2, 2), (3, 55), (4, 67), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 119) [0x41, 0x5E] (o_b45_5 π)
    (.last rmap%[(0, 58), (1, 1), (2, 2), (3, 55), (4, 70), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 120) [0xC3] 1 (t_b45 π)))))))

theorem instrs_b45_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scanexp ctx (ir place_scanexp)) blockCode (instrs_b45 place_scanexp) :=
  .cons (instr_b45_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b45_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b45_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b45_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b45_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b45_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b45 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b45 : ∀ x ∈ codeRange (place_scanexp.blockAddr code 45) (instrs_b45 place_scanexp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbcc4 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b45 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) 45 (b45 place_scanexp) (instrs_b45 place_scanexp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b45_lockstep cm _, fun x hx => hcode x (code_b45 x hx)⟩

noncomputable def instrs_from45 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  [instrs_b45 place_scanexp]

theorem blocks_from45 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 45 instrs_from45 :=
  .cons (by kernel_rfl) (block_b45 cm hcode) (.nil (blocks_past place_scanexp))

noncomputable def instrs_from44 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b44 place_scanexp :: instrs_from45

theorem blocks_from44 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 44 instrs_from44 :=
  .cons (by kernel_rfl) (block_b44 cm hcode) (blocks_from45 cm hcode)

noncomputable def instrs_from43 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b43 place_scanexp :: instrs_from44

theorem blocks_from43 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 43 instrs_from43 :=
  .cons (by kernel_rfl) (block_b43 cm hcode) (blocks_from44 cm hcode)

noncomputable def instrs_from42 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b42 place_scanexp :: instrs_from43

theorem blocks_from42 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 42 instrs_from42 :=
  .cons (by kernel_rfl) (block_b42 cm hcode) (blocks_from43 cm hcode)

noncomputable def instrs_from41 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b41 place_scanexp :: instrs_from42

theorem blocks_from41 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 41 instrs_from41 :=
  .cons (by kernel_rfl) (block_b41 cm hcode) (blocks_from42 cm hcode)

noncomputable def instrs_from40 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b40 place_scanexp :: instrs_from41

theorem blocks_from40 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 40 instrs_from40 :=
  .cons (by kernel_rfl) (block_b40 cm hcode) (blocks_from41 cm hcode)

noncomputable def instrs_from39 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b39 place_scanexp :: instrs_from40

theorem blocks_from39 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 39 instrs_from39 :=
  .cons (by kernel_rfl) (block_b39 cm hcode) (blocks_from40 cm hcode)

noncomputable def instrs_from38 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b38 place_scanexp :: instrs_from39

theorem blocks_from38 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 38 instrs_from38 :=
  .cons (by kernel_rfl) (block_b38 cm hcode) (blocks_from39 cm hcode)

noncomputable def instrs_from37 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b37 place_scanexp :: instrs_from38

theorem blocks_from37 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 37 instrs_from37 :=
  .cons (by kernel_rfl) (block_b37 cm hcode) (blocks_from38 cm hcode)

noncomputable def instrs_from36 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b36 place_scanexp :: instrs_from37

theorem blocks_from36 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 36 instrs_from36 :=
  .cons (by kernel_rfl) (block_b36 cm hcode) (blocks_from37 cm hcode)

noncomputable def instrs_from35 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b35 place_scanexp :: instrs_from36

theorem blocks_from35 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 35 instrs_from35 :=
  .cons (by kernel_rfl) (block_b35 cm hcode) (blocks_from36 cm hcode)

noncomputable def instrs_from34 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b34 place_scanexp :: instrs_from35

theorem blocks_from34 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 34 instrs_from34 :=
  .cons (by kernel_rfl) (block_b34 cm hcode) (blocks_from35 cm hcode)

noncomputable def instrs_from33 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b33 place_scanexp :: instrs_from34

theorem blocks_from33 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 33 instrs_from33 :=
  .cons (by kernel_rfl) (block_b33 cm hcode) (blocks_from34 cm hcode)

noncomputable def instrs_from32 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b32 place_scanexp :: instrs_from33

theorem blocks_from32 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 32 instrs_from32 :=
  .cons (by kernel_rfl) (block_b32 cm hcode) (blocks_from33 cm hcode)

noncomputable def instrs_from31 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b31 place_scanexp :: instrs_from32

theorem blocks_from31 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 31 instrs_from31 :=
  .cons (by kernel_rfl) (block_b31 cm hcode) (blocks_from32 cm hcode)

noncomputable def instrs_from30 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b30 place_scanexp :: instrs_from31

theorem blocks_from30 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 30 instrs_from30 :=
  .cons (by kernel_rfl) (block_b30 cm hcode) (blocks_from31 cm hcode)

noncomputable def instrs_from29 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b29 place_scanexp :: instrs_from30

theorem blocks_from29 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 29 instrs_from29 :=
  .cons (by kernel_rfl) (block_b29 cm hcode) (blocks_from30 cm hcode)

noncomputable def instrs_from28 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b28 place_scanexp :: instrs_from29

theorem blocks_from28 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 28 instrs_from28 :=
  .cons (by kernel_rfl) (block_b28 cm hcode) (blocks_from29 cm hcode)

noncomputable def instrs_from27 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b27 place_scanexp :: instrs_from28

theorem blocks_from27 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 27 instrs_from27 :=
  .cons (by kernel_rfl) (block_b27 cm hcode) (blocks_from28 cm hcode)

noncomputable def instrs_from26 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b26 place_scanexp :: instrs_from27

theorem blocks_from26 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 26 instrs_from26 :=
  .cons (by kernel_rfl) (block_b26 cm hcode) (blocks_from27 cm hcode)

noncomputable def instrs_from25 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b25 place_scanexp :: instrs_from26

theorem blocks_from25 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 25 instrs_from25 :=
  .cons (by kernel_rfl) (block_b25 cm hcode) (blocks_from26 cm hcode)

noncomputable def instrs_from24 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b24 place_scanexp :: instrs_from25

theorem blocks_from24 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 24 instrs_from24 :=
  .cons (by kernel_rfl) (block_b24 cm hcode) (blocks_from25 cm hcode)

noncomputable def instrs_from23 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b23 place_scanexp :: instrs_from24

theorem blocks_from23 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 23 instrs_from23 :=
  .cons (by kernel_rfl) (block_b23 cm hcode) (blocks_from24 cm hcode)

noncomputable def instrs_from22 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b22 place_scanexp :: instrs_from23

theorem blocks_from22 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 22 instrs_from22 :=
  .cons (by kernel_rfl) (block_b22 cm hcode) (blocks_from23 cm hcode)

noncomputable def instrs_from21 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b21 place_scanexp :: instrs_from22

theorem blocks_from21 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 21 instrs_from21 :=
  .cons (by kernel_rfl) (block_b21 cm hcode) (blocks_from22 cm hcode)

noncomputable def instrs_from20 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b20 place_scanexp :: instrs_from21

theorem blocks_from20 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 20 instrs_from20 :=
  .cons (by kernel_rfl) (block_b20 cm hcode) (blocks_from21 cm hcode)

noncomputable def instrs_from19 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b19 place_scanexp :: instrs_from20

theorem blocks_from19 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 19 instrs_from19 :=
  .cons (by kernel_rfl) (block_b19 cm hcode) (blocks_from20 cm hcode)

noncomputable def instrs_from18 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b18 place_scanexp :: instrs_from19

theorem blocks_from18 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 18 instrs_from18 :=
  .cons (by kernel_rfl) (block_b18 cm hcode) (blocks_from19 cm hcode)

noncomputable def instrs_from17 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b17 place_scanexp :: instrs_from18

theorem blocks_from17 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 17 instrs_from17 :=
  .cons (by kernel_rfl) (block_b17 cm hcode) (blocks_from18 cm hcode)

noncomputable def instrs_from16 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b16 place_scanexp :: instrs_from17

theorem blocks_from16 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 16 instrs_from16 :=
  .cons (by kernel_rfl) (block_b16 cm hcode) (blocks_from17 cm hcode)

noncomputable def instrs_from15 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b15 place_scanexp :: instrs_from16

theorem blocks_from15 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 15 instrs_from15 :=
  .cons (by kernel_rfl) (block_b15 cm hcode) (blocks_from16 cm hcode)

noncomputable def instrs_from14 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b14 place_scanexp :: instrs_from15

theorem blocks_from14 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 14 instrs_from14 :=
  .cons (by kernel_rfl) (block_b14 cm hcode) (blocks_from15 cm hcode)

noncomputable def instrs_from13 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b13 place_scanexp :: instrs_from14

theorem blocks_from13 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 13 instrs_from13 :=
  .cons (by kernel_rfl) (block_b13 cm hcode) (blocks_from14 cm hcode)

noncomputable def instrs_from12 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b12 place_scanexp :: instrs_from13

theorem blocks_from12 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 12 instrs_from12 :=
  .cons (by kernel_rfl) (block_b12 cm hcode) (blocks_from13 cm hcode)

noncomputable def instrs_from11 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b11 place_scanexp :: instrs_from12

theorem blocks_from11 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 11 instrs_from11 :=
  .cons (by kernel_rfl) (block_b11 cm hcode) (blocks_from12 cm hcode)

noncomputable def instrs_from10 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b10 place_scanexp :: instrs_from11

theorem blocks_from10 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 10 instrs_from10 :=
  .cons (by kernel_rfl) (block_b10 cm hcode) (blocks_from11 cm hcode)

noncomputable def instrs_from9 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b9 place_scanexp :: instrs_from10

theorem blocks_from9 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 9 instrs_from9 :=
  .cons (by kernel_rfl) (block_b9 cm hcode) (blocks_from10 cm hcode)

noncomputable def instrs_from8 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b8 place_scanexp :: instrs_from9

theorem blocks_from8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 8 instrs_from8 :=
  .cons (by kernel_rfl) (block_b8 cm hcode) (blocks_from9 cm hcode)

noncomputable def instrs_from7 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b7 place_scanexp :: instrs_from8

theorem blocks_from7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 7 instrs_from7 :=
  .cons (by kernel_rfl) (block_b7 cm hcode) (blocks_from8 cm hcode)

noncomputable def instrs_from6 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b6 place_scanexp :: instrs_from7

theorem blocks_from6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 6 instrs_from6 :=
  .cons (by kernel_rfl) (block_b6 cm hcode) (blocks_from7 cm hcode)

noncomputable def instrs_from5 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b5 place_scanexp :: instrs_from6

theorem blocks_from5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 5 instrs_from5 :=
  .cons (by kernel_rfl) (block_b5 cm hcode) (blocks_from6 cm hcode)

noncomputable def instrs_from4 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b4 place_scanexp :: instrs_from5

theorem blocks_from4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 4 instrs_from4 :=
  .cons (by kernel_rfl) (block_b4 cm hcode) (blocks_from5 cm hcode)

noncomputable def instrs_from3 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b3 place_scanexp :: instrs_from4

theorem blocks_from3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 3 instrs_from3 :=
  .cons (by kernel_rfl) (block_b3 cm hcode) (blocks_from4 cm hcode)

noncomputable def instrs_from2 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b2 place_scanexp :: instrs_from3

theorem blocks_from2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 2 instrs_from2 :=
  .cons (by kernel_rfl) (block_b2 cm hcode) (blocks_from3 cm hcode)

noncomputable def instrs_from1 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b1 place_scanexp :: instrs_from2

theorem blocks_from1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 1 instrs_from1 :=
  .cons (by kernel_rfl) (block_b1 cm hcode) (blocks_from2 cm hcode)

noncomputable def instrs_from0 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b0 place_scanexp :: instrs_from1

theorem blocks_from0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scanexp ctx (ir place_scanexp) 0 instrs_from0 :=
  .cons (by kernel_rfl) (block_b0 cm hcode) (blocks_from1 cm hcode)

noncomputable def funcInstrs (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs engineMachine cm code place_scanexp ctx (ir place_scanexp) :=
  .ofBlocks (blocks_from0 cm hcode) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.scanexp
