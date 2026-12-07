/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.__qsort_r
import ProvableZdr.Llama2c.Img.Fn.__qsort_r.Instrs.Part1
import ProvableZdr.Llama2c.Img.Fn.__qsort_r.Instrs.Part2
import ProvableZdr.Llama2c.Img.Fn.__qsort_r.Instrs.Part3
import ProvableZdr.Llama2c.Img.Fn.__qsort_r.Instrs.Part4
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Bsf
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.MovapsStore
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Not
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Punpcklqdq
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shld
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Shrd
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.__qsort_r

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def instrs_b0 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x41, 0x57] (o_b0_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) [0x48, 0x0F, 0xAF, 0xF2] (o_b0_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) [0x41, 0x56] (o_b0_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 3) [0x41, 0x55] (o_b0_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 4) [0x41, 0x54] (o_b0_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 5) [0x55] (o_b0_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 65), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 6) [0x53] (o_b0_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 7) [0x48, 0x81, 0xEC, 0x48, 0x03, 0x00, 0x00] (o_b0_7 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 8) [0x48, 0x89, 0x4C, 0x24, 0x08] (o_b0_8 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 9) [0x4C, 0x89, 0x44, 0x24, 0x10] (o_b0_9 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 10) [0x48, 0x85, 0xF6] (o_b0_10 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 11) [0x0F, 0x84, 0x1F, 0x03, 0x00, 0x00] 1 (t_b0 π))))))))))))

theorem instrs_b0_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b0 place___qsort_r) :=
  .cons (instr_b0_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_10 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b0 cm blockCode) (List.cons_ne_nil _ _))))))))))))

theorem code_b0 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 0) (instrs_b0 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf620 40 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 0 (b0 place___qsort_r) (instrs_b0 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep cm _, fun x hx => hcode x (code_b0 x hx)⟩

noncomputable def instrs_b1 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 1)) (π.pc code 12) [0x66, 0x48, 0x0F, 0x6E, 0xC2] (o_b1_0 π)
    (.cons rmap%[(2, 2), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 13) [0x48, 0x89, 0xF0] (o_b1_1 π)
    (.cons rmap%[(0, 57), (2, 2), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 14) [0x49, 0x89, 0xD6] (o_b1_2 π)
    (.cons rmap%[(0, 57), (2, 2), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (14, 59), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 15) [0x48, 0x29, 0xD0] (o_b1_3 π)
    (.cons rmap%[(0, 61), (2, 2), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (14, 59), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 16) [0x66, 0x0F, 0x6C, 0xC0] (o_b1_4 π)
    (.cons rmap%[(0, 61), (2, 2), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 17) [0x48, 0x8D, 0x54, 0x24, 0x50] (o_b1_5 π)
    (.cons rmap%[(0, 61), (2, 65), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 18) [0x4D, 0x89, 0xF0] (o_b1_6 π)
    (.cons rmap%[(0, 61), (2, 65), (4, 4), (6, 6), (7, 7), (8, 67), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 19) [0x48, 0x8D, 0x2C, 0x07] (o_b1_7 π)
    (.cons rmap%[(0, 61), (2, 65), (4, 4), (5, 69), (6, 6), (7, 7), (8, 67), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 20) [0x0F, 0x29, 0x44, 0x24, 0x40] (o_b1_8 π)
    (.cons rmap%[(0, 61), (2, 65), (4, 4), (5, 69), (6, 6), (7, 7), (8, 67), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 21) [0x4C, 0x89, 0xF0] (o_b1_9 π)
    (.cons rmap%[(0, 72), (2, 65), (4, 4), (5, 69), (6, 6), (7, 7), (8, 67), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 22) [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b1_10 π)
    (.last rmap%[(0, 72), (2, 65), (4, 4), (5, 69), (6, 6), (7, 7), (8, 67), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 23) [0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00] 1 (t_b1 π))))))))))))

theorem instrs_b1_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b1 place___qsort_r) :=
  .cons (instr_b1_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_10 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b1 cm blockCode) (List.cons_ne_nil _ _))))))))))))

theorem code_b1 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 1) (instrs_b1 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf648 56 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 1 (b1 place___qsort_r) (instrs_b1 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b1_lockstep cm _, fun x hx => hcode x (code_b1 x hx)⟩

noncomputable def instrs_b2 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 2)) (π.pc code 24) [0x48, 0x89, 0xC1] (o_b2_0 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 25) [0x49, 0x8D, 0x04, 0x06] (o_b2_1 π)
    (.cons rmap%[(0, 57), (1, 55), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 26) [0x48, 0x83, 0xC2, 0x08] (o_b2_2 π)
    (.cons rmap%[(0, 57), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 27) [0x4C, 0x01, 0xC0] (o_b2_3 π)
    (.cons rmap%[(0, 61), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 28) [0x49, 0x89, 0xC8] (o_b2_4 π)
    (.cons rmap%[(0, 61), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 63), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 29) [0x48, 0x89, 0x42, 0xF8] (o_b2_5 π)
    (.cons rmap%[(0, 61), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 63), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 30) [0x48, 0x39, 0xF0] (o_b2_6 π)
    (.last rmap%[(0, 61), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 63), (11, 11), (12, 12), (14, 14), (16, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 31) [0x72, 0xE6] 1 (t_b2 π))))))))

theorem instrs_b2_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b2 place___qsort_r) :=
  .cons (instr_b2_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b2 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b2 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 2) (instrs_b2 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf680 26 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 2 (b2 place___qsort_r) (instrs_b2 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b2_lockstep cm _, fun x hx => hcode x (code_b2 x hx)⟩

noncomputable def instrs_b3 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 3)) (π.pc code 32) [0x48, 0x8D, 0x44, 0x24, 0x30] (o_b3_0 π)
    (.cons rmap%[(0, 55), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 33) [0x45, 0x31, 0xED] (o_b3_1 π)
    (.cons rmap%[(0, 55), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (13, 57), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 34) [0xBB, 0x01, 0x00, 0x00, 0x00] (o_b3_2 π)
    (.cons rmap%[(0, 55), (3, 59), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (13, 57), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 35) [0x41, 0xBA, 0x01, 0x00, 0x00, 0x00] (o_b3_3 π)
    (.cons rmap%[(0, 55), (3, 59), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 57), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 36) [0x48, 0x89, 0x44, 0x24, 0x18] (o_b3_4 π)
    (.cons rmap%[(0, 55), (3, 59), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 57), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 37) [0x4C, 0x8D, 0x7C, 0x24, 0x40] (o_b3_5 π)
    (.last rmap%[(0, 55), (3, 59), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 57), (14, 14), (15, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 38) [0xEB, 0x68] 1 (t_b3 π)))))))

theorem instrs_b3_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b3 place___qsort_r) :=
  .cons (instr_b3_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b3 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b3 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 3) (instrs_b3 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf69a 31 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 3 (b3 place___qsort_r) (instrs_b3 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b3_lockstep cm _, fun x hx => hcode x (code_b3 x hx)⟩

noncomputable def instrs_b4 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 4)) (π.pc code 39) [0x48, 0x8B, 0x4C, 0x24, 0x10] (o_b4_0 π)
    (.cons rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 40) [0x48, 0x8B, 0x54, 0x24, 0x08] (o_b4_1 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 41) [0x45, 0x89, 0xD0] (o_b4_2 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 42) [0x4D, 0x89, 0xF9] (o_b4_3 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 43) [0x4C, 0x89, 0xF6] (o_b4_4 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 44) [0x44, 0x89, 0x54, 0x24, 0x2C] (o_b4_5 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 45) [0x48, 0x89, 0x7C, 0x24, 0x20] (o_b4_6 π)
    (.last rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 46) [0xE8, 0x54, 0xFC, 0xFF, 0xFF] 1 (t_b4 π))))))))

theorem instrs_b4_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b4 place___qsort_r) :=
  .cons (instr_b4_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b4 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b4 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 4) (instrs_b4 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf6b9 34 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 4 (b4 place___qsort_r) (instrs_b4 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b4_lockstep cm _, fun x hx => hcode x (code_b4 x hx)⟩

noncomputable def instrs_b5 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 5)) (π.pc code 47) [0x44, 0x8B, 0x54, 0x24, 0x2C] (o_b5_0 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 48) [0x48, 0x8B, 0x7C, 0x24, 0x20] (o_b5_1 π)
    (.last rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 57), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 49) [0xE9, 0xA1, 0x00, 0x00, 0x00] 1 (t_b5 π)))

theorem instrs_b5_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b5 place___qsort_r) :=
  .cons (instr_b5_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b5 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b5 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 5) (instrs_b5 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf6db 15 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 5 (b5 place___qsort_r) (instrs_b5 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b5_lockstep cm _, fun x hx => hcode x (code_b5 x hx)⟩

noncomputable def instrs_b6 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 6)) (π.pc code 50) [0x41, 0x83, 0xFC, 0x3F] (o_b6_0 π)
    (.last rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 51) [0x0F, 0x8F, 0xFE, 0x00, 0x00, 0x00] 1 (t_b6 π))

theorem instrs_b6_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b6 place___qsort_r) :=
  .cons (instr_b6_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b6 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b6 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 6) (instrs_b6 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf6ea 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 6 (b6 place___qsort_r) (instrs_b6 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b6_lockstep cm _, fun x hx => hcode x (code_b6 x hx)⟩

noncomputable def instrs_b7 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 7)) (π.pc code 52) [0xB9, 0x40, 0x00, 0x00, 0x00] (o_b7_0 π)
    (.cons rmap%[(1, 55), (3, 3), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 53) [0x48, 0x89, 0xDA] (o_b7_1 π)
    (.cons rmap%[(1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 54) [0x4C, 0x89, 0xE8] (o_b7_2 π)
    (.cons rmap%[(0, 59), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 55) [0x41, 0xBA, 0x01, 0x00, 0x00, 0x00] (o_b7_3 π)
    (.cons rmap%[(0, 59), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 56) [0x44, 0x29, 0xE1] (o_b7_4 π)
    (.cons rmap%[(0, 59), (1, 63), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 57) [0x48, 0xD3, 0xEA] (o_b7_5 π)
    (.cons rmap%[(0, 59), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 58) [0x44, 0x89, 0xE1] (o_b7_6 π)
    (.cons rmap%[(0, 59), (1, 67), (2, 65), (3, 3), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 59) [0x48, 0xD3, 0xE0] (o_b7_7 π)
    (.cons rmap%[(0, 69), (1, 67), (2, 65), (3, 3), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 60) [0x48, 0xD3, 0xE3] (o_b7_8 π)
    (.cons rmap%[(0, 69), (1, 67), (2, 65), (3, 71), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 61) [0x48, 0x09, 0xD0] (o_b7_9 π)
    (.cons rmap%[(0, 73), (1, 67), (2, 65), (3, 71), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 62) [0x48, 0x83, 0xCB, 0x01] (o_b7_10 π)
    (.last rmap%[(0, 73), (1, 67), (2, 65), (3, 75), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 63) [0x49, 0x89, 0xC5] 1 (t_b7 π))))))))))))

theorem instrs_b7_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b7 place___qsort_r) :=
  .cons (instr_b7_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_10 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b7 cm blockCode) (List.cons_ne_nil _ _))))))))))))

theorem code_b7 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 7) (instrs_b7 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf6f4 42 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 7 (b7 place___qsort_r) (instrs_b7 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b7_lockstep cm _, fun x hx => hcode x (code_b7 x hx)⟩

noncomputable def instrs_b8 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 8)) (π.pc code 64) [0x4C, 0x01, 0xF7] 1 (t_b8 π)

theorem instrs_b8_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b8 place___qsort_r) :=
  .last (last_b8 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b8 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 8) (instrs_b8 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf71e 3 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 8 (b8 place___qsort_r) (instrs_b8 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b8_lockstep cm _, fun x hx => hcode x (code_b8 x hx)⟩

noncomputable def instrs_b9 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 9)) (π.pc code 65) [0x48, 0x39, 0xEF] (o_b9_0 π)
    (.last rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 66) [0x0F, 0x83, 0xE9, 0x00, 0x00, 0x00] 1 (t_b9 π))

theorem instrs_b9_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b9 place___qsort_r) :=
  .cons (instr_b9_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b9 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b9 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 9) (instrs_b9 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf721 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b9 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 9 (b9 place___qsort_r) (instrs_b9 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b9_lockstep cm _, fun x hx => hcode x (code_b9 x hx)⟩

noncomputable def instrs_b10 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 10)) (π.pc code 67) [0x48, 0x89, 0xDA] (o_b10_0 π)
    (.cons rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 68) [0x48, 0xF7, 0xD2] (o_b10_1 π)
    (.cons rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 69) [0x83, 0xE2, 0x03] (o_b10_2 π)
    (.last rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 70) [0x74, 0x75] 1 (t_b10 π))))

theorem instrs_b10_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b10 place___qsort_r) :=
  .cons (instr_b10_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b10 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b10 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 10) (instrs_b10 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf72a 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b10 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 10 (b10 place___qsort_r) (instrs_b10 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b10_lockstep cm _, fun x hx => hcode x (code_b10 x hx)⟩

noncomputable def instrs_b11 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 11)) (π.pc code 71) [0x45, 0x8D, 0x62, 0xFF] (o_b11_0 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 72) [0x48, 0x89, 0xEA] (o_b11_1 π)
    (.cons rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 73) [0x49, 0x63, 0xCC] (o_b11_2 π)
    (.cons rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 74) [0x48, 0x29, 0xFA] (o_b11_3 π)
    (.cons rmap%[(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 75) [0x48, 0x39, 0x54, 0xCC, 0x40] (o_b11_4 π)
    (.last rmap%[(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 76) [0x0F, 0x82, 0x6C, 0xFF, 0xFF, 0xFF] 1 (t_b11 π))))))

theorem instrs_b11_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b11 place___qsort_r) :=
  .cons (instr_b11_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b11_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b11_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b11_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b11_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b11 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b11 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 11) (instrs_b11 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf735 24 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b11 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 11 (b11 place___qsort_r) (instrs_b11 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b11_lockstep cm _, fun x hx => hcode x (code_b11 x hx)⟩

noncomputable def instrs_b12 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 12)) (π.pc code 77) [0x48, 0x89, 0x5C, 0x24, 0x30] (o_b12_0 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 78) [0x45, 0x89, 0xD1] (o_b12_1 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 79) [0x4C, 0x89, 0xF6] (o_b12_2 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 80) [0x4C, 0x89, 0x6C, 0x24, 0x38] (o_b12_3 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 81) [0x41, 0x57] (o_b12_4 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 61), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 82) [0x6A, 0x00] (o_b12_5 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 83) [0x4C, 0x8B, 0x44, 0x24, 0x28] (o_b12_6 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 84) [0x48, 0x8B, 0x4C, 0x24, 0x20] (o_b12_7 π)
    (.cons rmap%[(0, 0), (1, 67), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 85) [0x48, 0x8B, 0x54, 0x24, 0x18] (o_b12_8 π)
    (.cons rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 86) [0x44, 0x89, 0x54, 0x24, 0x3C] (o_b12_9 π)
    (.cons rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 87) [0x48, 0x89, 0x7C, 0x24, 0x30] (o_b12_10 π)
    (.last rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 88) [0xE8, 0x8B, 0xFC, 0xFF, 0xFF] 1 (t_b12 π))))))))))))

theorem instrs_b12_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b12 place___qsort_r) :=
  .cons (instr_b12_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b12_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b12_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b12_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b12_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b12_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b12_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b12_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b12_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b12_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b12_10 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b12 cm blockCode) (List.cons_ne_nil _ _))))))))))))

theorem code_b12 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 12) (instrs_b12 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf74d 50 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b12 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 12 (b12 place___qsort_r) (instrs_b12 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b12_lockstep cm _, fun x hx => hcode x (code_b12 x hx)⟩

noncomputable def instrs_b13 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 13)) (π.pc code 89) [0x59] (o_b13_0 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 55), (5, 5), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 90) [0x5E] (o_b13_1 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 57), (5, 5), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 91) [0x48, 0x8B, 0x7C, 0x24, 0x20] (o_b13_2 π)
    (.last rmap%[(0, 0), (3, 3), (4, 57), (5, 5), (7, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 92) [0x44, 0x8B, 0x54, 0x24, 0x2C] 1 (t_b13 π))))

theorem instrs_b13_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b13 place___qsort_r) :=
  .cons (instr_b13_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b13_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b13_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b13 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b13 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 13) (instrs_b13 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf77f 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b13 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 13 (b13 place___qsort_r) (instrs_b13 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b13_lockstep cm _, fun x hx => hcode x (code_b13 x hx)⟩

noncomputable def instrs_b14 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 14)) (π.pc code 93) [0x41, 0x83, 0xFA, 0x01] (o_b14_0 π)
    (.last rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 94) [0x0F, 0x85, 0x55, 0xFF, 0xFF, 0xFF] 1 (t_b14 π))

theorem instrs_b14_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b14 place___qsort_r) :=
  .cons (instr_b14_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b14 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b14 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 14) (instrs_b14 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf78b 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b14 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 14 (b14 place___qsort_r) (instrs_b14 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b14_lockstep cm _, fun x hx => hcode x (code_b14 x hx)⟩

noncomputable def instrs_b15 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 15)) (π.pc code 95) [0x4C, 0x01, 0xF7] (o_b15_0 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 96) [0x49, 0x0F, 0xA4, 0xDD, 0x01] (o_b15_1 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 97) [0x45, 0x31, 0xD2] (o_b15_2 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (10, 59), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 98) [0x48, 0x8D, 0x5C, 0x1B, 0x01] (o_b15_3 π)
    (.cons rmap%[(0, 0), (3, 61), (4, 4), (5, 5), (7, 55), (10, 59), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 99) [0x48, 0x39, 0xEF] (o_b15_4 π)
    (.last rmap%[(0, 0), (3, 61), (4, 4), (5, 5), (7, 55), (10, 59), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 100) [0x73, 0x69] 1 (t_b15 π))))))

theorem instrs_b15_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b15 place___qsort_r) :=
  .cons (instr_b15_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b15 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b15 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 15) (instrs_b15 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf795 21 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b15 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 15 (b15 place___qsort_r) (instrs_b15 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b15_lockstep cm _, fun x hx => hcode x (code_b15 x hx)⟩

noncomputable def instrs_b16 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 16)) (π.pc code 101) [0x48, 0x8B, 0x54, 0x24, 0x08] (o_b16_0 π)
    (.cons rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 102) [0x48, 0x8B, 0x4C, 0x24, 0x10] (o_b16_1 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 103) [0x45, 0x89, 0xD0] (o_b16_2 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 104) [0x4D, 0x89, 0xF9] (o_b16_3 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 105) [0x4C, 0x89, 0xF6] (o_b16_4 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 106) [0x44, 0x89, 0x54, 0x24, 0x2C] (o_b16_5 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 107) [0x48, 0x89, 0x7C, 0x24, 0x20] (o_b16_6 π)
    (.last rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 108) [0xE8, 0x63, 0xFB, 0xFF, 0xFF] 1 (t_b16 π))))))))

theorem instrs_b16_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b16 place___qsort_r) :=
  .cons (instr_b16_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b16_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b16_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b16_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b16_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b16_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b16_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b16 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b16 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 16) (instrs_b16 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf7aa 34 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b16 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 16 (b16 place___qsort_r) (instrs_b16 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b16_lockstep cm _, fun x hx => hcode x (code_b16 x hx)⟩

noncomputable def instrs_b17 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 17)) (π.pc code 109) [0x4C, 0x89, 0xEA] (o_b17_0 π)
    (.cons rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 110) [0x44, 0x8B, 0x54, 0x24, 0x2C] (o_b17_1 π)
    (.cons rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 111) [0x48, 0x8B, 0x7C, 0x24, 0x20] (o_b17_2 π)
    (.cons rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 59), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 112) [0x48, 0x0F, 0xA4, 0xDA, 0x3E] (o_b17_3 π)
    (.cons rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (7, 59), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 113) [0x49, 0xC1, 0xED, 0x02] (o_b17_4 π)
    (.cons rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (7, 59), (10, 57), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 114) [0x48, 0x89, 0xD3] (o_b17_5 π)
    (.cons rmap%[(0, 0), (2, 61), (3, 65), (4, 4), (5, 5), (7, 59), (10, 57), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 115) [0x41, 0x83, 0xC2, 0x02] (o_b17_6 π)
    (.cons rmap%[(0, 0), (2, 61), (3, 65), (4, 4), (5, 5), (7, 59), (10, 67), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 116) [0x48, 0x83, 0xCB, 0x01] (o_b17_7 π)
    (.last rmap%[(0, 0), (2, 61), (3, 69), (4, 4), (5, 5), (7, 59), (10, 67), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 117) [0xE9, 0x2C, 0xFF, 0xFF, 0xFF] 1 (t_b17 π)))))))))

theorem instrs_b17_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b17 place___qsort_r) :=
  .cons (instr_b17_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b17 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b17 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 17) (instrs_b17 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf7cc 38 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b17 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 17 (b17 place___qsort_r) (instrs_b17 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b17_lockstep cm _, fun x hx => hcode x (code_b17 x hx)⟩

noncomputable def instrs_b18 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 18)) (π.pc code 118) [0x41, 0x8D, 0x4A, 0xBF] (o_b18_0 π)
    (.cons rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 119) [0x4C, 0x01, 0xF7] (o_b18_1 π)
    (.cons rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (7, 57), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 120) [0x41, 0xBA, 0x01, 0x00, 0x00, 0x00] (o_b18_2 π)
    (.cons rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 121) [0x48, 0xD3, 0xE3] (o_b18_3 π)
    (.cons rmap%[(0, 0), (1, 55), (3, 61), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 122) [0x49, 0x89, 0xDD] (o_b18_4 π)
    (.cons rmap%[(0, 0), (1, 55), (3, 61), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 123) [0xBB, 0x01, 0x00, 0x00, 0x00] (o_b18_5 π)
    (.cons rmap%[(0, 0), (1, 55), (3, 65), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 124) [0x48, 0x39, 0xEF] (o_b18_6 π)
    (.last rmap%[(0, 0), (1, 55), (3, 65), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (16, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 125) [0x0F, 0x82, 0x22, 0xFF, 0xFF, 0xFF] 1 (t_b18 π))))))))

theorem instrs_b18_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b18 place___qsort_r) :=
  .cons (instr_b18_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b18_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b18_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b18_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b18_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b18_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b18_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b18 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b18 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 18) (instrs_b18 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf7f2 33 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b18 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 18 (b18 place___qsort_r) (instrs_b18 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b18_lockstep cm _, fun x hx => hcode x (code_b18 x hx)⟩

noncomputable def instrs_b19 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 19)) (π.pc code 126) [0x48, 0x89, 0x5C, 0x24, 0x30] (o_b19_0 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 127) [0x45, 0x89, 0xD1] (o_b19_1 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 128) [0x4C, 0x89, 0xF6] (o_b19_2 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 129) [0x4C, 0x89, 0x6C, 0x24, 0x38] (o_b19_3 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 130) [0x41, 0x57] (o_b19_4 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 61), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 131) [0x6A, 0x00] (o_b19_5 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 132) [0x4C, 0x8B, 0x44, 0x24, 0x28] (o_b19_6 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 133) [0x48, 0x8B, 0x4C, 0x24, 0x20] (o_b19_7 π)
    (.cons rmap%[(0, 0), (1, 67), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 134) [0x48, 0x8B, 0x54, 0x24, 0x18] (o_b19_8 π)
    (.cons rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 135) [0x44, 0x89, 0x54, 0x24, 0x3C] (o_b19_9 π)
    (.cons rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 136) [0x48, 0x89, 0x7C, 0x24, 0x30] (o_b19_10 π)
    (.last rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 137) [0xE8, 0xC5, 0xFB, 0xFF, 0xFF] 1 (t_b19 π))))))))))))

theorem instrs_b19_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b19 place___qsort_r) :=
  .cons (instr_b19_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b19_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b19_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b19_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b19_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b19_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b19_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b19_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b19_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b19_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b19_10 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b19 cm blockCode) (List.cons_ne_nil _ _))))))))))))

theorem code_b19 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 19) (instrs_b19 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf813 50 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b19 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 19 (b19 place___qsort_r) (instrs_b19 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b19_lockstep cm _, fun x hx => hcode x (code_b19 x hx)⟩

noncomputable def instrs_b20 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 20)) (π.pc code 138) [0x58] (o_b20_0 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 56), (6, 6), (8, 8), (9, 9), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 139) [0x5A] (o_b20_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 59), (6, 6), (8, 8), (9, 9), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 140) [0x48, 0x8B, 0x7C, 0x24, 0x20] (o_b20_2 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 59), (6, 6), (7, 61), (8, 8), (9, 9), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 141) [0x44, 0x8B, 0x54, 0x24, 0x2C] (o_b20_3 π)
    (.last rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 59), (6, 6), (7, 61), (8, 8), (9, 9), (10, 63), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 142) [0xE9, 0x3E, 0x01, 0x00, 0x00] 1 (t_b20 π)))))

theorem instrs_b20_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b20 place___qsort_r) :=
  .cons (instr_b20_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b20 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b20 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 20) (instrs_b20 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf845 17 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b20 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 20 (b20 place___qsort_r) (instrs_b20 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b20_lockstep cm _, fun x hx => hcode x (code_b20 x hx)⟩

noncomputable def instrs_b21 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 21)) (π.pc code 143) [0x41, 0x89, 0xEA] (o_b21_0 π)
    (.last rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 144) [0x4C, 0x89, 0xE7] 1 (t_b21 π))

theorem instrs_b21_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b21 place___qsort_r) :=
  .cons (instr_b21_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b21 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b21 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 21) (instrs_b21 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf856 6 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b21 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 21 (b21 place___qsort_r) (instrs_b21 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b21_lockstep cm _, fun x hx => hcode x (code_b21 x hx)⟩

noncomputable def instrs_b22 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 22)) (π.pc code 145) [0x41, 0x83, 0xFA, 0x01] (o_b22_0 π)
    (.last rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 146) [0x0F, 0x8E, 0xBE, 0x00, 0x00, 0x00] 1 (t_b22 π))

theorem instrs_b22_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b22 place___qsort_r) :=
  .cons (instr_b22_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b22 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b22 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 22) (instrs_b22 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf85c 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b22 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 22 (b22 place___qsort_r) (instrs_b22 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b22_lockstep cm _, fun x hx => hcode x (code_b22 x hx)⟩

noncomputable def instrs_b23 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 23)) (π.pc code 147) [0x48, 0x89, 0xDA] (o_b23_0 π)
    (.cons rmap%[(2, 55), (3, 3), (4, 4), (7, 7), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 148) [0x48, 0xC1, 0xE3, 0x02] (o_b23_1 π)
    (.cons rmap%[(2, 55), (3, 57), (4, 4), (7, 7), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 149) [0x41, 0x8D, 0x6A, 0xFE] (o_b23_2 π)
    (.cons rmap%[(2, 55), (3, 57), (4, 4), (5, 59), (7, 7), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 150) [0x45, 0x8D, 0x4A, 0xFF] (o_b23_3 π)
    (.cons rmap%[(2, 55), (3, 57), (4, 4), (5, 59), (7, 7), (9, 61), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 151) [0x4C, 0x0F, 0xAC, 0xEA, 0x3E] (o_b23_4 π)
    (.cons rmap%[(2, 63), (3, 57), (4, 4), (5, 59), (7, 7), (9, 61), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 152) [0x48, 0xD1, 0xEB] (o_b23_5 π)
    (.cons rmap%[(2, 63), (3, 65), (4, 4), (5, 59), (7, 7), (9, 61), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 153) [0x49, 0x89, 0xFC] (o_b23_6 π)
    (.cons rmap%[(2, 63), (3, 65), (4, 4), (5, 59), (7, 7), (9, 61), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 154) [0x4C, 0x89, 0xF6] (o_b23_7 π)
    (.cons rmap%[(2, 63), (3, 65), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 155) [0x49, 0x89, 0xD5] (o_b23_8 π)
    (.cons rmap%[(2, 63), (3, 65), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 67), (13, 71), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 156) [0x48, 0x83, 0xF3, 0x03] (o_b23_9 π)
    (.cons rmap%[(2, 63), (3, 73), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 67), (13, 71), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 157) [0x48, 0xC1, 0xE2, 0x3F] (o_b23_10 π)
    (.cons rmap%[(2, 75), (3, 73), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 67), (13, 71), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 158) [0x4D, 0x29, 0xF4] (o_b23_11 π)
    (.cons rmap%[(2, 75), (3, 73), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 77), (13, 71), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 159) [0x48, 0x09, 0xD3] (o_b23_12 π)
    (.last rmap%[(2, 75), (3, 79), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 77), (13, 71), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 160) [0x48, 0x63, 0xD5] 1 (t_b23 π))))))))))))))

theorem instrs_b23_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b23 place___qsort_r) :=
  .cons (instr_b23_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_11 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_12 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b23 cm blockCode) (List.cons_ne_nil _ _))))))))))))))

theorem code_b23 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 23) (instrs_b23 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf866 49 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b23 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 23 (b23 place___qsort_r) (instrs_b23 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b23_lockstep cm _, fun x hx => hcode x (code_b23 x hx)⟩

noncomputable def instrs_b24 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 24)) (π.pc code 161) [0x48, 0x8B, 0x44, 0xD4, 0x40] (o_b24_0 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 162) [0x4C, 0x89, 0xEA] (o_b24_1 π)
    (.cons rmap%[(0, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 163) [0x48, 0x89, 0x5C, 0x24, 0x30] (o_b24_2 π)
    (.cons rmap%[(0, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 164) [0x48, 0xD1, 0xEA] (o_b24_3 π)
    (.cons rmap%[(0, 55), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 165) [0x48, 0x89, 0x54, 0x24, 0x38] (o_b24_4 π)
    (.cons rmap%[(0, 55), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 166) [0x4C, 0x01, 0xF0] (o_b24_5 π)
    (.cons rmap%[(0, 63), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 167) [0x41, 0x57] (o_b24_6 π)
    (.cons rmap%[(0, 63), (2, 60), (3, 3), (4, 65), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 168) [0x48, 0x29, 0xC7] (o_b24_7 π)
    (.cons rmap%[(0, 63), (2, 60), (3, 3), (4, 65), (5, 5), (6, 6), (7, 67), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 169) [0x6A, 0x01] (o_b24_8 π)
    (.cons rmap%[(0, 63), (2, 60), (3, 3), (4, 69), (5, 5), (6, 6), (7, 67), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 170) [0x4C, 0x8B, 0x44, 0x24, 0x28] (o_b24_9 π)
    (.cons rmap%[(0, 63), (2, 60), (3, 3), (4, 69), (5, 5), (6, 6), (7, 67), (8, 71), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 171) [0x48, 0x8B, 0x4C, 0x24, 0x20] (o_b24_10 π)
    (.cons rmap%[(0, 63), (1, 73), (2, 60), (3, 3), (4, 69), (5, 5), (6, 6), (7, 67), (8, 71), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 172) [0x48, 0x8B, 0x54, 0x24, 0x18] (o_b24_11 π)
    (.last rmap%[(0, 63), (1, 73), (2, 75), (3, 3), (4, 69), (5, 5), (6, 6), (7, 67), (8, 71), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 173) [0xE8, 0x40, 0xFB, 0xFF, 0xFF] 1 (t_b24 π)))))))))))))

theorem instrs_b24_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b24 place___qsort_r) :=
  .cons (instr_b24_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b24_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b24_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b24_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b24_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b24_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b24_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b24_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b24_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b24_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b24_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b24_11 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b24 cm blockCode) (List.cons_ne_nil _ _)))))))))))))

theorem code_b24 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 24) (instrs_b24 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf897 51 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b24 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 24 (b24 place___qsort_r) (instrs_b24 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b24_lockstep cm _, fun x hx => hcode x (code_b24 x hx)⟩

noncomputable def instrs_b25 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 25)) (π.pc code 174) [0x4C, 0x89, 0xE8] (o_b25_0 π)
    (.cons rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 175) [0x48, 0x89, 0xDE] (o_b25_1 π)
    (.cons rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 176) [0x48, 0x8D, 0x5C, 0x1B, 0x01] (o_b25_2 π)
    (.cons rmap%[(0, 55), (3, 59), (4, 4), (5, 5), (6, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 177) [0x48, 0xC1, 0xEE, 0x3F] (o_b25_3 π)
    (.cons rmap%[(0, 55), (3, 59), (4, 4), (5, 5), (6, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 178) [0x48, 0x83, 0xE0, 0xFE] (o_b25_4 π)
    (.cons rmap%[(0, 63), (3, 59), (4, 4), (5, 5), (6, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 179) [0x48, 0x89, 0x5C, 0x24, 0x40] (o_b25_5 π)
    (.cons rmap%[(0, 63), (3, 59), (4, 4), (5, 5), (6, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 180) [0x41, 0x89, 0xE9] (o_b25_6 π)
    (.cons rmap%[(0, 63), (3, 59), (4, 4), (5, 5), (6, 61), (9, 66), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 181) [0x48, 0x09, 0xF0] (o_b25_7 π)
    (.last rmap%[(0, 68), (3, 59), (4, 4), (5, 5), (6, 61), (9, 66), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 182) [0x4C, 0x89, 0xE7] 1 (t_b25 π)))))))))

theorem instrs_b25_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b25 place___qsort_r) :=
  .cons (instr_b25_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b25 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b25 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 25) (instrs_b25 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf8ca 33 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b25 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 25 (b25 place___qsort_r) (instrs_b25 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b25_lockstep cm _, fun x hx => hcode x (code_b25 x hx)⟩

noncomputable def instrs_b26 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 26)) (π.pc code 183) [0x4C, 0x89, 0xF6] (o_b26_0 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 184) [0x48, 0x89, 0x44, 0x24, 0x48] (o_b26_1 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 185) [0x49, 0x89, 0xC5] (o_b26_2 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 58), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 186) [0x41, 0x57] (o_b26_3 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 60), (5, 5), (6, 55), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 58), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 187) [0x6A, 0x01] (o_b26_4 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 62), (5, 5), (6, 55), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 58), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 188) [0x4C, 0x8B, 0x44, 0x24, 0x38] (o_b26_5 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 62), (5, 5), (6, 55), (7, 7), (8, 64), (9, 9), (10, 10), (11, 11), (12, 12), (13, 58), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 189) [0x48, 0x8B, 0x4C, 0x24, 0x30] (o_b26_6 π)
    (.cons rmap%[(0, 0), (1, 66), (3, 3), (4, 62), (5, 5), (6, 55), (7, 7), (8, 64), (9, 9), (10, 10), (11, 11), (12, 12), (13, 58), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 190) [0x48, 0x8B, 0x54, 0x24, 0x28] (o_b26_7 π)
    (.last rmap%[(0, 0), (1, 66), (2, 68), (3, 3), (4, 62), (5, 5), (6, 55), (7, 7), (8, 64), (9, 9), (10, 10), (11, 11), (12, 12), (13, 58), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 191) [0xE8, 0xFC, 0xFA, 0xFF, 0xFF] 1 (t_b26 π)))))))))

theorem instrs_b26_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b26 place___qsort_r) :=
  .cons (instr_b26_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b26 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b26 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 26) (instrs_b26 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf8eb 35 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b26 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 26 (b26 place___qsort_r) (instrs_b26 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b26_lockstep cm _, fun x hx => hcode x (code_b26 x hx)⟩

noncomputable def instrs_b27 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 27)) (π.pc code 192) [0x48, 0x83, 0xC4, 0x20] (o_b27_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 55), (5, 5), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 193) [0x83, 0xFD, 0x01] (o_b27_1 π)
    (.last rmap%[(0, 0), (1, 1), (3, 3), (4, 55), (5, 5), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 194) [0x0F, 0x85, 0x3B, 0xFF, 0xFF, 0xFF] 1 (t_b27 π)))

theorem instrs_b27_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b27 place___qsort_r) :=
  .cons (instr_b27_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b27_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b27 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b27 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 27) (instrs_b27 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf90e 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b27 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 27 (b27 place___qsort_r) (instrs_b27 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b27_lockstep cm _, fun x hx => hcode x (code_b27 x hx)⟩

noncomputable def instrs_b28 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 28)) (π.pc code 195) [0x41, 0xBA, 0x01, 0x00, 0x00, 0x00] (o_b28_0 π)
    (.last rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 196) [0x4C, 0x89, 0xE7] 1 (t_b28 π))

theorem instrs_b28_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b28 place___qsort_r) :=
  .cons (instr_b28_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b28 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b28 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 28) (instrs_b28 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf91b 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b28 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 28 (b28 place___qsort_r) (instrs_b28 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b28_lockstep cm _, fun x hx => hcode x (code_b28 x hx)⟩

noncomputable def instrs_b29 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 29)) (π.pc code 197) [0x48, 0x8D, 0x53, 0xFF] (o_b29_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 198) [0x48, 0x0F, 0xBC, 0xD2] (o_b29_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 199) [0x89, 0xD6] (o_b29_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 200) [0x85, 0xD2] (o_b29_3 π)
    (.last rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 201) [0x75, 0x0E] 1 (t_b29 π)))))

theorem instrs_b29_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b29 place___qsort_r) :=
  .cons (instr_b29_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b29_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b29_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b29_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b29 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b29 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 29) (instrs_b29 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf924 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b29 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 29 (b29 place___qsort_r) (instrs_b29 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b29_lockstep cm _, fun x hx => hcode x (code_b29 x hx)⟩

noncomputable def instrs_b30 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 30)) (π.pc code 202) [0x49, 0x0F, 0xBC, 0xD5] (o_b30_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 203) [0x83, 0xC2, 0x40] (o_b30_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 204) [0x89, 0xD6] (o_b30_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 205) [0x83, 0xFA, 0x40] (o_b30_3 π)
    (.last rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 206) [0x74, 0x51] 1 (t_b30 π)))))

theorem instrs_b30_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b30 place___qsort_r) :=
  .cons (instr_b30_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b30_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b30_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b30_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b30 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b30 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 30) (instrs_b30 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf932 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b30 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 30 (b30 place___qsort_r) (instrs_b30 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b30_lockstep cm _, fun x hx => hcode x (code_b30 x hx)⟩

noncomputable def instrs_b31 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 31)) (π.pc code 207) [0x41, 0x01, 0xF2] (o_b31_0 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 208) [0x83, 0xFA, 0x3F] (o_b31_1 π)
    (.last rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 209) [0x76, 0x31] 1 (t_b31 π)))

theorem instrs_b31_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b31 place___qsort_r) :=
  .cons (instr_b31_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b31_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b31 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b31 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 31) (instrs_b31 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf940 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b31 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 31 (b31 place___qsort_r) (instrs_b31 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b31_lockstep cm _, fun x hx => hcode x (code_b31 x hx)⟩

noncomputable def instrs_b32 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 32)) (π.pc code 210) [0x4C, 0x89, 0xEB] (o_b32_0 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 55), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 211) [0x8D, 0x4A, 0xC0] (o_b32_1 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 2), (3, 55), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 212) [0x4C, 0x29, 0xF7] (o_b32_2 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 2), (3, 55), (4, 4), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 213) [0x45, 0x31, 0xED] (o_b32_3 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 2), (3, 55), (4, 4), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (13, 61), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 214) [0x48, 0xD3, 0xEB] (o_b32_4 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 2), (3, 63), (4, 4), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (13, 61), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 215) [0x41, 0x83, 0xFA, 0x01] (o_b32_5 π)
    (.last rmap%[(0, 0), (1, 57), (2, 2), (3, 63), (4, 4), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (13, 61), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 216) [0x0F, 0x85, 0xFB, 0xFE, 0xFF, 0xFF] 1 (t_b32 π)))))))

theorem instrs_b32_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b32 place___qsort_r) :=
  .cons (instr_b32_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b32_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b32_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b32_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b32_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b32_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b32 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b32 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 32) (instrs_b32 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf948 25 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b32 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 32 (b32 place___qsort_r) (instrs_b32 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b32_lockstep cm _, fun x hx => hcode x (code_b32 x hx)⟩

noncomputable def instrs_b33 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 33)) (π.pc code 217) [0x48, 0x83, 0xFB, 0x01] (o_b33_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 218) [0x75, 0xBD] 1 (t_b33 π))

theorem instrs_b33_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b33 place___qsort_r) :=
  .cons (instr_b33_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b33 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b33 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 33) (instrs_b33 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf961 6 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b33 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 33 (b33 place___qsort_r) (instrs_b33 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b33_lockstep cm _, fun x hx => hcode x (code_b33 x hx)⟩

noncomputable def instrs_b34 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 34)) (π.pc code 219) [0x48, 0x81, 0xC4, 0x48, 0x03, 0x00, 0x00] (o_b34_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (4, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 220) [0x5B] (o_b34_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 221) [0x5D] (o_b34_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 61), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 222) [0x41, 0x5C] (o_b34_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 64), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 223) [0x41, 0x5D] (o_b34_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 67), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 224) [0x41, 0x5E] (o_b34_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 70), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 225) [0x41, 0x5F] (o_b34_6 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 73), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 226) [0xC3] 1 (t_b34 π))))))))

theorem instrs_b34_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b34 place___qsort_r) :=
  .cons (instr_b34_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b34_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b34_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b34_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b34_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b34_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b34_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b34 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b34 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 34) (instrs_b34 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf967 18 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b34 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 34 (b34 place___qsort_r) (instrs_b34 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b34_lockstep cm _, fun x hx => hcode x (code_b34 x hx)⟩

noncomputable def instrs_b35 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 35)) (π.pc code 227) [0xB9, 0x40, 0x00, 0x00, 0x00] (o_b35_0 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 228) [0x29, 0xD1] (o_b35_1 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 229) [0x4C, 0x89, 0xEA] (o_b35_2 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 59), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 230) [0x48, 0xD3, 0xE2] (o_b35_3 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 61), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 231) [0x89, 0xF1] (o_b35_4 π)
    (.cons rmap%[(0, 0), (1, 63), (2, 61), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 232) [0x48, 0xD3, 0xEB] (o_b35_5 π)
    (.cons rmap%[(0, 0), (1, 63), (2, 61), (3, 65), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 233) [0x49, 0xD3, 0xED] (o_b35_6 π)
    (.last rmap%[(0, 0), (1, 63), (2, 61), (3, 65), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 67), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 234) [0x48, 0x09, 0xD3] 1 (t_b35 π))))))))

theorem instrs_b35_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b35 place___qsort_r) :=
  .cons (instr_b35_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b35_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b35_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b35_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b35_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b35_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b35_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b35 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b35 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 35) (instrs_b35 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf979 24 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b35 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 35 (b35 place___qsort_r) (instrs_b35 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b35_lockstep cm _, fun x hx => hcode x (code_b35 x hx)⟩

noncomputable def instrs_b36 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 36)) (π.pc code 235) [0x4C, 0x29, 0xF7] 1 (t_b36 π)

theorem instrs_b36_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b36 place___qsort_r) :=
  .last (last_b36 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b36 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 36) (instrs_b36 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf991 3 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b36 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 36 (b36 place___qsort_r) (instrs_b36 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b36_lockstep cm _, fun x hx => hcode x (code_b36 x hx)⟩

noncomputable def instrs_b37 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 37)) (π.pc code 236) [0x41, 0x83, 0xFA, 0x01] (o_b37_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 237) [0x0F, 0x85, 0xBE, 0xFE, 0xFF, 0xFF] 1 (t_b37 π))

theorem instrs_b37_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b37 place___qsort_r) :=
  .cons (instr_b37_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b37 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b37 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 37) (instrs_b37 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf994 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b37 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 37 (b37 place___qsort_r) (instrs_b37 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b37_lockstep cm _, fun x hx => hcode x (code_b37 x hx)⟩

noncomputable def instrs_b38 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 38)) (π.pc code 238) [0x48, 0x83, 0xFB, 0x01] (o_b38_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 239) [0x75, 0x80] 1 (t_b38 π))

theorem instrs_b38_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b38 place___qsort_r) :=
  .cons (instr_b38_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b38 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b38 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 38) (instrs_b38 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf99e 6 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b38 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 38 (b38 place___qsort_r) (instrs_b38 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b38_lockstep cm _, fun x hx => hcode x (code_b38 x hx)⟩

noncomputable def instrs_b39 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 39)) (π.pc code 240) [0x4D, 0x85, 0xED] (o_b39_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 241) [0x0F, 0x85, 0x77, 0xFF, 0xFF, 0xFF] 1 (t_b39 π))

theorem instrs_b39_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b39 place___qsort_r) :=
  .cons (instr_b39_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b39 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b39 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 39) (instrs_b39 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf9a4 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b39 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 39 (b39 place___qsort_r) (instrs_b39 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b39_lockstep cm _, fun x hx => hcode x (code_b39 x hx)⟩

noncomputable def instrs_b40 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 40)) (π.pc code 242) [0xEB, 0xB8] 1 (t_b40 π)

theorem instrs_b40_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) blockCode (instrs_b40 place___qsort_r) :=
  .last (last_b40 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b40 : ∀ x ∈ codeRange (place___qsort_r.blockAddr code 40) (instrs_b40 place___qsort_r).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf9ad 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b40 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 40 (b40 place___qsort_r) (instrs_b40 place___qsort_r) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b40_lockstep cm _, fun x hx => hcode x (code_b40 x hx)⟩

noncomputable def instrs_from40 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  [instrs_b40 place___qsort_r]

theorem blocks_from40 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 40 instrs_from40 :=
  .cons (by kernel_rfl) (block_b40 cm hcode) (.nil (blocks_past place___qsort_r))

noncomputable def instrs_from39 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b39 place___qsort_r :: instrs_from40

theorem blocks_from39 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 39 instrs_from39 :=
  .cons (by kernel_rfl) (block_b39 cm hcode) (blocks_from40 cm hcode)

noncomputable def instrs_from38 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b38 place___qsort_r :: instrs_from39

theorem blocks_from38 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 38 instrs_from38 :=
  .cons (by kernel_rfl) (block_b38 cm hcode) (blocks_from39 cm hcode)

noncomputable def instrs_from37 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b37 place___qsort_r :: instrs_from38

theorem blocks_from37 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 37 instrs_from37 :=
  .cons (by kernel_rfl) (block_b37 cm hcode) (blocks_from38 cm hcode)

noncomputable def instrs_from36 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b36 place___qsort_r :: instrs_from37

theorem blocks_from36 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 36 instrs_from36 :=
  .cons (by kernel_rfl) (block_b36 cm hcode) (blocks_from37 cm hcode)

noncomputable def instrs_from35 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b35 place___qsort_r :: instrs_from36

theorem blocks_from35 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 35 instrs_from35 :=
  .cons (by kernel_rfl) (block_b35 cm hcode) (blocks_from36 cm hcode)

noncomputable def instrs_from34 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b34 place___qsort_r :: instrs_from35

theorem blocks_from34 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 34 instrs_from34 :=
  .cons (by kernel_rfl) (block_b34 cm hcode) (blocks_from35 cm hcode)

noncomputable def instrs_from33 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b33 place___qsort_r :: instrs_from34

theorem blocks_from33 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 33 instrs_from33 :=
  .cons (by kernel_rfl) (block_b33 cm hcode) (blocks_from34 cm hcode)

noncomputable def instrs_from32 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b32 place___qsort_r :: instrs_from33

theorem blocks_from32 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 32 instrs_from32 :=
  .cons (by kernel_rfl) (block_b32 cm hcode) (blocks_from33 cm hcode)

noncomputable def instrs_from31 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b31 place___qsort_r :: instrs_from32

theorem blocks_from31 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 31 instrs_from31 :=
  .cons (by kernel_rfl) (block_b31 cm hcode) (blocks_from32 cm hcode)

noncomputable def instrs_from30 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b30 place___qsort_r :: instrs_from31

theorem blocks_from30 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 30 instrs_from30 :=
  .cons (by kernel_rfl) (block_b30 cm hcode) (blocks_from31 cm hcode)

noncomputable def instrs_from29 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b29 place___qsort_r :: instrs_from30

theorem blocks_from29 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 29 instrs_from29 :=
  .cons (by kernel_rfl) (block_b29 cm hcode) (blocks_from30 cm hcode)

noncomputable def instrs_from28 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b28 place___qsort_r :: instrs_from29

theorem blocks_from28 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 28 instrs_from28 :=
  .cons (by kernel_rfl) (block_b28 cm hcode) (blocks_from29 cm hcode)

noncomputable def instrs_from27 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b27 place___qsort_r :: instrs_from28

theorem blocks_from27 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 27 instrs_from27 :=
  .cons (by kernel_rfl) (block_b27 cm hcode) (blocks_from28 cm hcode)

noncomputable def instrs_from26 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b26 place___qsort_r :: instrs_from27

theorem blocks_from26 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 26 instrs_from26 :=
  .cons (by kernel_rfl) (block_b26 cm hcode) (blocks_from27 cm hcode)

noncomputable def instrs_from25 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b25 place___qsort_r :: instrs_from26

theorem blocks_from25 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 25 instrs_from25 :=
  .cons (by kernel_rfl) (block_b25 cm hcode) (blocks_from26 cm hcode)

noncomputable def instrs_from24 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b24 place___qsort_r :: instrs_from25

theorem blocks_from24 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 24 instrs_from24 :=
  .cons (by kernel_rfl) (block_b24 cm hcode) (blocks_from25 cm hcode)

noncomputable def instrs_from23 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b23 place___qsort_r :: instrs_from24

theorem blocks_from23 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 23 instrs_from23 :=
  .cons (by kernel_rfl) (block_b23 cm hcode) (blocks_from24 cm hcode)

noncomputable def instrs_from22 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b22 place___qsort_r :: instrs_from23

theorem blocks_from22 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 22 instrs_from22 :=
  .cons (by kernel_rfl) (block_b22 cm hcode) (blocks_from23 cm hcode)

noncomputable def instrs_from21 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b21 place___qsort_r :: instrs_from22

theorem blocks_from21 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 21 instrs_from21 :=
  .cons (by kernel_rfl) (block_b21 cm hcode) (blocks_from22 cm hcode)

noncomputable def instrs_from20 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b20 place___qsort_r :: instrs_from21

theorem blocks_from20 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 20 instrs_from20 :=
  .cons (by kernel_rfl) (block_b20 cm hcode) (blocks_from21 cm hcode)

noncomputable def instrs_from19 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b19 place___qsort_r :: instrs_from20

theorem blocks_from19 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 19 instrs_from19 :=
  .cons (by kernel_rfl) (block_b19 cm hcode) (blocks_from20 cm hcode)

noncomputable def instrs_from18 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b18 place___qsort_r :: instrs_from19

theorem blocks_from18 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 18 instrs_from18 :=
  .cons (by kernel_rfl) (block_b18 cm hcode) (blocks_from19 cm hcode)

noncomputable def instrs_from17 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b17 place___qsort_r :: instrs_from18

theorem blocks_from17 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 17 instrs_from17 :=
  .cons (by kernel_rfl) (block_b17 cm hcode) (blocks_from18 cm hcode)

noncomputable def instrs_from16 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b16 place___qsort_r :: instrs_from17

theorem blocks_from16 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 16 instrs_from16 :=
  .cons (by kernel_rfl) (block_b16 cm hcode) (blocks_from17 cm hcode)

noncomputable def instrs_from15 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b15 place___qsort_r :: instrs_from16

theorem blocks_from15 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 15 instrs_from15 :=
  .cons (by kernel_rfl) (block_b15 cm hcode) (blocks_from16 cm hcode)

noncomputable def instrs_from14 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b14 place___qsort_r :: instrs_from15

theorem blocks_from14 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 14 instrs_from14 :=
  .cons (by kernel_rfl) (block_b14 cm hcode) (blocks_from15 cm hcode)

noncomputable def instrs_from13 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b13 place___qsort_r :: instrs_from14

theorem blocks_from13 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 13 instrs_from13 :=
  .cons (by kernel_rfl) (block_b13 cm hcode) (blocks_from14 cm hcode)

noncomputable def instrs_from12 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b12 place___qsort_r :: instrs_from13

theorem blocks_from12 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 12 instrs_from12 :=
  .cons (by kernel_rfl) (block_b12 cm hcode) (blocks_from13 cm hcode)

noncomputable def instrs_from11 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b11 place___qsort_r :: instrs_from12

theorem blocks_from11 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 11 instrs_from11 :=
  .cons (by kernel_rfl) (block_b11 cm hcode) (blocks_from12 cm hcode)

noncomputable def instrs_from10 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b10 place___qsort_r :: instrs_from11

theorem blocks_from10 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 10 instrs_from10 :=
  .cons (by kernel_rfl) (block_b10 cm hcode) (blocks_from11 cm hcode)

noncomputable def instrs_from9 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b9 place___qsort_r :: instrs_from10

theorem blocks_from9 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 9 instrs_from9 :=
  .cons (by kernel_rfl) (block_b9 cm hcode) (blocks_from10 cm hcode)

noncomputable def instrs_from8 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b8 place___qsort_r :: instrs_from9

theorem blocks_from8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 8 instrs_from8 :=
  .cons (by kernel_rfl) (block_b8 cm hcode) (blocks_from9 cm hcode)

noncomputable def instrs_from7 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b7 place___qsort_r :: instrs_from8

theorem blocks_from7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 7 instrs_from7 :=
  .cons (by kernel_rfl) (block_b7 cm hcode) (blocks_from8 cm hcode)

noncomputable def instrs_from6 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b6 place___qsort_r :: instrs_from7

theorem blocks_from6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 6 instrs_from6 :=
  .cons (by kernel_rfl) (block_b6 cm hcode) (blocks_from7 cm hcode)

noncomputable def instrs_from5 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b5 place___qsort_r :: instrs_from6

theorem blocks_from5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 5 instrs_from5 :=
  .cons (by kernel_rfl) (block_b5 cm hcode) (blocks_from6 cm hcode)

noncomputable def instrs_from4 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b4 place___qsort_r :: instrs_from5

theorem blocks_from4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 4 instrs_from4 :=
  .cons (by kernel_rfl) (block_b4 cm hcode) (blocks_from5 cm hcode)

noncomputable def instrs_from3 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b3 place___qsort_r :: instrs_from4

theorem blocks_from3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 3 instrs_from3 :=
  .cons (by kernel_rfl) (block_b3 cm hcode) (blocks_from4 cm hcode)

noncomputable def instrs_from2 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b2 place___qsort_r :: instrs_from3

theorem blocks_from2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 2 instrs_from2 :=
  .cons (by kernel_rfl) (block_b2 cm hcode) (blocks_from3 cm hcode)

noncomputable def instrs_from1 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b1 place___qsort_r :: instrs_from2

theorem blocks_from1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 1 instrs_from1 :=
  .cons (by kernel_rfl) (block_b1 cm hcode) (blocks_from2 cm hcode)

noncomputable def instrs_from0 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b0 place___qsort_r :: instrs_from1

theorem blocks_from0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___qsort_r ctx (ir place___qsort_r) 0 instrs_from0 :=
  .cons (by kernel_rfl) (block_b0 cm hcode) (blocks_from1 cm hcode)

noncomputable def funcInstrs (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs engineMachine cm code place___qsort_r ctx (ir place___qsort_r) :=
  .ofBlocks (blocks_from0 cm hcode) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__qsort_r
