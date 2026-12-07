/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.forward
import ProvableZdr.Llama2c.Img.Fn.forward.Instrs.Part1
import ProvableZdr.Llama2c.Img.Fn.forward.Instrs.Part10
import ProvableZdr.Llama2c.Img.Fn.forward.Instrs.Part11
import ProvableZdr.Llama2c.Img.Fn.forward.Instrs.Part12
import ProvableZdr.Llama2c.Img.Fn.forward.Instrs.Part13
import ProvableZdr.Llama2c.Img.Fn.forward.Instrs.Part14
import ProvableZdr.Llama2c.Img.Fn.forward.Instrs.Part15
import ProvableZdr.Llama2c.Img.Fn.forward.Instrs.Part16
import ProvableZdr.Llama2c.Img.Fn.forward.Instrs.Part17
import ProvableZdr.Llama2c.Img.Fn.forward.Instrs.Part18
import ProvableZdr.Llama2c.Img.Fn.forward.Instrs.Part2
import ProvableZdr.Llama2c.Img.Fn.forward.Instrs.Part3
import ProvableZdr.Llama2c.Img.Fn.forward.Instrs.Part4
import ProvableZdr.Llama2c.Img.Fn.forward.Instrs.Part5
import ProvableZdr.Llama2c.Img.Fn.forward.Instrs.Part6
import ProvableZdr.Llama2c.Img.Fn.forward.Instrs.Part7
import ProvableZdr.Llama2c.Img.Fn.forward.Instrs.Part8
import ProvableZdr.Llama2c.Img.Fn.forward.Instrs.Part9
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Addps
import X86Proofs.Lift.Generated.Footprints.Addss
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cvtsi2ss
import X86Proofs.Lift.Generated.Footprints.Cwd
import X86Proofs.Lift.Generated.Footprints.Divps
import X86Proofs.Lift.Generated.Footprints.Divss
import X86Proofs.Lift.Generated.Footprints.Idiv
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Maxss
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movaps
import X86Proofs.Lift.Generated.Footprints.Movhps
import X86Proofs.Lift.Generated.Footprints.Movlps
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Mulps
import X86Proofs.Lift.Generated.Footprints.Mulss
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Shufps
import X86Proofs.Lift.Generated.Footprints.Sqrtss
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Subss
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Ucomiss
import X86Proofs.Lift.Generated.Footprints.Unpckhps
import X86Proofs.Lift.Generated.Footprints.Unpcklps
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Generated.Footprints.Xorps
import X86Proofs.Lift.Sections
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.forward

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def instrs_b0 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x41, 0x57] (o_b0_0 π)
    (.cons rmap%[(2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) [0x41, 0x56] (o_b0_1 π)
    (.cons rmap%[(2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) [0x41, 0x55] (o_b0_2 π)
    (.cons rmap%[(2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 3) [0x41, 0x54] (o_b0_3 π)
    (.cons rmap%[(2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 4) [0x55] (o_b0_4 π)
    (.cons rmap%[(2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 5) [0x53] (o_b0_5 π)
    (.cons rmap%[(2, 2), (3, 3), (4, 65), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 6) [0x48, 0x89, 0xFB] (o_b0_6 π)
    (.cons rmap%[(2, 2), (3, 67), (4, 65), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 7) [0x48, 0x81, 0xEC, 0x38, 0x01, 0x00, 0x00] (o_b0_7 π)
    (.cons rmap%[(2, 2), (3, 67), (4, 69), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 8) [0x8B, 0x07] (o_b0_8 π)
    (.cons rmap%[(0, 71), (2, 2), (3, 67), (4, 69), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 9) [0x8B, 0x4B, 0x0C] (o_b0_9 π)
    (.cons rmap%[(0, 71), (1, 73), (2, 2), (3, 67), (4, 69), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 10) [0x4C, 0x8B, 0xB7, 0x88, 0x00, 0x00, 0x00] (o_b0_10 π)
    (.cons rmap%[(0, 71), (1, 73), (2, 2), (3, 67), (4, 69), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 75), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 11) [0x48, 0x89, 0x7C, 0x24, 0x38] (o_b0_11 π)
    (.cons rmap%[(0, 71), (1, 73), (2, 2), (3, 67), (4, 69), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 75), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 12) [0x8B, 0x7F, 0x10] (o_b0_12 π)
    (.last rmap%[(0, 71), (1, 73), (2, 2), (3, 67), (4, 69), (5, 5), (6, 6), (7, 78), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 75), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 13) [0x41, 0x89, 0xC0] 1 (t_b0 π))))))))))))))

theorem instrs_b0_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b0 place_forward) :=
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
    (.cons (instr_b0_11 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_12 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b0 cm blockCode) (List.cons_ne_nil _ _))))))))))))))

theorem code_b0 : ∀ x ∈ codeRange (place_forward.blockAddr code 0) (instrs_b0 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1ab0 43 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 0 (b0 place_forward) (instrs_b0 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep cm _, fun x hx => hcode x (code_b0 x hx)⟩

noncomputable def instrs_b1 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 1)) (π.pc code 14) [0x89, 0x54, 0x24, 0x4C] (o_b1_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 15) [0x44, 0x89, 0x44, 0x24, 0x5C] (o_b1_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 16) [0x0F, 0xAF, 0xC7] (o_b1_2 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 17) [0x99] (o_b1_3 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 18) [0xF7, 0xF9] (o_b1_4 π)
    (.cons rmap%[(0, 61), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 19) [0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00] (o_b1_5 π)
    (.cons rmap%[(0, 61), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 20) [0x89, 0xC8] (o_b1_6 π)
    (.cons rmap%[(0, 64), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 21) [0x99] (o_b1_7 π)
    (.cons rmap%[(0, 64), (1, 1), (2, 66), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 22) [0xF7, 0xFF] (o_b1_8 π)
    (.cons rmap%[(0, 68), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 23) [0x49, 0x63, 0xF8] (o_b1_9 π)
    (.cons rmap%[(0, 68), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 70), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 24) [0x48, 0x89, 0xBC, 0x24, 0xD8, 0x00, 0x00, 0x00] (o_b1_10 π)
    (.cons rmap%[(0, 68), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 70), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 25) [0x89, 0x84, 0x24, 0x8C, 0x00, 0x00, 0x00] (o_b1_11 π)
    (.cons rmap%[(0, 68), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 70), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 26) [0x8B, 0x43, 0x04] (o_b1_12 π)
    (.last rmap%[(0, 74), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 70), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 27) [0x89, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00] 1 (t_b1 π))))))))))))))

theorem instrs_b1_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b1 place_forward) :=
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
    (.cons (instr_b1_11 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_12 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b1 cm blockCode) (List.cons_ne_nil _ _))))))))))))))

theorem code_b1 : ∀ x ∈ codeRange (place_forward.blockAddr code 1) (instrs_b1 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1adb 55 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 1 (b1 place_forward) (instrs_b1 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b1_lockstep cm _, fun x hx => hcode x (code_b1 x hx)⟩

noncomputable def instrs_b2 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 2)) (π.pc code 28) [0x44, 0x89, 0xC0] (o_b2_0 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 29) [0x99] (o_b2_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 30) [0xF7, 0xF9] (o_b2_2 π)
    (.cons rmap%[(0, 59), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 31) [0x48, 0x8B, 0x53, 0x28] (o_b2_3 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 32) [0x89, 0x44, 0x24, 0x08] (o_b2_4 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 33) [0x48, 0x89, 0xF8] (o_b2_5 π)
    (.cons rmap%[(0, 64), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 34) [0x48, 0xC1, 0xE7, 0x02] (o_b2_6 π)
    (.cons rmap%[(0, 64), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 66), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 35) [0x0F, 0xAF, 0xC6] (o_b2_7 π)
    (.cons rmap%[(0, 68), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 66), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 36) [0x48, 0x89, 0xBC, 0x24, 0xA8, 0x00, 0x00, 0x00] (o_b2_8 π)
    (.cons rmap%[(0, 68), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 66), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 37) [0x48, 0x98] (o_b2_9 π)
    (.cons rmap%[(0, 71), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 66), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 38) [0x48, 0x8D, 0x34, 0x82] (o_b2_10 π)
    (.cons rmap%[(0, 71), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 73), (7, 66), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 39) [0x48, 0x89, 0xFA] (o_b2_11 π)
    (.cons rmap%[(0, 71), (1, 1), (2, 75), (3, 3), (4, 4), (5, 5), (6, 73), (7, 66), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 40) [0x4C, 0x89, 0xF7] (o_b2_12 π)
    (.last rmap%[(0, 71), (1, 1), (2, 75), (3, 3), (4, 4), (5, 5), (6, 73), (7, 77), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 41) [0xE8, 0x57, 0x99, 0x00, 0x00] 1 (t_b2 π))))))))))))))

theorem instrs_b2_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b2 place_forward) :=
  .cons (instr_b2_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_11 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_12 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b2 cm blockCode) (List.cons_ne_nil _ _))))))))))))))

theorem code_b2 : ∀ x ∈ codeRange (place_forward.blockAddr code 2) (instrs_b2 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1b12 49 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 2 (b2 place_forward) (instrs_b2 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b2_lockstep cm _, fun x hx => hcode x (code_b2 x hx)⟩

noncomputable def instrs_b3 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 3)) (π.pc code 42) [0x8B, 0x73, 0x08] (o_b3_0 π)
    (.cons rmap%[(3, 3), (4, 4), (6, 55), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 43) [0x44, 0x8B, 0x5C, 0x24, 0x08] (o_b3_1 π)
    (.cons rmap%[(3, 3), (4, 4), (6, 55), (8, 8), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 44) [0x85, 0xF6] (o_b3_2 π)
    (.last rmap%[(3, 3), (4, 4), (6, 55), (8, 8), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 45) [0x0F, 0x8E, 0x97, 0x15, 0x00, 0x00] 1 (t_b3 π))))

theorem instrs_b3_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b3 place_forward) :=
  .cons (instr_b3_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b3 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b3 : ∀ x ∈ codeRange (place_forward.blockAddr code 3) (instrs_b3 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1b43 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 3 (b3 place_forward) (instrs_b3 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b3_lockstep cm _, fun x hx => hcode x (code_b3 x hx)⟩

noncomputable def instrs_b4 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 4)) (π.pc code 46) [0x48, 0x63, 0xAC, 0x24, 0x88, 0x00, 0x00, 0x00] (o_b4_0 π)
    (.cons rmap%[(4, 4), (5, 55), (6, 6), (11, 11), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 47) [0x8B, 0x5C, 0x24, 0x4C] (o_b4_1 π)
    (.cons rmap%[(3, 57), (4, 4), (5, 55), (6, 6), (11, 11), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 48) [0x41, 0x8D, 0x4B, 0xFF] (o_b4_2 π)
    (.cons rmap%[(1, 59), (3, 57), (4, 4), (5, 55), (6, 6), (11, 11), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 49) [0x48, 0x8B, 0x7C, 0x24, 0x38] (o_b4_3 π)
    (.cons rmap%[(1, 59), (3, 57), (4, 4), (5, 55), (6, 6), (7, 61), (11, 11), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 50) [0x8B, 0x54, 0x24, 0x5C] (o_b4_4 π)
    (.cons rmap%[(1, 59), (2, 63), (3, 57), (4, 4), (5, 55), (6, 6), (7, 61), (11, 11), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 51) [0x89, 0x4C, 0x24, 0x28] (o_b4_5 π)
    (.cons rmap%[(1, 59), (2, 63), (3, 57), (4, 4), (5, 55), (6, 6), (7, 61), (11, 11), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 52) [0x89, 0xE8] (o_b4_6 π)
    (.cons rmap%[(0, 66), (1, 59), (2, 63), (3, 57), (4, 4), (5, 55), (6, 6), (7, 61), (11, 11), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 53) [0x41, 0x89, 0xDD] (o_b4_7 π)
    (.cons rmap%[(0, 66), (1, 59), (2, 63), (3, 57), (4, 4), (5, 55), (6, 6), (7, 61), (11, 11), (13, 68), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 54) [0x0F, 0xAF, 0xC3] (o_b4_8 π)
    (.cons rmap%[(0, 70), (1, 59), (2, 63), (3, 57), (4, 4), (5, 55), (6, 6), (7, 61), (11, 11), (13, 68), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 55) [0x41, 0x8D, 0x5D, 0x01] (o_b4_9 π)
    (.cons rmap%[(0, 70), (1, 59), (2, 63), (3, 72), (4, 4), (5, 55), (6, 6), (7, 61), (11, 11), (13, 68), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 56) [0x4C, 0x8B, 0x67, 0x30] (o_b4_10 π)
    (.cons rmap%[(0, 70), (1, 59), (2, 63), (3, 72), (4, 4), (5, 55), (6, 6), (7, 61), (11, 11), (12, 74), (13, 68), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 57) [0x89, 0x5C, 0x24, 0x58] (o_b4_11 π)
    (.cons rmap%[(0, 70), (1, 59), (2, 63), (3, 72), (4, 4), (5, 55), (6, 6), (7, 61), (11, 11), (12, 74), (13, 68), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 58) [0x44, 0x8D, 0x4A, 0xFF] (o_b4_12 π)
    (.cons rmap%[(0, 70), (1, 59), (2, 63), (3, 72), (4, 4), (5, 55), (6, 6), (7, 61), (9, 77), (11, 11), (12, 74), (13, 68), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 59) [0x48, 0x8B, 0x9F, 0x90, 0x00, 0x00, 0x00] (o_b4_13 π)
    (.cons rmap%[(0, 70), (1, 59), (2, 63), (3, 79), (4, 4), (5, 55), (6, 6), (7, 61), (9, 77), (11, 11), (12, 74), (13, 68), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 60) [0x48, 0x98] (o_b4_14 π)
    (.last rmap%[(0, 81), (1, 59), (2, 63), (3, 79), (4, 4), (5, 55), (6, 6), (7, 61), (9, 77), (11, 11), (12, 74), (13, 68), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 61) [0x48, 0x89, 0x84, 0x24, 0xE8, 0x00, 0x00, 0x00] 1 (t_b4 π))))))))))))))))

theorem instrs_b4_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b4 place_forward) :=
  .cons (instr_b4_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_11 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_12 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_13 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_14 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b4 cm blockCode) (List.cons_ne_nil _ _))))))))))))))))

theorem code_b4 : ∀ x ∈ codeRange (place_forward.blockAddr code 4) (instrs_b4 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1b53 70 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 4 (b4 place_forward) (instrs_b4 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b4_lockstep cm _, fun x hx => hcode x (code_b4 x hx)⟩

noncomputable def instrs_b5 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 5)) (π.pc code 62) [0x48, 0x8D, 0x04, 0xAD, 0x00, 0x00, 0x00, 0x00] (o_b5_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 63) [0x48, 0x89, 0x44, 0x24, 0x30] (o_b5_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 64) [0x49, 0x63, 0xC3] (o_b5_2 π)
    (.cons rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 65) [0x48, 0x89, 0x44, 0x24, 0x78] (o_b5_3 π)
    (.cons rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 66) [0x48, 0xC1, 0xE0, 0x02] (o_b5_4 π)
    (.cons rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 67) [0x48, 0x89, 0x84, 0x24, 0xF0, 0x00, 0x00, 0x00] (o_b5_5 π)
    (.cons rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 68) [0x4C, 0x89, 0xE8] (o_b5_6 π)
    (.cons rmap%[(0, 64), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 69) [0x48, 0x98] (o_b5_7 π)
    (.cons rmap%[(0, 66), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 70) [0x48, 0xC1, 0xE0, 0x02] (o_b5_8 π)
    (.cons rmap%[(0, 68), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 71) [0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00] (o_b5_9 π)
    (.cons rmap%[(0, 68), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 72) [0x48, 0x63, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00] (o_b5_10 π)
    (.cons rmap%[(0, 71), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 73) [0x48, 0xC1, 0xE0, 0x02] (o_b5_11 π)
    (.cons rmap%[(0, 73), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 74) [0x48, 0x89, 0x84, 0x24, 0xF8, 0x00, 0x00, 0x00] (o_b5_12 π)
    (.cons rmap%[(0, 73), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 75) [0x85, 0xD2] (o_b5_13 π)
    (.last rmap%[(0, 73), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 76), (20, 77), (21, 78), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 76) [0x0F, 0x8E, 0x3D, 0x15, 0x00, 0x00] 1 (t_b5 π)))))))))))))))

theorem instrs_b5_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b5 place_forward) :=
  .cons (instr_b5_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_11 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_12 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_13 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b5 cm blockCode) (List.cons_ne_nil _ _)))))))))))))))

theorem code_b5 : ∀ x ∈ codeRange (place_forward.blockAddr code 5) (instrs_b5 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1b99 78 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 5 (b5 place_forward) (instrs_b5 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b5_lockstep cm _, fun x hx => hcode x (code_b5 x hx)⟩

noncomputable def instrs_b6 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 6)) (π.pc code 77) [0x48, 0x8D, 0x87, 0xB0, 0x00, 0x00, 0x00] (o_b6_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 78) [0x66, 0x0F, 0xEF, 0xDB] (o_b6_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 57), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 79) [0x45, 0x31, 0xC0] (o_b6_2 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 57), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 80) [0x48, 0xC7, 0x84, 0x24, 0xB0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b6_3 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 57), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 81) [0x48, 0x89, 0x44, 0x24, 0x70] (o_b6_4 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 57), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 82) [0x48, 0x8D, 0x87, 0xC0, 0x00, 0x00, 0x00] (o_b6_5 π)
    (.cons rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 57), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 83) [0x45, 0x31, 0xD2] (o_b6_6 π)
    (.cons rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 57), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 84) [0xF3, 0x0F, 0x2A, 0xDA] (o_b6_7 π)
    (.cons rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 68), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 85) [0xC7, 0x44, 0x24, 0x2C, 0x00, 0x00, 0x00, 0x00] (o_b6_8 π)
    (.cons rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 68), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 86) [0x48, 0x89, 0x84, 0x24, 0xE0, 0x00, 0x00, 0x00] (o_b6_9 π)
    (.cons rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 68), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 87) [0x41, 0x83, 0xF9, 0x02] (o_b6_10 π)
    (.last rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 72), (19, 73), (22, 22), (24, 24), (25, 25), (26, 68), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 88) [0x0F, 0x86, 0x1C, 0x0F, 0x00, 0x00] 1 (t_b6 π))))))))))))

theorem instrs_b6_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b6 place_forward) :=
  .cons (instr_b6_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b6_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b6_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b6_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b6_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b6_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b6_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b6_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b6_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b6_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b6_10 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b6 cm blockCode) (List.cons_ne_nil _ _))))))))))))

theorem code_b6 : ∀ x ∈ codeRange (place_forward.blockAddr code 6) (instrs_b6 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1be7 71 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 6 (b6 place_forward) (instrs_b6 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b6_lockstep cm _, fun x hx => hcode x (code_b6 x hx)⟩

noncomputable def instrs_b7 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 7)) (π.pc code 89) [0x8B, 0x54, 0x24, 0x5C] (o_b7_0 π)
    (.cons rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 90) [0x4C, 0x89, 0xF0] (o_b7_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 91) [0x66, 0x0F, 0xEF, 0xC9] (o_b7_2 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 92) [0xC1, 0xEA, 0x02] (o_b7_3 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 93) [0x48, 0xC1, 0xE2, 0x04] (o_b7_4 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 94) [0x4C, 0x01, 0xF2] (o_b7_5 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 95) [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b7_6 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 96) [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b7_7 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 97) [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b7_8 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 98) [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b7_9 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 99) [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b7_10 π)
    (.last rmap%[(0, 57), (1, 1), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 100) [0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00] 1 (t_b7 π))))))))))))

theorem instrs_b7_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b7 place_forward) :=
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

theorem code_b7 : ∀ x ∈ codeRange (place_forward.blockAddr code 7) (instrs_b7 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1c2e 82 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 7 (b7 place_forward) (instrs_b7 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b7_lockstep cm _, fun x hx => hcode x (code_b7 x hx)⟩

noncomputable def instrs_b8 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 8)) (π.pc code 101) [0x0F, 0x10, 0x00] (o_b8_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 102) [0x48, 0x83, 0xC0, 0x10] (o_b8_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 103) [0x0F, 0x59, 0xC0] (o_b8_2 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 104) [0xF3, 0x0F, 0x58, 0xC8] (o_b8_3 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 63), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 105) [0x0F, 0x28, 0xD0] (o_b8_4 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 63), (25, 65), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 106) [0x0F, 0xC6, 0xD0, 0x55] (o_b8_5 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 63), (25, 67), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 107) [0xF3, 0x0F, 0x58, 0xCA] (o_b8_6 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 70), (25, 67), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 108) [0x0F, 0x28, 0xD0] (o_b8_7 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 70), (25, 72), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 109) [0x0F, 0x15, 0xD0] (o_b8_8 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 70), (25, 74), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 110) [0x0F, 0xC6, 0xC0, 0xFF] (o_b8_9 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (24, 70), (25, 74), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 111) [0xF3, 0x0F, 0x58, 0xCA] (o_b8_10 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (24, 79), (25, 74), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 112) [0xF3, 0x0F, 0x58, 0xC8] (o_b8_11 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (24, 82), (25, 74), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 113) [0x48, 0x39, 0xD0] (o_b8_12 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 84), (22, 22), (23, 76), (24, 82), (25, 74), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 114) [0x75, 0xD0] 1 (t_b8 π))))))))))))))

theorem instrs_b8_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b8 place_forward) :=
  .cons (instr_b8_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_11 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_12 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b8 cm blockCode) (List.cons_ne_nil _ _))))))))))))))

theorem code_b8 : ∀ x ∈ codeRange (place_forward.blockAddr code 8) (instrs_b8 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1c80 48 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 8 (b8 place_forward) (instrs_b8 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b8_lockstep cm _, fun x hx => hcode x (code_b8 x hx)⟩

noncomputable def instrs_b9 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 9)) (π.pc code 115) [0x8B, 0x44, 0x24, 0x5C] (o_b9_0 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 116) [0x89, 0xC2] (o_b9_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 117) [0x83, 0xE2, 0xFC] (o_b9_2 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 118) [0xA8, 0x03] (o_b9_3 π)
    (.last rmap%[(0, 55), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 119) [0x74, 0x49] 1 (t_b9 π)))))

theorem instrs_b9_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b9 place_forward) :=
  .cons (instr_b9_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b9 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b9 : ∀ x ∈ codeRange (place_forward.blockAddr code 9) (instrs_b9 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1cb0 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b9 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 9 (b9 place_forward) (instrs_b9 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b9_lockstep cm _, fun x hx => hcode x (code_b9 x hx)⟩

noncomputable def instrs_b10 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 10)) (π.pc code 120) [0x48, 0x63, 0xC2] (o_b10_0 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 121) [0x8B, 0x7C, 0x24, 0x5C] (o_b10_1 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 122) [0xF3, 0x41, 0x0F, 0x10, 0x04, 0x86] (o_b10_2 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 123) [0x48, 0x8D, 0x0C, 0x85, 0x00, 0x00, 0x00, 0x00] (o_b10_3 π)
    (.cons rmap%[(0, 55), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 124) [0x8D, 0x42, 0x01] (o_b10_4 π)
    (.cons rmap%[(0, 63), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 125) [0xF3, 0x0F, 0x59, 0xC0] (o_b10_5 π)
    (.cons rmap%[(0, 63), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 66), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 126) [0xF3, 0x0F, 0x58, 0xC8] (o_b10_6 π)
    (.cons rmap%[(0, 63), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 66), (24, 69), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 127) [0x39, 0xC7] (o_b10_7 π)
    (.last rmap%[(0, 63), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (20, 72), (21, 73), (22, 22), (23, 66), (24, 69), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 128) [0x7E, 0x25] 1 (t_b10 π)))))))))

theorem instrs_b10_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b10 place_forward) :=
  .cons (instr_b10_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b10 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b10 : ∀ x ∈ codeRange (place_forward.blockAddr code 10) (instrs_b10 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1cbd 36 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b10 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 10 (b10 place_forward) (instrs_b10 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b10_lockstep cm _, fun x hx => hcode x (code_b10 x hx)⟩

noncomputable def instrs_b11 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 11)) (π.pc code 129) [0xF3, 0x41, 0x0F, 0x10, 0x44, 0x0E, 0x04] (o_b11_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 130) [0x8D, 0x42, 0x02] (o_b11_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 131) [0xF3, 0x0F, 0x59, 0xC0] (o_b11_2 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 132) [0xF3, 0x0F, 0x58, 0xC8] (o_b11_3 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 133) [0x39, 0xC7] (o_b11_4 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 60), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 134) [0x7E, 0x0F] 1 (t_b11 π))))))

theorem instrs_b11_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b11 place_forward) :=
  .cons (instr_b11_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b11_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b11_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b11_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b11_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b11 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b11 : ∀ x ∈ codeRange (place_forward.blockAddr code 11) (instrs_b11 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1ce1 22 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b11 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 11 (b11 place_forward) (instrs_b11 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b11_lockstep cm _, fun x hx => hcode x (code_b11 x hx)⟩

noncomputable def instrs_b12 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 12)) (π.pc code 135) [0xF3, 0x41, 0x0F, 0x10, 0x44, 0x0E, 0x08] (o_b12_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 136) [0xF3, 0x0F, 0x59, 0xC0] (o_b12_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 137) [0xF3, 0x0F, 0x58, 0xC8] 1 (t_b12 π)))

theorem instrs_b12_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b12 place_forward) :=
  .cons (instr_b12_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b12_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b12 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b12 : ∀ x ∈ codeRange (place_forward.blockAddr code 12) (instrs_b12 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1cf7 15 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b12 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 12 (b12 place_forward) (instrs_b12 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b12_lockstep cm _, fun x hx => hcode x (code_b12 x hx)⟩

noncomputable def instrs_b13 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 13)) (π.pc code 138) [0xF3, 0x0F, 0x5E, 0xCB] (o_b13_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 139) [0xF3, 0x0F, 0x10, 0x05, 0x32, 0x0A, 0x01, 0x00] (o_b13_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 140) [0xF3, 0x0F, 0x58, 0xC1] (o_b13_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 141) [0x66, 0x0F, 0xEF, 0xC9] (o_b13_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 142) [0x0F, 0x2E, 0xC8] (o_b13_4 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 66), (19, 67), (22, 22), (23, 61), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 143) [0x0F, 0x87, 0x5B, 0x14, 0x00, 0x00] 1 (t_b13 π))))))

theorem instrs_b13_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b13 place_forward) :=
  .cons (instr_b13_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b13_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b13_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b13_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b13_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b13 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b13 : ∀ x ∈ codeRange (place_forward.blockAddr code 13) (instrs_b13 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1d06 29 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b13 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 13 (b13 place_forward) (instrs_b13 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b13_lockstep cm _, fun x hx => hcode x (code_b13 x hx)⟩

noncomputable def instrs_b14 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 14)) (π.pc code 144) [0xF3, 0x0F, 0x51, 0xC0] (o_b14_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 145) [0xF3, 0x0F, 0x10, 0x15, 0x71, 0x0A, 0x01, 0x00] (o_b14_1 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 58), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 146) [0xF3, 0x0F, 0x5E, 0xD0] 1 (t_b14 π)))

theorem instrs_b14_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b14 place_forward) :=
  .cons (instr_b14_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b14_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b14 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b14 : ∀ x ∈ codeRange (place_forward.blockAddr code 14) (instrs_b14 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1d23 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b14 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 14 (b14 place_forward) (instrs_b14 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b14_lockstep cm _, fun x hx => hcode x (code_b14 x hx)⟩

noncomputable def instrs_b15 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 15)) (π.pc code 147) [0x8B, 0x7C, 0x24, 0x5C] (o_b15_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 148) [0x83, 0xFF, 0x01] (o_b15_1 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 149) [0x0F, 0x84, 0x75, 0x10, 0x00, 0x00] 1 (t_b15 π)))

theorem instrs_b15_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b15 place_forward) :=
  .cons (instr_b15_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b15 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b15 : ∀ x ∈ codeRange (place_forward.blockAddr code 15) (instrs_b15 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1d33 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b15 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 15 (b15 place_forward) (instrs_b15 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b15_lockstep cm _, fun x hx => hcode x (code_b15 x hx)⟩

noncomputable def instrs_b16 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 16)) (π.pc code 150) [0x4B, 0x8D, 0x54, 0x14, 0x04] (o_b16_0 π)
    (.cons rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 151) [0x48, 0x89, 0xD8] (o_b16_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 152) [0x48, 0x29, 0xD0] (o_b16_2 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 153) [0x48, 0x83, 0xF8, 0x08] (o_b16_3 π)
    (.last rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 154) [0x0F, 0x86, 0x60, 0x10, 0x00, 0x00] 1 (t_b16 π)))))

theorem instrs_b16_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b16 place_forward) :=
  .cons (instr_b16_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b16_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b16_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b16_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b16 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b16 : ∀ x ∈ codeRange (place_forward.blockAddr code 16) (instrs_b16 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1d40 21 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b16 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 16 (b16 place_forward) (instrs_b16 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b16_lockstep cm _, fun x hx => hcode x (code_b16 x hx)⟩

noncomputable def instrs_b17 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 17)) (π.pc code 155) [0x49, 0x8D, 0x56, 0x04] (o_b17_0 π)
    (.cons rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 156) [0x48, 0x89, 0xD8] (o_b17_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 157) [0x48, 0x29, 0xD0] (o_b17_2 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 158) [0x48, 0x83, 0xF8, 0x08] (o_b17_3 π)
    (.last rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 159) [0x0F, 0x86, 0x4C, 0x10, 0x00, 0x00] 1 (t_b17 π)))))

theorem instrs_b17_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b17 place_forward) :=
  .cons (instr_b17_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b17 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b17 : ∀ x ∈ codeRange (place_forward.blockAddr code 17) (instrs_b17 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1d55 20 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b17 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 17 (b17 place_forward) (instrs_b17 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b17_lockstep cm _, fun x hx => hcode x (code_b17 x hx)⟩

noncomputable def instrs_b18 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 18)) (π.pc code 160) [0x41, 0x83, 0xF9, 0x02] (o_b18_0 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 161) [0x0F, 0x86, 0xE9, 0x12, 0x00, 0x00] 1 (t_b18 π))

theorem instrs_b18_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b18 place_forward) :=
  .cons (instr_b18_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b18 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b18 : ∀ x ∈ codeRange (place_forward.blockAddr code 18) (instrs_b18 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1d69 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b18 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 18 (b18 place_forward) (instrs_b18 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b18_lockstep cm _, fun x hx => hcode x (code_b18 x hx)⟩

noncomputable def instrs_b19 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 19)) (π.pc code 162) [0xC1, 0xEF, 0x02] (o_b19_0 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 163) [0x0F, 0x28, 0xCA] (o_b19_1 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 57), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 164) [0x4B, 0x8D, 0x0C, 0x14] (o_b19_2 π)
    (.cons rmap%[(1, 59), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 57), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 165) [0x31, 0xC0] (o_b19_3 π)
    (.cons rmap%[(0, 61), (1, 59), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 57), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 166) [0x89, 0xFA] (o_b19_4 π)
    (.cons rmap%[(0, 61), (1, 59), (2, 63), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 57), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 167) [0x0F, 0xC6, 0xC9, 0x00] (o_b19_5 π)
    (.last rmap%[(0, 61), (1, 59), (2, 63), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 65), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 168) [0x48, 0xC1, 0xE2, 0x04] 1 (t_b19 π)))))))

theorem instrs_b19_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b19 place_forward) :=
  .cons (instr_b19_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b19_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b19_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b19_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b19_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b19_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b19 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b19 : ∀ x ∈ codeRange (place_forward.blockAddr code 19) (instrs_b19 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1d73 22 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b19 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 19 (b19 place_forward) (instrs_b19 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b19_lockstep cm _, fun x hx => hcode x (code_b19 x hx)⟩

noncomputable def instrs_b20 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 20)) (π.pc code 169) [0x41, 0x0F, 0x10, 0x04, 0x06] (o_b20_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 170) [0x0F, 0x10, 0x24, 0x01] (o_b20_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 171) [0x0F, 0x59, 0xC1] (o_b20_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 172) [0x0F, 0x59, 0xC4] (o_b20_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 173) [0x0F, 0x11, 0x04, 0x03] (o_b20_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 174) [0x48, 0x83, 0xC0, 0x10] (o_b20_5 π)
    (.cons rmap%[(0, 66), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 175) [0x48, 0x39, 0xD0] (o_b20_6 π)
    (.last rmap%[(0, 66), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 68), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 176) [0x75, 0xE4] 1 (t_b20 π))))))))

theorem instrs_b20_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b20 place_forward) :=
  .cons (instr_b20_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b20 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b20 : ∀ x ∈ codeRange (place_forward.blockAddr code 20) (instrs_b20 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1d89 28 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b20 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 20 (b20 place_forward) (instrs_b20 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b20_lockstep cm _, fun x hx => hcode x (code_b20 x hx)⟩

noncomputable def instrs_b21 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 21)) (π.pc code 177) [0x8B, 0x7C, 0x24, 0x5C] (o_b21_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 178) [0x89, 0xFE] (o_b21_1 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 179) [0x83, 0xE6, 0xFC] (o_b21_2 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 180) [0x89, 0xF0] (o_b21_3 π)
    (.cons rmap%[(0, 61), (1, 1), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 181) [0x39, 0xFE] (o_b21_4 π)
    (.last rmap%[(0, 61), (1, 1), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 182) [0x74, 0x54] 1 (t_b21 π))))))

theorem instrs_b21_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b21 place_forward) :=
  .cons (instr_b21_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b21_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b21_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b21_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b21_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b21 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b21 : ∀ x ∈ codeRange (place_forward.blockAddr code 21) (instrs_b21 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1da5 15 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b21 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 21 (b21 place_forward) (instrs_b21 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b21_lockstep cm _, fun x hx => hcode x (code_b21 x hx)⟩

noncomputable def instrs_b22 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 22)) (π.pc code 183) [0x29, 0xF7] (o_b22_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 184) [0x83, 0xFF, 0x01] (o_b22_1 π)
    (.last rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 185) [0x74, 0x3A] 1 (t_b22 π)))

theorem instrs_b22_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b22 place_forward) :=
  .cons (instr_b22_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b22_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b22 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b22 : ∀ x ∈ codeRange (place_forward.blockAddr code 22) (instrs_b22 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1db4 7 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b22 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 22 (b22 place_forward) (instrs_b22 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b22_lockstep cm _, fun x hx => hcode x (code_b22 x hx)⟩

noncomputable def instrs_b23 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 23)) (π.pc code 186) [0xF3, 0x41, 0x0F, 0x7E, 0x0C, 0x86] (o_b23_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 187) [0x0F, 0x28, 0xC2] (o_b23_1 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 188) [0x49, 0x8D, 0x14, 0x00] (o_b23_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 189) [0x0F, 0xC6, 0xC0, 0xE0] (o_b23_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 190) [0xF3, 0x0F, 0x7E, 0xC0] (o_b23_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 191) [0x0F, 0x59, 0xC8] (o_b23_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 66), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 192) [0xF3, 0x41, 0x0F, 0x7E, 0x04, 0x94] (o_b23_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 68), (24, 66), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 193) [0xF3, 0x0F, 0x7E, 0xC9] (o_b23_7 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 68), (24, 70), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 194) [0x0F, 0x59, 0xC1] (o_b23_8 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 70), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 195) [0x0F, 0x13, 0x04, 0x83] (o_b23_9 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 70), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 196) [0x40, 0xF6, 0xC7, 0x01] (o_b23_10 π)
    (.last rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 76), (22, 22), (23, 73), (24, 70), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 197) [0x74, 0x1E] 1 (t_b23 π))))))))))))

theorem instrs_b23_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b23 place_forward) :=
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
    (.last (last_b23 cm blockCode) (List.cons_ne_nil _ _))))))))))))

theorem code_b23 : ∀ x ∈ codeRange (place_forward.blockAddr code 23) (instrs_b23 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1dbb 47 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b23 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 23 (b23 place_forward) (instrs_b23 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b23_lockstep cm _, fun x hx => hcode x (code_b23 x hx)⟩

noncomputable def instrs_b24 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 24)) (π.pc code 198) [0x89, 0xF8] (o_b24_0 π)
    (.cons rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 199) [0x4B, 0x8D, 0x0C, 0x14] (o_b24_1 π)
    (.cons rmap%[(0, 55), (1, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 200) [0x83, 0xE0, 0xFE] (o_b24_2 π)
    (.last rmap%[(0, 59), (1, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 201) [0x01, 0xC6] 1 (t_b24 π))))

theorem instrs_b24_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b24 place_forward) :=
  .cons (instr_b24_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b24_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b24_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b24 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b24 : ∀ x ∈ codeRange (place_forward.blockAddr code 24) (instrs_b24 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1dea 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b24 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 24 (b24 place_forward) (instrs_b24 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b24_lockstep cm _, fun x hx => hcode x (code_b24 x hx)⟩

noncomputable def instrs_b25 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 25)) (π.pc code 202) [0x48, 0x63, 0xC6] (o_b25_0 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 203) [0xF3, 0x41, 0x0F, 0x59, 0x14, 0x86] (o_b25_1 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 58), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 204) [0xF3, 0x0F, 0x59, 0x14, 0x81] (o_b25_2 π)
    (.last rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 205) [0xF3, 0x0F, 0x11, 0x14, 0x83] 1 (t_b25 π))))

theorem instrs_b25_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b25 place_forward) :=
  .cons (instr_b25_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b25 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b25 : ∀ x ∈ codeRange (place_forward.blockAddr code 25) (instrs_b25 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1df5 19 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b25 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 25 (b25 place_forward) (instrs_b25 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b25_lockstep cm _, fun x hx => hcode x (code_b25 x hx)⟩

noncomputable def instrs_b26 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 26)) (π.pc code 206) [0x49, 0x8D, 0x45, 0x01] (o_b26_0 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 207) [0x48, 0x89, 0x6C, 0x24, 0x10] (o_b26_1 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 208) [0x44, 0x8B, 0x64, 0x24, 0x5C] (o_b26_2 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 58), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 209) [0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00] (o_b26_3 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 58), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 210) [0x8B, 0x44, 0x24, 0x58] (o_b26_4 π)
    (.cons rmap%[(0, 61), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 58), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 211) [0x4C, 0x89, 0x94, 0x24, 0xC8, 0x00, 0x00, 0x00] (o_b26_5 π)
    (.cons rmap%[(0, 61), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 58), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 212) [0xC1, 0xE8, 0x02] (o_b26_6 π)
    (.cons rmap%[(0, 64), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 58), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 213) [0x4C, 0x89, 0x84, 0x24, 0xB8, 0x00, 0x00, 0x00] (o_b26_7 π)
    (.cons rmap%[(0, 64), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 58), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 214) [0x48, 0xC1, 0xE0, 0x04] (o_b26_8 π)
    (.cons rmap%[(0, 67), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 58), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 215) [0x4C, 0x89, 0xAC, 0x24, 0x00, 0x01, 0x00, 0x00] (o_b26_9 π)
    (.cons rmap%[(0, 67), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 58), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 216) [0x48, 0x89, 0x84, 0x24, 0xA0, 0x00, 0x00, 0x00] (o_b26_10 π)
    (.cons rmap%[(0, 67), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 58), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 217) [0x44, 0x89, 0x8C, 0x24, 0xC0, 0x00, 0x00, 0x00] (o_b26_11 π)
    (.cons rmap%[(0, 67), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 58), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 218) [0x45, 0x89, 0xD9] (o_b26_12 π)
    (.last rmap%[(0, 67), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 72), (10, 10), (11, 11), (12, 58), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 219) [0xF3, 0x0F, 0x11, 0x9C, 0x24, 0xC4, 0x00, 0x00, 0x00] 1 (t_b26 π))))))))))))))

theorem instrs_b26_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b26 place_forward) :=
  .cons (instr_b26_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_11 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_12 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b26 cm blockCode) (List.cons_ne_nil _ _))))))))))))))

theorem code_b26 : ∀ x ∈ codeRange (place_forward.blockAddr code 26) (instrs_b26 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1e08 85 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b26 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 26 (b26 place_forward) (instrs_b26 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b26_lockstep cm _, fun x hx => hcode x (code_b26 x hx)⟩

noncomputable def instrs_b27 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 27)) (π.pc code 220) [0x48, 0x8B, 0x6C, 0x24, 0x70] (o_b27_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 221) [0x48, 0x89, 0xDE] (o_b27_1 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 222) [0x44, 0x89, 0xE2] (o_b27_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 55), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 223) [0x44, 0x89, 0x4C, 0x24, 0x08] (o_b27_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 55), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 224) [0x48, 0x89, 0xEF] (o_b27_4 π)
    (.last rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 55), (6, 57), (7, 62), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 225) [0xE8, 0x3B, 0xEA, 0xFF, 0xFF] 1 (t_b27 π))))))

theorem instrs_b27_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b27 place_forward) :=
  .cons (instr_b27_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b27_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b27_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b27_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b27_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b27 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b27 : ∀ x ∈ codeRange (place_forward.blockAddr code 27) (instrs_b27 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1e5d 24 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b27 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 27 (b27 place_forward) (instrs_b27 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b27_lockstep cm _, fun x hx => hcode x (code_b27 x hx)⟩

noncomputable def instrs_b28 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 28)) (π.pc code 226) [0x4C, 0x8B, 0x6C, 0x24, 0x38] (o_b28_0 π)
    (.cons rmap%[(0, 0), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 227) [0x48, 0x89, 0xEE] (o_b28_1 π)
    (.cons rmap%[(0, 0), (4, 4), (5, 5), (6, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 228) [0x45, 0x89, 0xE0] (o_b28_2 π)
    (.cons rmap%[(0, 0), (4, 4), (5, 5), (6, 57), (8, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 229) [0x4C, 0x8B, 0xBC, 0x24, 0xB0, 0x00, 0x00, 0x00] (o_b28_3 π)
    (.cons rmap%[(0, 0), (4, 4), (5, 5), (6, 57), (8, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 230) [0x44, 0x89, 0xE1] (o_b28_4 π)
    (.cons rmap%[(0, 0), (1, 63), (4, 4), (5, 5), (6, 57), (8, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 231) [0x48, 0x89, 0x6C, 0x24, 0x70] (o_b28_5 π)
    (.cons rmap%[(0, 0), (1, 63), (4, 4), (5, 5), (6, 57), (8, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 232) [0x49, 0x8B, 0x9D, 0xD0, 0x00, 0x00, 0x00] (o_b28_6 π)
    (.cons rmap%[(0, 0), (1, 63), (3, 66), (4, 4), (5, 5), (6, 57), (8, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 233) [0x49, 0x8B, 0x55, 0x40] (o_b28_7 π)
    (.cons rmap%[(0, 0), (1, 63), (2, 68), (3, 66), (4, 4), (5, 5), (6, 57), (8, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 234) [0x49, 0xC1, 0xE7, 0x04] (o_b28_8 π)
    (.cons rmap%[(0, 0), (1, 63), (2, 68), (3, 66), (4, 4), (5, 5), (6, 57), (8, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 235) [0x4C, 0x01, 0xFA] (o_b28_9 π)
    (.cons rmap%[(0, 0), (1, 63), (2, 72), (3, 66), (4, 4), (5, 5), (6, 57), (8, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 236) [0x48, 0x89, 0xDF] (o_b28_10 π)
    (.cons rmap%[(0, 0), (1, 63), (2, 72), (3, 66), (4, 4), (5, 5), (6, 57), (7, 74), (8, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 237) [0x4C, 0x89, 0xBC, 0x24, 0xD0, 0x00, 0x00, 0x00] (o_b28_11 π)
    (.last rmap%[(0, 0), (1, 63), (2, 72), (3, 66), (4, 4), (5, 5), (6, 57), (7, 74), (8, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 238) [0xE8, 0x0E, 0xF8, 0xFF, 0xFF] 1 (t_b28 π)))))))))))))

theorem instrs_b28_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b28 place_forward) :=
  .cons (instr_b28_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b28_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b28_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b28_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b28_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b28_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b28_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b28_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b28_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b28_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b28_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b28_11 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b28 cm blockCode) (List.cons_ne_nil _ _)))))))))))))

theorem code_b28 : ∀ x ∈ codeRange (place_forward.blockAddr code 28) (instrs_b28 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1e75 61 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b28 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 28 (b28 place_forward) (instrs_b28 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b28_lockstep cm _, fun x hx => hcode x (code_b28 x hx)⟩

noncomputable def instrs_b29 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 29)) (π.pc code 239) [0x49, 0x8B, 0xAD, 0xD8, 0x00, 0x00, 0x00] (o_b29_0 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 240) [0x49, 0x8B, 0x55, 0x48] (o_b29_1 π)
    (.cons rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 241) [0x44, 0x89, 0xE1] (o_b29_2 π)
    (.cons rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 242) [0x44, 0x8B, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00] (o_b29_3 π)
    (.cons rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 55), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 243) [0x48, 0x8B, 0x74, 0x24, 0x70] (o_b29_4 π)
    (.cons rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 55), (6, 63), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 244) [0x4C, 0x01, 0xFA] (o_b29_5 π)
    (.cons rmap%[(0, 0), (1, 59), (2, 65), (3, 3), (4, 4), (5, 55), (6, 63), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 245) [0x48, 0x89, 0xEF] (o_b29_6 π)
    (.last rmap%[(0, 0), (1, 59), (2, 65), (3, 3), (4, 4), (5, 55), (6, 63), (7, 67), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 246) [0xE8, 0xE8, 0xF7, 0xFF, 0xFF] 1 (t_b29 π))))))))

theorem instrs_b29_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b29 place_forward) :=
  .cons (instr_b29_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b29_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b29_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b29_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b29_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b29_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b29_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b29 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b29 : ∀ x ∈ codeRange (place_forward.blockAddr code 29) (instrs_b29 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1eb2 38 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b29 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 29 (b29 place_forward) (instrs_b29 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b29_lockstep cm _, fun x hx => hcode x (code_b29 x hx)⟩

noncomputable def instrs_b30 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 30)) (π.pc code 247) [0x4D, 0x03, 0x7D, 0x50] (o_b30_0 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 248) [0x48, 0x8B, 0x74, 0x24, 0x70] (o_b30_1 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 249) [0x44, 0x89, 0xE1] (o_b30_2 π)
    (.cons rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 250) [0x49, 0x8B, 0xBD, 0xE0, 0x00, 0x00, 0x00] (o_b30_3 π)
    (.cons rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 251) [0x44, 0x8B, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00] (o_b30_4 π)
    (.cons rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 61), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 252) [0x4C, 0x89, 0xFA] (o_b30_5 π)
    (.last rmap%[(0, 0), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 57), (7, 61), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 253) [0xE8, 0xC5, 0xF7, 0xFF, 0xFF] 1 (t_b30 π)))))))

theorem instrs_b30_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b30 place_forward) :=
  .cons (instr_b30_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b30_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b30_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b30_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b30_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b30_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b30 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b30 : ∀ x ∈ codeRange (place_forward.blockAddr code 30) (instrs_b30 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1ed8 35 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b30 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 30 (b30 place_forward) (instrs_b30 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b30_lockstep cm _, fun x hx => hcode x (code_b30 x hx)⟩

noncomputable def instrs_b31 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 31)) (π.pc code 254) [0x45, 0x85, 0xE4] (o_b31_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (14, 14), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 255) [0x44, 0x8B, 0x4C, 0x24, 0x08] (o_b31_1 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (14, 14), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 256) [0x0F, 0x8E, 0x5C, 0x01, 0x00, 0x00] 1 (t_b31 π)))

theorem instrs_b31_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b31 place_forward) :=
  .cons (instr_b31_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b31_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b31 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b31 : ∀ x ∈ codeRange (place_forward.blockAddr code 31) (instrs_b31 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1efb 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b31 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 31 (b31 place_forward) (instrs_b31 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b31_lockstep cm _, fun x hx => hcode x (code_b31 x hx)⟩

noncomputable def instrs_b32 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 32)) (π.pc code 257) [0x66, 0x0F, 0xEF, 0xE4] (o_b32_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (24, 24), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 258) [0xF3, 0x0F, 0x10, 0x15, 0x8B, 0x08, 0x01, 0x00] (o_b32_1 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (24, 24), (25, 57), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 259) [0x4C, 0x89, 0x74, 0x24, 0x40] (o_b32_2 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (24, 24), (25, 57), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 260) [0x45, 0x31, 0xED] (o_b32_3 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 14), (22, 22), (24, 24), (25, 57), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 261) [0xF3, 0x41, 0x0F, 0x2A, 0xE1] (o_b32_4 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 14), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 262) [0x49, 0x89, 0xDE] (o_b32_5 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 263) [0x4C, 0x8D, 0xBC, 0x24, 0x28, 0x01, 0x00, 0x00] (o_b32_6 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 264) [0x44, 0x89, 0xCB] (o_b32_7 π)
    (.cons rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 265) [0xF3, 0x0F, 0x11, 0x54, 0x24, 0x20] (o_b32_8 π)
    (.cons rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 266) [0xF3, 0x0F, 0x11, 0x64, 0x24, 0x08] (o_b32_9 π)
    (.cons rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 267) [0x66, 0x0F, 0xEF, 0xE4] (o_b32_10 π)
    (.cons rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 73), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 268) [0xF3, 0x0F, 0x2A, 0x64, 0x24, 0x4C] (o_b32_11 π)
    (.cons rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 76), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 269) [0xF3, 0x0F, 0x11, 0x64, 0x24, 0x18] (o_b32_12 π)
    (.last rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 76), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 270) [0x0F, 0x1F, 0x40, 0x00] 1 (t_b32 π))))))))))))))

theorem instrs_b32_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b32 place_forward) :=
  .cons (instr_b32_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b32_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b32_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b32_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b32_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b32_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b32_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b32_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b32_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b32_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b32_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b32_11 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b32_12 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b32 cm blockCode) (List.cons_ne_nil _ _))))))))))))))

theorem code_b32 : ∀ x ∈ codeRange (place_forward.blockAddr code 32) (instrs_b32 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1f09 71 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b32 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 32 (b32 place_forward) (instrs_b32 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b32_lockstep cm _, fun x hx => hcode x (code_b32 x hx)⟩

noncomputable def instrs_b33 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 33)) (π.pc code 271) [0x44, 0x89, 0xE8] (o_b33_0 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 272) [0xF3, 0x0F, 0x10, 0x05, 0xED, 0x07, 0x01, 0x00] (o_b33_1 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 273) [0x66, 0x0F, 0xEF, 0xC9] (o_b33_2 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 274) [0x99] (o_b33_3 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 275) [0xF7, 0xFB] (o_b33_4 π)
    (.cons rmap%[(0, 64), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 276) [0xF3, 0x0F, 0x2A, 0xCA] (o_b33_5 π)
    (.cons rmap%[(0, 64), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 67), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 277) [0xF3, 0x0F, 0x5E, 0x4C, 0x24, 0x08] (o_b33_6 π)
    (.last rmap%[(0, 64), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 70), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 278) [0xE8, 0x74, 0x4D, 0x00, 0x00] 1 (t_b33 π))))))))

theorem instrs_b33_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b33 place_forward) :=
  .cons (instr_b33_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b33_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b33_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b33_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b33_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b33_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b33_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b33 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b33 : ∀ x ∈ codeRange (place_forward.blockAddr code 33) (instrs_b33 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1f50 33 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b33 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 33 (b33 place_forward) (instrs_b33 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b33_lockstep cm _, fun x hx => hcode x (code_b33 x hx)⟩

noncomputable def instrs_b34 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 34)) (π.pc code 279) [0x4C, 0x89, 0xFE] (o_b34_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 280) [0x48, 0x8D, 0xBC, 0x24, 0x2C, 0x01, 0x00, 0x00] (o_b34_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 281) [0x0F, 0x28, 0xC8] (o_b34_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 282) [0xF3, 0x0F, 0x10, 0x44, 0x24, 0x20] (o_b34_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 283) [0xF3, 0x0F, 0x5E, 0xC1] (o_b34_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 284) [0xF3, 0x0F, 0x59, 0x44, 0x24, 0x18] (o_b34_5 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 285) [0xE8, 0xBC, 0x50, 0x00, 0x00] 1 (t_b34 π)))))))

theorem instrs_b34_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b34 place_forward) :=
  .cons (instr_b34_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b34_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b34_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b34_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b34_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b34_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b34 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b34 : ∀ x ∈ codeRange (place_forward.blockAddr code 34) (instrs_b34 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1f71 35 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b34 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 34 (b34 place_forward) (instrs_b34 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b34_lockstep cm _, fun x hx => hcode x (code_b34 x hx)⟩

noncomputable def instrs_b35 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 35)) (π.pc code 286) [0xF3, 0x0F, 0x10, 0xAC, 0x24, 0x28, 0x01, 0x00, 0x00] (o_b35_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (28, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 287) [0xF3, 0x0F, 0x10, 0xA4, 0x24, 0x2C, 0x01, 0x00, 0x00] (o_b35_1 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 57), (28, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 288) [0x44, 0x39, 0xAC, 0x24, 0x88, 0x00, 0x00, 0x00] (o_b35_2 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (25, 25), (26, 26), (27, 57), (28, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 289) [0x7F, 0x38] 1 (t_b35 π))))

theorem instrs_b35_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b35 place_forward) :=
  .cons (instr_b35_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b35_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b35_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b35 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b35 : ∀ x ∈ codeRange (place_forward.blockAddr code 35) (instrs_b35 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1f94 28 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b35 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 35 (b35 place_forward) (instrs_b35 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b35_lockstep cm _, fun x hx => hcode x (code_b35 x hx)⟩

noncomputable def instrs_b36 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 36)) (π.pc code 290) [0xF3, 0x43, 0x0F, 0x10, 0x34, 0xAE] (o_b36_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 291) [0xF3, 0x43, 0x0F, 0x10, 0x4C, 0xAE, 0x04] (o_b36_1 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 292) [0x0F, 0x28, 0xC5] (o_b36_2 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 293) [0x0F, 0x28, 0xFC] (o_b36_3 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (30, 61), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 294) [0xF3, 0x0F, 0x59, 0xC6] (o_b36_4 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (30, 61), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 295) [0xF3, 0x0F, 0x59, 0xF9] (o_b36_5 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (30, 67), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 296) [0xF3, 0x0F, 0x59, 0xE6] (o_b36_6 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 57), (25, 25), (26, 26), (27, 70), (28, 28), (29, 55), (30, 67), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 297) [0xF3, 0x0F, 0x59, 0xE9] (o_b36_7 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 57), (25, 25), (26, 26), (27, 70), (28, 73), (29, 55), (30, 67), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 298) [0xF3, 0x0F, 0x5C, 0xC7] (o_b36_8 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (24, 57), (25, 25), (26, 26), (27, 70), (28, 73), (29, 55), (30, 67), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 299) [0xF3, 0x0F, 0x58, 0xE5] (o_b36_9 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (24, 57), (25, 25), (26, 26), (27, 79), (28, 73), (29, 55), (30, 67), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 300) [0x0F, 0x14, 0xC4] (o_b36_10 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 81), (24, 57), (25, 25), (26, 26), (27, 79), (28, 73), (29, 55), (30, 67), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 301) [0x43, 0x0F, 0x13, 0x04, 0xAE] (o_b36_11 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 81), (24, 57), (25, 25), (26, 26), (27, 79), (28, 73), (29, 55), (30, 67), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 302) [0xEB, 0x6B] 1 (t_b36 π)))))))))))))

theorem instrs_b36_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b36 place_forward) :=
  .cons (instr_b36_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b36_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b36_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b36_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b36_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b36_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b36_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b36_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b36_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b36_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b36_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b36_11 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b36 cm blockCode) (List.cons_ne_nil _ _)))))))))))))

theorem code_b36 : ∀ x ∈ codeRange (place_forward.blockAddr code 36) (instrs_b36 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1fb0 53 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b36 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 36 (b36 place_forward) (instrs_b36 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b36_lockstep cm _, fun x hx => hcode x (code_b36 x hx)⟩

noncomputable def instrs_b37 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 37)) (π.pc code 303) [0xF3, 0x43, 0x0F, 0x10, 0x04, 0xAE] (o_b37_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 304) [0xF3, 0x43, 0x0F, 0x10, 0x74, 0xAE, 0x04] (o_b37_1 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 305) [0x0F, 0x28, 0xCD] (o_b37_2 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 306) [0x0F, 0x28, 0xFC] (o_b37_3 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 61), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 307) [0xF3, 0x0F, 0x59, 0xFE] (o_b37_4 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 64), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 308) [0xF3, 0x0F, 0x59, 0xC8] (o_b37_5 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 67), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 64), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 309) [0xF3, 0x0F, 0x59, 0xF5] (o_b37_6 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 67), (25, 25), (26, 26), (27, 27), (28, 28), (29, 70), (30, 64), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 310) [0xF3, 0x0F, 0x59, 0xC4] (o_b37_7 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 67), (25, 25), (26, 26), (27, 27), (28, 28), (29, 70), (30, 64), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 311) [0xF3, 0x0F, 0x5C, 0xCF] (o_b37_8 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 76), (25, 25), (26, 26), (27, 27), (28, 28), (29, 70), (30, 64), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 312) [0x0F, 0x28, 0xFC] (o_b37_9 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 76), (25, 25), (26, 26), (27, 27), (28, 28), (29, 70), (30, 78), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 313) [0xF3, 0x0F, 0x58, 0xC6] (o_b37_10 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 81), (24, 76), (25, 25), (26, 26), (27, 27), (28, 28), (29, 70), (30, 78), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 314) [0x0F, 0x14, 0xC8] 1 (t_b37 π))))))))))))

theorem instrs_b37_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b37 place_forward) :=
  .cons (instr_b37_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b37_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b37_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b37_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b37_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b37_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b37_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b37_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b37_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b37_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b37_10 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b37 cm blockCode) (List.cons_ne_nil _ _))))))))))))

theorem code_b37 : ∀ x ∈ codeRange (place_forward.blockAddr code 37) (instrs_b37 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1fe8 49 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b37 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 37 (b37 place_forward) (instrs_b37 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b37_lockstep cm _, fun x hx => hcode x (code_b37 x hx)⟩

noncomputable def instrs_b38 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 38)) (π.pc code 315) [0x43, 0x0F, 0x13, 0x0C, 0xAE] (o_b38_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 316) [0xF3, 0x42, 0x0F, 0x10, 0x44, 0xAD, 0x00] (o_b38_1 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 317) [0xF3, 0x42, 0x0F, 0x10, 0x74, 0xAD, 0x04] (o_b38_2 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 58), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 318) [0x0F, 0x28, 0xCD] (o_b38_3 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 58), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 319) [0xF3, 0x0F, 0x59, 0xC8] (o_b38_4 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 58), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 320) [0xF3, 0x0F, 0x59, 0xFE] (o_b38_5 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 58), (30, 66), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 321) [0xF3, 0x0F, 0x59, 0xC4] (o_b38_6 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 69), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 58), (30, 66), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 322) [0xF3, 0x0F, 0x59, 0xF5] (o_b38_7 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 69), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 72), (30, 66), (31, 31), (32, 32), (39, 71), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 323) [0xF3, 0x0F, 0x5C, 0xCF] (o_b38_8 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 69), (24, 75), (25, 25), (26, 26), (27, 27), (28, 28), (29, 72), (30, 66), (31, 31), (32, 32), (39, 74), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 324) [0xF3, 0x0F, 0x58, 0xC6] (o_b38_9 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 78), (24, 75), (25, 25), (26, 26), (27, 27), (28, 28), (29, 72), (30, 66), (31, 31), (32, 32), (39, 77), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 325) [0x0F, 0x14, 0xC8] (o_b38_10 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 78), (24, 80), (25, 25), (26, 26), (27, 27), (28, 28), (29, 72), (30, 66), (31, 31), (32, 32), (39, 77), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 326) [0x42, 0x0F, 0x13, 0x4C, 0xAD, 0x00] 1 (t_b38 π))))))))))))

theorem instrs_b38_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b38 place_forward) :=
  .cons (instr_b38_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b38_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b38_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b38_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b38_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b38_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b38_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b38_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b38_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b38_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b38_10 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b38 cm blockCode) (List.cons_ne_nil _ _))))))))))))

theorem code_b38 : ∀ x ∈ codeRange (place_forward.blockAddr code 38) (instrs_b38 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2019 55 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b38 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 38 (b38 place_forward) (instrs_b38 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b38_lockstep cm _, fun x hx => hcode x (code_b38 x hx)⟩

noncomputable def instrs_b39 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 39)) (π.pc code 327) [0x49, 0x83, 0xC5, 0x02] (o_b39_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 328) [0x45, 0x39, 0xEC] (o_b39_1 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 329) [0x0F, 0x8F, 0xF3, 0xFE, 0xFF, 0xFF] 1 (t_b39 π)))

theorem instrs_b39_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b39 place_forward) :=
  .cons (instr_b39_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b39_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b39 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b39 : ∀ x ∈ codeRange (place_forward.blockAddr code 39) (instrs_b39 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2050 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b39 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 39 (b39 place_forward) (instrs_b39 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b39_lockstep cm _, fun x hx => hcode x (code_b39 x hx)⟩

noncomputable def instrs_b40 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 40)) (π.pc code 330) [0x4C, 0x8B, 0x74, 0x24, 0x40] (o_b40_0 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (10, 10), (11, 11), (12, 12), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 331) [0x41, 0x89, 0xD9] 1 (t_b40 π))

theorem instrs_b40_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b40 place_forward) :=
  .cons (instr_b40_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b40 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b40 : ∀ x ∈ codeRange (place_forward.blockAddr code 40) (instrs_b40 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x205d 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b40 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 40 (b40 place_forward) (instrs_b40 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b40_lockstep cm _, fun x hx => hcode x (code_b40 x hx)⟩

noncomputable def instrs_b41 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 41)) (π.pc code 332) [0x4C, 0x8B, 0x7C, 0x24, 0x38] (o_b41_0 π)
    (.cons rmap%[(1, 1), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 333) [0x8B, 0x44, 0x24, 0x2C] (o_b41_1 π)
    (.cons rmap%[(0, 57), (1, 1), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 334) [0x48, 0x89, 0xEE] (o_b41_2 π)
    (.cons rmap%[(0, 57), (1, 1), (4, 4), (5, 5), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 335) [0x44, 0x89, 0x4C, 0x24, 0x08] (o_b41_3 π)
    (.cons rmap%[(0, 57), (1, 1), (4, 4), (5, 5), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 336) [0x8B, 0xBC, 0x24, 0x88, 0x00, 0x00, 0x00] (o_b41_4 π)
    (.cons rmap%[(0, 57), (1, 1), (4, 4), (5, 5), (6, 59), (7, 62), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 337) [0x4C, 0x8B, 0x6C, 0x24, 0x30] (o_b41_5 π)
    (.cons rmap%[(0, 57), (1, 1), (4, 4), (5, 5), (6, 59), (7, 62), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 64), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 338) [0x41, 0x0F, 0xAF, 0x47, 0x18] (o_b41_6 π)
    (.cons rmap%[(0, 66), (1, 1), (4, 4), (5, 5), (6, 59), (7, 62), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 64), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 339) [0x49, 0x8B, 0x9F, 0x00, 0x01, 0x00, 0x00] (o_b41_7 π)
    (.cons rmap%[(0, 66), (1, 1), (3, 68), (4, 4), (5, 5), (6, 59), (7, 62), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 64), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 340) [0x4C, 0x89, 0xEA] (o_b41_8 π)
    (.last rmap%[(0, 66), (1, 1), (2, 70), (3, 68), (4, 4), (5, 5), (6, 59), (7, 62), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 64), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 341) [0x0F, 0xAF, 0xC7] 1 (t_b41 π))))))))))

theorem instrs_b41_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b41 place_forward) :=
  .cons (instr_b41_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_8 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b41 cm blockCode) (List.cons_ne_nil _ _))))))))))

theorem code_b41 : ∀ x ∈ codeRange (place_forward.blockAddr code 41) (instrs_b41 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2065 47 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b41 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 41 (b41 place_forward) (instrs_b41 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b41_lockstep cm _, fun x hx => hcode x (code_b41 x hx)⟩

noncomputable def instrs_b42 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 42)) (π.pc code 342) [0x48, 0x8B, 0xBC, 0x24, 0xE8, 0x00, 0x00, 0x00] (o_b42_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 343) [0x48, 0x98] (o_b42_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 344) [0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00] (o_b42_2 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 345) [0x48, 0x01, 0xF8] (o_b42_3 π)
    (.cons rmap%[(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 346) [0x48, 0xC1, 0xE0, 0x02] (o_b42_4 π)
    (.cons rmap%[(0, 62), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 347) [0x48, 0x01, 0xC3] (o_b42_5 π)
    (.cons rmap%[(0, 62), (1, 1), (2, 2), (3, 64), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 348) [0x49, 0x03, 0x87, 0xF8, 0x00, 0x00, 0x00] (o_b42_6 π)
    (.cons rmap%[(0, 66), (1, 1), (2, 2), (3, 64), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 349) [0x48, 0x89, 0xC7] (o_b42_7 π)
    (.last rmap%[(0, 66), (1, 1), (2, 2), (3, 64), (4, 4), (5, 5), (6, 6), (7, 68), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 350) [0xE8, 0xDB, 0x93, 0x00, 0x00] 1 (t_b42 π)))))))))

theorem instrs_b42_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b42 place_forward) :=
  .cons (instr_b42_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b42_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b42_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b42_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b42_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b42_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b42_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b42_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b42 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b42 : ∀ x ∈ codeRange (place_forward.blockAddr code 42) (instrs_b42 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2094 43 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b42 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 42 (b42 place_forward) (instrs_b42 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b42_lockstep cm _, fun x hx => hcode x (code_b42 x hx)⟩

noncomputable def instrs_b43 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 43)) (π.pc code 351) [0x49, 0x8B, 0xB7, 0xE0, 0x00, 0x00, 0x00] (o_b43_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 352) [0x4C, 0x89, 0xEA] (o_b43_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 353) [0x48, 0x89, 0xDF] (o_b43_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 354) [0xE8, 0xC9, 0x93, 0x00, 0x00] 1 (t_b43 π))))

theorem instrs_b43_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b43 place_forward) :=
  .cons (instr_b43_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b43_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b43_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b43 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b43 : ∀ x ∈ codeRange (place_forward.blockAddr code 43) (instrs_b43 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x20bf 18 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b43 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 43 (b43 place_forward) (instrs_b43 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b43_lockstep cm _, fun x hx => hcode x (code_b43 x hx)⟩

noncomputable def instrs_b44 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 44)) (π.pc code 355) [0x44, 0x8B, 0x4C, 0x24, 0x08] (o_b44_0 π)
    (.cons rmap%[(1, 1), (4, 4), (5, 5), (6, 6), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 356) [0x41, 0x8B, 0x57, 0x0C] (o_b44_1 π)
    (.cons rmap%[(1, 1), (2, 57), (4, 4), (5, 5), (6, 6), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 357) [0x45, 0x31, 0xC0] (o_b44_2 π)
    (.cons rmap%[(1, 1), (2, 57), (4, 4), (5, 5), (6, 6), (8, 59), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 358) [0xC7, 0x44, 0x24, 0x48, 0x00, 0x00, 0x00, 0x00] (o_b44_3 π)
    (.cons rmap%[(1, 1), (2, 57), (4, 4), (5, 5), (6, 6), (8, 59), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 359) [0x48, 0x8B, 0x5C, 0x24, 0x38] (o_b44_4 π)
    (.cons rmap%[(1, 1), (2, 57), (3, 62), (4, 4), (5, 5), (6, 6), (8, 59), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 360) [0x44, 0x89, 0xC8] (o_b44_5 π)
    (.cons rmap%[(0, 64), (1, 1), (2, 57), (3, 62), (4, 4), (5, 5), (6, 6), (8, 59), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 361) [0xC1, 0xE8, 0x02] (o_b44_6 π)
    (.cons rmap%[(0, 66), (1, 1), (2, 57), (3, 62), (4, 4), (5, 5), (6, 6), (8, 59), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 362) [0x89, 0x44, 0x24, 0x2C] (o_b44_7 π)
    (.cons rmap%[(0, 66), (1, 1), (2, 57), (3, 62), (4, 4), (5, 5), (6, 6), (8, 59), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 363) [0x85, 0xD2] (o_b44_8 π)
    (.last rmap%[(0, 66), (1, 1), (2, 57), (3, 62), (4, 4), (5, 5), (6, 6), (8, 59), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 69), (20, 70), (21, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 364) [0x0F, 0x8E, 0x19, 0x05, 0x00, 0x00] 1 (t_b44 π))))))))))

theorem instrs_b44_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b44 place_forward) :=
  .cons (instr_b44_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b44_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b44_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b44_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b44_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b44_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b44_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b44_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b44_8 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b44 cm blockCode) (List.cons_ne_nil _ _))))))))))

theorem code_b44 : ∀ x ∈ codeRange (place_forward.blockAddr code 44) (instrs_b44 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x20d1 43 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b44 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 44 (b44 place_forward) (instrs_b44 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b44_lockstep cm _, fun x hx => hcode x (code_b44 x hx)⟩

noncomputable def instrs_b45 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 45)) (π.pc code 365) [0x44, 0x89, 0xA4, 0x24, 0x14, 0x01, 0x00, 0x00] (o_b45_0 π)
    (.cons rmap%[(4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 366) [0x44, 0x89, 0xCB] (o_b45_1 π)
    (.cons rmap%[(3, 56), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 367) [0x4C, 0x8B, 0x8C, 0x24, 0xF0, 0x00, 0x00, 0x00] (o_b45_2 π)
    (.cons rmap%[(3, 56), (4, 4), (5, 5), (6, 6), (8, 8), (9, 58), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 368) [0x4C, 0x89, 0xB4, 0x24, 0x08, 0x01, 0x00, 0x00] (o_b45_3 π)
    (.cons rmap%[(3, 56), (4, 4), (5, 5), (6, 6), (8, 8), (9, 58), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 369) [0x4D, 0x89, 0xC6] (o_b45_4 π)
    (.last rmap%[(3, 56), (4, 4), (5, 5), (6, 6), (8, 8), (9, 58), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 370) [0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00] 1 (t_b45 π))))))

theorem instrs_b45_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b45 place_forward) :=
  .cons (instr_b45_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b45_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b45_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b45_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b45_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b45 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b45 : ∀ x ∈ codeRange (place_forward.blockAddr code 45) (instrs_b45 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x20fc 36 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b45 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 45 (b45 place_forward) (instrs_b45 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b45_lockstep cm _, fun x hx => hcode x (code_b45 x hx)⟩

noncomputable def instrs_b46 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 46)) (π.pc code 371) [0x48, 0x8B, 0x7C, 0x24, 0x38] (o_b46_0 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 372) [0x8B, 0x54, 0x24, 0x48] (o_b46_1 π)
    (.cons rmap%[(2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 373) [0x8B, 0x47, 0x18] (o_b46_2 π)
    (.cons rmap%[(0, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 374) [0x48, 0x8B, 0x8F, 0xE8, 0x00, 0x00, 0x00] (o_b46_3 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 375) [0x4C, 0x8B, 0xBF, 0xD0, 0x00, 0x00, 0x00] (o_b46_4 π)
    (.cons rmap%[(0, 59), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 376) [0x0F, 0xAF, 0xC2] (o_b46_5 π)
    (.cons rmap%[(0, 65), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 377) [0x48, 0x89, 0x4C, 0x24, 0x60] (o_b46_6 π)
    (.cons rmap%[(0, 65), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 378) [0x48, 0x98] (o_b46_7 π)
    (.cons rmap%[(0, 68), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 379) [0x48, 0x8D, 0x0C, 0x81] (o_b46_8 π)
    (.cons rmap%[(0, 68), (1, 70), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 380) [0x48, 0x89, 0x44, 0x24, 0x68] (o_b46_9 π)
    (.cons rmap%[(0, 68), (1, 70), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 381) [0x4A, 0x8D, 0x04, 0xB5, 0x00, 0x00, 0x00, 0x00] (o_b46_10 π)
    (.cons rmap%[(0, 73), (1, 70), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 382) [0x48, 0x89, 0x44, 0x24, 0x20] (o_b46_11 π)
    (.cons rmap%[(0, 73), (1, 70), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 383) [0x8B, 0x44, 0x24, 0x4C] (o_b46_12 π)
    (.cons rmap%[(0, 76), (1, 70), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 384) [0x48, 0x89, 0x4C, 0x24, 0x40] (o_b46_13 π)
    (.cons rmap%[(0, 76), (1, 70), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 385) [0x85, 0xC0] (o_b46_14 π)
    (.last rmap%[(0, 76), (1, 70), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 63), (20, 79), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 386) [0x0F, 0x88, 0xF6, 0x09, 0x00, 0x00] 1 (t_b46 π))))))))))))))))

theorem instrs_b46_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b46 place_forward) :=
  .cons (instr_b46_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b46_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b46_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b46_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b46_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b46_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b46_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b46_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b46_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b46_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b46_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b46_11 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b46_12 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b46_13 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b46_14 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b46 cm blockCode) (List.cons_ne_nil _ _))))))))))))))))

theorem code_b46 : ∀ x ∈ codeRange (place_forward.blockAddr code 46) (instrs_b46 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2120 75 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b46 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 46 (b46 place_forward) (instrs_b46 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b46_lockstep cm _, fun x hx => hcode x (code_b46 x hx)⟩

noncomputable def instrs_b47 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 47)) (π.pc code 387) [0x89, 0xD0] (o_b47_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 388) [0x66, 0x0F, 0xEF, 0xD2] (o_b47_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 389) [0x4C, 0x8B, 0x9F, 0xF8, 0x00, 0x00, 0x00] (o_b47_2 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (11, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 390) [0x48, 0x89, 0xCD] (o_b47_3 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (11, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 391) [0x99] (o_b47_4 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 63), (3, 3), (4, 4), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (11, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 392) [0xF3, 0x0F, 0x2A, 0xD3] (o_b47_5 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 63), (3, 3), (4, 4), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (11, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 393) [0x49, 0x89, 0xCA] (o_b47_6 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 63), (3, 3), (4, 4), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (10, 68), (11, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 394) [0xF7, 0xBC, 0x24, 0x8C, 0x00, 0x00, 0x00] (o_b47_7 π)
    (.cons rmap%[(0, 71), (1, 1), (2, 70), (3, 3), (4, 4), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (10, 68), (11, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 395) [0x0F, 0xAF, 0xC3] (o_b47_8 π)
    (.cons rmap%[(0, 73), (1, 1), (2, 70), (3, 3), (4, 4), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (10, 68), (11, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 396) [0x4C, 0x63, 0xE0] (o_b47_9 π)
    (.cons rmap%[(0, 73), (1, 1), (2, 70), (3, 3), (4, 4), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (10, 68), (11, 59), (12, 75), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 397) [0x48, 0x8B, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00] (o_b47_10 π)
    (.cons rmap%[(0, 77), (1, 1), (2, 70), (3, 3), (4, 4), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (10, 68), (11, 59), (12, 75), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 398) [0x49, 0x01, 0xC4] (o_b47_11 π)
    (.cons rmap%[(0, 77), (1, 1), (2, 70), (3, 3), (4, 4), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (10, 68), (11, 59), (12, 79), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 399) [0x48, 0x8B, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00] (o_b47_12 π)
    (.cons rmap%[(0, 81), (1, 1), (2, 70), (3, 3), (4, 4), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (10, 68), (11, 59), (12, 79), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 400) [0x4C, 0x8D, 0x2C, 0x81] (o_b47_13 π)
    (.cons rmap%[(0, 81), (1, 1), (2, 70), (3, 3), (4, 4), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (10, 68), (11, 59), (12, 79), (13, 83), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 401) [0x85, 0xDB] (o_b47_14 π)
    (.last rmap%[(0, 81), (1, 1), (2, 70), (3, 3), (4, 4), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (10, 68), (11, 59), (12, 79), (13, 83), (14, 14), (15, 15), (19, 85), (20, 86), (21, 87), (22, 22), (23, 23), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 402) [0x0F, 0x8E, 0xDA, 0x09, 0x00, 0x00] 1 (t_b47 π))))))))))))))))

theorem instrs_b47_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b47 place_forward) :=
  .cons (instr_b47_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b47_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b47_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b47_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b47_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b47_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b47_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b47_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b47_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b47_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b47_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b47_11 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b47_12 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b47_13 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b47_14 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b47 cm blockCode) (List.cons_ne_nil _ _))))))))))))))))

theorem code_b47 : ∀ x ∈ codeRange (place_forward.blockAddr code 47) (instrs_b47 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x216b 68 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b47 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 47 (b47 place_forward) (instrs_b47 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b47_lockstep cm _, fun x hx => hcode x (code_b47 x hx)⟩

noncomputable def instrs_b48 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 48)) (π.pc code 403) [0x4C, 0x89, 0xE7] 1 (t_b48 π)

theorem instrs_b48_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b48 place_forward) :=
  .last (last_b48 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b48 : ∀ x ∈ codeRange (place_forward.blockAddr code 48) (instrs_b48 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x21af 3 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b48 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 48 (b48 place_forward) (instrs_b48 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b48_lockstep cm _, fun x hx => hcode x (code_b48 x hx)⟩

noncomputable def instrs_b49 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 49)) (π.pc code 404) [0x83, 0x7C, 0x24, 0x28, 0x02] (o_b49_0 π)
    (.last rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 405) [0x0F, 0x86, 0x1F, 0x01, 0x00, 0x00] 1 (t_b49 π))

theorem instrs_b49_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b49 place_forward) :=
  .cons (instr_b49_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b49 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b49 : ∀ x ∈ codeRange (place_forward.blockAddr code 49) (instrs_b49 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x21b2 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b49 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 49 (b49 place_forward) (instrs_b49 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b49_lockstep cm _, fun x hx => hcode x (code_b49 x hx)⟩

noncomputable def instrs_b50 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 50)) (π.pc code 406) [0x0F, 0x1F, 0x00] 1 (t_b50 π)

theorem instrs_b50_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b50 place_forward) :=
  .last (last_b50 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b50 : ∀ x ∈ codeRange (place_forward.blockAddr code 50) (instrs_b50 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x21bd 3 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b50 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 50 (b50 place_forward) (instrs_b50 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b50_lockstep cm _, fun x hx => hcode x (code_b50 x hx)⟩

noncomputable def instrs_b51 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 51)) (π.pc code 407) [0x48, 0x8B, 0x44, 0x24, 0x20] (o_b51_0 π)
    (.cons rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (27, 27), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 408) [0x8B, 0x54, 0x24, 0x2C] (o_b51_1 π)
    (.cons rmap%[(0, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (27, 27), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 409) [0x49, 0x8D, 0x0C, 0xBB] (o_b51_2 π)
    (.cons rmap%[(0, 55), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (27, 27), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 410) [0x66, 0x0F, 0xEF, 0xC9] (o_b51_3 π)
    (.cons rmap%[(0, 55), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 61), (25, 25), (27, 27), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 411) [0x49, 0x8D, 0x34, 0x07] (o_b51_4 π)
    (.cons rmap%[(0, 55), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 61), (25, 25), (27, 27), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 412) [0x48, 0xC1, 0xE2, 0x04] (o_b51_5 π)
    (.cons rmap%[(0, 55), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 61), (25, 25), (27, 27), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 413) [0x31, 0xC0] (o_b51_6 π)
    (.cons rmap%[(0, 67), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 61), (25, 25), (27, 27), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 414) [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b51_7 π)
    (.cons rmap%[(0, 67), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 61), (25, 25), (27, 27), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 415) [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b51_8 π)
    (.cons rmap%[(0, 67), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 61), (25, 25), (27, 27), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 416) [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b51_9 π)
    (.last rmap%[(0, 67), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 61), (25, 25), (27, 27), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 417) [0x0F, 0x1F, 0x40, 0x00] 1 (t_b51 π)))))))))))

theorem instrs_b51_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b51 place_forward) :=
  .cons (instr_b51_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b51_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b51_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b51_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b51_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b51_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b51_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b51_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b51_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b51_9 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b51 cm blockCode) (List.cons_ne_nil _ _)))))))))))

theorem code_b51 : ∀ x ∈ codeRange (place_forward.blockAddr code 51) (instrs_b51 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x21c0 64 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b51 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 51 (b51 place_forward) (instrs_b51 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b51_lockstep cm _, fun x hx => hcode x (code_b51 x hx)⟩

noncomputable def instrs_b52 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 52)) (π.pc code 418) [0x0F, 0x10, 0x04, 0x06] (o_b52_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (27, 27), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 419) [0x0F, 0x10, 0x2C, 0x01] (o_b52_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (27, 27), (28, 57), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 420) [0x48, 0x83, 0xC0, 0x10] (o_b52_2 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (27, 27), (28, 57), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 421) [0x0F, 0x59, 0xC5] (o_b52_3 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (27, 27), (28, 57), (29, 29), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 422) [0xF3, 0x0F, 0x58, 0xC8] (o_b52_4 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 65), (25, 25), (27, 27), (28, 57), (29, 29), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 423) [0x0F, 0x28, 0xD8] (o_b52_5 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 65), (25, 25), (26, 67), (27, 27), (28, 57), (29, 29), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 424) [0x0F, 0x28, 0xF8] (o_b52_6 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 65), (25, 25), (26, 67), (27, 27), (28, 57), (29, 29), (30, 69), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 425) [0x0F, 0xC6, 0xD8, 0x55] (o_b52_7 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 65), (25, 25), (26, 71), (27, 27), (28, 57), (29, 29), (30, 69), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 426) [0x0F, 0x15, 0xF8] (o_b52_8 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 65), (25, 25), (26, 71), (27, 27), (28, 57), (29, 29), (30, 73), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 427) [0x0F, 0xC6, 0xC0, 0xFF] (o_b52_9 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 75), (24, 65), (25, 25), (26, 71), (27, 27), (28, 57), (29, 29), (30, 73), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 428) [0xF3, 0x0F, 0x58, 0xCB] (o_b52_10 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 75), (24, 78), (25, 25), (26, 71), (27, 27), (28, 57), (29, 29), (30, 73), (31, 31), (32, 32), (39, 77), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 429) [0xF3, 0x0F, 0x58, 0xCF] (o_b52_11 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 75), (24, 81), (25, 25), (26, 71), (27, 27), (28, 57), (29, 29), (30, 73), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 430) [0xF3, 0x0F, 0x58, 0xC8] (o_b52_12 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 75), (24, 84), (25, 25), (26, 71), (27, 27), (28, 57), (29, 29), (30, 73), (31, 31), (32, 32), (39, 83), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 431) [0x48, 0x39, 0xC2] (o_b52_13 π)
    (.last rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 86), (22, 22), (23, 75), (24, 84), (25, 25), (26, 71), (27, 27), (28, 57), (29, 29), (30, 73), (31, 31), (32, 32), (39, 83), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 432) [0x75, 0xCB] 1 (t_b52 π)))))))))))))))

theorem instrs_b52_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b52 place_forward) :=
  .cons (instr_b52_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b52_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b52_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b52_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b52_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b52_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b52_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b52_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b52_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b52_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b52_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b52_11 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b52_12 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b52_13 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b52 cm blockCode) (List.cons_ne_nil _ _)))))))))))))))

theorem code_b52 : ∀ x ∈ codeRange (place_forward.blockAddr code 52) (instrs_b52 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2200 53 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b52 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 52 (b52 place_forward) (instrs_b52 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b52_lockstep cm _, fun x hx => hcode x (code_b52 x hx)⟩

noncomputable def instrs_b53 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 53)) (π.pc code 433) [0x89, 0xD8] (o_b53_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 434) [0x83, 0xE0, 0xFC] (o_b53_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 435) [0xF6, 0xC3, 0x03] (o_b53_2 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 436) [0x74, 0x5B] 1 (t_b53 π))))

theorem instrs_b53_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b53 place_forward) :=
  .cons (instr_b53_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b53_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b53_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b53 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b53 : ∀ x ∈ codeRange (place_forward.blockAddr code 53) (instrs_b53 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2235 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b53 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 53 (b53 place_forward) (instrs_b53 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b53_lockstep cm _, fun x hx => hcode x (code_b53 x hx)⟩

noncomputable def instrs_b54 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 54)) (π.pc code 437) [0x48, 0x63, 0xD0] (o_b54_0 π)
    (.cons rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 438) [0x48, 0x8D, 0x0C, 0x17] (o_b54_1 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 439) [0x4C, 0x01, 0xF2] (o_b54_2 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 440) [0xF3, 0x41, 0x0F, 0x10, 0x04, 0x8B] (o_b54_3 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 441) [0xF3, 0x41, 0x0F, 0x59, 0x04, 0x97] (o_b54_4 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 442) [0x8D, 0x50, 0x01] (o_b54_5 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 66), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 443) [0xF3, 0x0F, 0x58, 0xC8] (o_b54_6 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 66), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 69), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 444) [0x39, 0xD3] (o_b54_7 π)
    (.last rmap%[(0, 0), (1, 57), (2, 66), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (20, 72), (21, 73), (22, 22), (23, 64), (24, 69), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 445) [0x7E, 0x3A] 1 (t_b54 π)))))))))

theorem instrs_b54_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b54 place_forward) :=
  .cons (instr_b54_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b54_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b54_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b54_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b54_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b54_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b54_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b54_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b54 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b54 : ∀ x ∈ codeRange (place_forward.blockAddr code 54) (instrs_b54 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x223f 33 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b54 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 54 (b54 place_forward) (instrs_b54 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b54_lockstep cm _, fun x hx => hcode x (code_b54 x hx)⟩

noncomputable def instrs_b55 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 55)) (π.pc code 446) [0x48, 0x63, 0xD2] (o_b55_0 π)
    (.cons rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 447) [0x83, 0xC0, 0x02] (o_b55_1 π)
    (.cons rmap%[(0, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 448) [0x49, 0x8D, 0x0C, 0x16] (o_b55_2 π)
    (.cons rmap%[(0, 57), (1, 59), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 449) [0x48, 0x01, 0xFA] (o_b55_3 π)
    (.cons rmap%[(0, 57), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 450) [0xF3, 0x41, 0x0F, 0x10, 0x04, 0x8F] (o_b55_4 π)
    (.cons rmap%[(0, 57), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 451) [0xF3, 0x41, 0x0F, 0x59, 0x04, 0x93] (o_b55_5 π)
    (.cons rmap%[(0, 57), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 66), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 452) [0xF3, 0x0F, 0x58, 0xC8] (o_b55_6 π)
    (.cons rmap%[(0, 57), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 66), (24, 69), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 453) [0x39, 0xC3] (o_b55_7 π)
    (.last rmap%[(0, 57), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (20, 72), (21, 73), (22, 22), (23, 66), (24, 69), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 454) [0x7E, 0x19] 1 (t_b55 π)))))))))

theorem instrs_b55_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b55 place_forward) :=
  .cons (instr_b55_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b55_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b55_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b55_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b55_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b55_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b55_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b55_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b55 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b55 : ∀ x ∈ codeRange (place_forward.blockAddr code 55) (instrs_b55 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2260 33 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b55 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 55 (b55 place_forward) (instrs_b55 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b55_lockstep cm _, fun x hx => hcode x (code_b55 x hx)⟩

noncomputable def instrs_b56 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 56)) (π.pc code 455) [0x48, 0x98] (o_b56_0 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 456) [0x4A, 0x8D, 0x14, 0x30] (o_b56_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 457) [0x48, 0x01, 0xF8] (o_b56_2 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 458) [0xF3, 0x41, 0x0F, 0x10, 0x04, 0x97] (o_b56_3 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 459) [0xF3, 0x41, 0x0F, 0x59, 0x04, 0x83] (o_b56_4 π)
    (.last rmap%[(0, 59), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 460) [0xF3, 0x0F, 0x58, 0xC8] 1 (t_b56 π))))))

theorem instrs_b56_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b56 place_forward) :=
  .cons (instr_b56_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b56_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b56_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b56_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b56_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b56 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b56 : ∀ x ∈ codeRange (place_forward.blockAddr code 56) (instrs_b56 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2281 25 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b56 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 56 (b56 place_forward) (instrs_b56 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b56_lockstep cm _, fun x hx => hcode x (code_b56 x hx)⟩

noncomputable def instrs_b57 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 57)) (π.pc code 461) [0x66, 0x0F, 0xEF, 0xC0] (o_b57_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 462) [0x0F, 0x2E, 0xC2] (o_b57_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (19, 59), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 463) [0x0F, 0x87, 0xF6, 0x08, 0x00, 0x00] 1 (t_b57 π)))

theorem instrs_b57_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b57 place_forward) :=
  .cons (instr_b57_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b57_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b57 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b57 : ∀ x ∈ codeRange (place_forward.blockAddr code 57) (instrs_b57 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x229a 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b57 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 57 (b57 place_forward) (instrs_b57 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b57_lockstep cm _, fun x hx => hcode x (code_b57 x hx)⟩

noncomputable def instrs_b58 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 58)) (π.pc code 464) [0x0F, 0x28, 0xC2] (o_b58_0 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 465) [0xF3, 0x0F, 0x51, 0xC0] 1 (t_b58 π))

theorem instrs_b58_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b58 place_forward) :=
  .cons (instr_b58_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b58 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b58 : ∀ x ∈ codeRange (place_forward.blockAddr code 58) (instrs_b58 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x22a7 7 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b58 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 58 (b58 place_forward) (instrs_b58 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b58_lockstep cm _, fun x hx => hcode x (code_b58 x hx)⟩

noncomputable def instrs_b59 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 59)) (π.pc code 466) [0xF3, 0x0F, 0x5E, 0xC8] (o_b59_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 467) [0x48, 0x8B, 0x44, 0x24, 0x10] (o_b59_1 π)
    (.cons rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 468) [0x49, 0x83, 0xC2, 0x04] (o_b59_2 π)
    (.cons rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 60), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 469) [0x48, 0x01, 0xC7] (o_b59_3 π)
    (.cons rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 62), (8, 8), (9, 9), (10, 60), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 470) [0xF3, 0x41, 0x0F, 0x11, 0x4A, 0xFC] (o_b59_4 π)
    (.cons rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 62), (8, 8), (9, 9), (10, 60), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 471) [0x4D, 0x39, 0xEA] (o_b59_5 π)
    (.last rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 62), (8, 8), (9, 9), (10, 60), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 472) [0x74, 0x37] 1 (t_b59 π)))))))

theorem instrs_b59_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b59 place_forward) :=
  .cons (instr_b59_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b59_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b59_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b59_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b59_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b59_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b59 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b59 : ∀ x ∈ codeRange (place_forward.blockAddr code 59) (instrs_b59 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x22ae 27 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b59 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 59 (b59 place_forward) (instrs_b59 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b59_lockstep cm _, fun x hx => hcode x (code_b59 x hx)⟩

noncomputable def instrs_b60 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 60)) (π.pc code 473) [0x66, 0x0F, 0xEF, 0xC9] (o_b60_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 474) [0x85, 0xDB] (o_b60_1 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 475) [0x7E, 0xDD] 1 (t_b60 π)))

theorem instrs_b60_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b60 place_forward) :=
  .cons (instr_b60_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b60_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b60 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b60 : ∀ x ∈ codeRange (place_forward.blockAddr code 60) (instrs_b60 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x22c9 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b60 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 60 (b60 place_forward) (instrs_b60 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b60_lockstep cm _, fun x hx => hcode x (code_b60 x hx)⟩

noncomputable def instrs_b61 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 61)) (π.pc code 476) [0x83, 0x7C, 0x24, 0x28, 0x02] (o_b61_0 π)
    (.last rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 477) [0x0F, 0x87, 0xE4, 0xFE, 0xFF, 0xFF] 1 (t_b61 π))

theorem instrs_b61_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b61 place_forward) :=
  .cons (instr_b61_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b61 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b61 : ∀ x ∈ codeRange (place_forward.blockAddr code 61) (instrs_b61 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x22d1 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b61 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 61 (b61 place_forward) (instrs_b61 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b61_lockstep cm _, fun x hx => hcode x (code_b61 x hx)⟩

noncomputable def instrs_b62 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 62)) (π.pc code 478) [0x31, 0xC0] (o_b62_0 π)
    (.cons rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 479) [0x66, 0x0F, 0xEF, 0xC9] (o_b62_1 π)
    (.last rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 480) [0xE9, 0x58, 0xFF, 0xFF, 0xFF] 1 (t_b62 π)))

theorem instrs_b62_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b62 place_forward) :=
  .cons (instr_b62_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b62_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b62 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b62 : ∀ x ∈ codeRange (place_forward.blockAddr code 62) (instrs_b62 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x22dc 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b62 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 62 (b62 place_forward) (instrs_b62 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b62_lockstep cm _, fun x hx => hcode x (code_b62 x hx)⟩

noncomputable def instrs_b63 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 63)) (π.pc code 481) [0x4D, 0x89, 0xF1] (o_b63_0 π)
    (.cons rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 482) [0x44, 0x89, 0xE3] (o_b63_1 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 57), (4, 4), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 483) [0x48, 0x8B, 0x6C, 0x24, 0x18] (o_b63_2 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 484) [0x4C, 0x8B, 0x74, 0x24, 0x50] (o_b63_3 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 485) [0x4C, 0x8B, 0x64, 0x24, 0x08] (o_b63_4 π)
    (.last rmap%[(1, 1), (2, 2), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 63), (13, 13), (14, 61), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 486) [0x0F, 0x1F, 0x40, 0x00] 1 (t_b63 π))))))

theorem instrs_b63_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b63 place_forward) :=
  .cons (instr_b63_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b63_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b63_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b63_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b63_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b63 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b63 : ∀ x ∈ codeRange (place_forward.blockAddr code 63) (instrs_b63 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x22e7 25 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b63 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 63 (b63 place_forward) (instrs_b63 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b63_lockstep cm _, fun x hx => hcode x (code_b63 x hx)⟩

noncomputable def instrs_b64 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 64)) (π.pc code 487) [0x48, 0x8B, 0x44, 0x24, 0x40] (o_b64_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 488) [0x83, 0x7C, 0x24, 0x58, 0x01] (o_b64_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 57), (20, 58), (21, 59), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 489) [0xF3, 0x0F, 0x10, 0x08] (o_b64_2 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 57), (20, 58), (21, 59), (22, 22), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 490) [0x7E, 0x25] 1 (t_b64 π))))

theorem instrs_b64_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b64 place_forward) :=
  .cons (instr_b64_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b64_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b64_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b64 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b64 : ∀ x ∈ codeRange (place_forward.blockAddr code 64) (instrs_b64 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2300 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b64 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 64 (b64 place_forward) (instrs_b64 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b64_lockstep cm _, fun x hx => hcode x (code_b64 x hx)⟩

noncomputable def instrs_b65 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 65)) (π.pc code 491) [0x48, 0x8B, 0xBC, 0x24, 0x98, 0x00, 0x00, 0x00] (o_b65_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 492) [0x48, 0x8D, 0x14, 0x38] (o_b65_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 493) [0x0F, 0x1F, 0x40, 0x00] 1 (t_b65 π)))

theorem instrs_b65_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b65 place_forward) :=
  .cons (instr_b65_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b65_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b65 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b65 : ∀ x ∈ codeRange (place_forward.blockAddr code 65) (instrs_b65 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2310 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b65 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 65 (b65 place_forward) (instrs_b65 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b65_lockstep cm _, fun x hx => hcode x (code_b65 x hx)⟩

noncomputable def instrs_b66 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 66)) (π.pc code 494) [0xF3, 0x0F, 0x10, 0x40, 0x04] (o_b66_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 495) [0x48, 0x83, 0xC0, 0x04] (o_b66_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 496) [0xF3, 0x0F, 0x5F, 0xC1] (o_b66_2 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 497) [0x0F, 0x28, 0xC8] (o_b66_3 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 60), (24, 62), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 498) [0x48, 0x39, 0xC2] (o_b66_4 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 64), (22, 22), (23, 60), (24, 62), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 499) [0x75, 0xEB] 1 (t_b66 π))))))

theorem instrs_b66_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b66 place_forward) :=
  .cons (instr_b66_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b66_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b66_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b66_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b66_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b66 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b66 : ∀ x ∈ codeRange (place_forward.blockAddr code 66) (instrs_b66 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2320 21 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b66 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 66 (b66 place_forward) (instrs_b66 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b66_lockstep cm _, fun x hx => hcode x (code_b66 x hx)⟩

noncomputable def instrs_b67 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 67)) (π.pc code 500) [0x4C, 0x8B, 0x7C, 0x24, 0x40] (o_b67_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 501) [0x89, 0x5C, 0x24, 0x50] (o_b67_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 502) [0x66, 0x0F, 0xEF, 0xD2] (o_b67_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (24, 24), (25, 58), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 503) [0xF3, 0x0F, 0x11, 0x4C, 0x24, 0x18] (o_b67_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (24, 24), (25, 58), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 504) [0x4C, 0x89, 0xFB] (o_b67_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 61), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (24, 24), (25, 58), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 505) [0x4D, 0x89, 0xCF] (o_b67_5 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 61), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 63), (22, 22), (24, 24), (25, 58), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 506) [0x66, 0x90] 1 (t_b67 π)))))))

theorem instrs_b67_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b67 place_forward) :=
  .cons (instr_b67_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b67_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b67_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b67_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b67_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b67_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b67 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b67 : ∀ x ∈ codeRange (place_forward.blockAddr code 67) (instrs_b67 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2335 27 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b67 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 67 (b67 place_forward) (instrs_b67 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b67_lockstep cm _, fun x hx => hcode x (code_b67 x hx)⟩

noncomputable def instrs_b68 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 68)) (π.pc code 507) [0xF3, 0x0F, 0x10, 0x03] (o_b68_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 508) [0xF3, 0x0F, 0x5C, 0x44, 0x24, 0x18] (o_b68_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 509) [0xF3, 0x0F, 0x11, 0x54, 0x24, 0x08] (o_b68_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 510) [0x48, 0x83, 0xC3, 0x04] (o_b68_3 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 61), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 511) [0xE8, 0xA2, 0x48, 0x00, 0x00] 1 (t_b68 π)))))

theorem instrs_b68_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b68 place_forward) :=
  .cons (instr_b68_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b68_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b68_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b68_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b68 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b68 : ∀ x ∈ codeRange (place_forward.blockAddr code 68) (instrs_b68 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2350 25 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b68 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 68 (b68 place_forward) (instrs_b68 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b68_lockstep cm _, fun x hx => hcode x (code_b68 x hx)⟩

noncomputable def instrs_b69 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 69)) (π.pc code 512) [0xF3, 0x0F, 0x10, 0x54, 0x24, 0x08] (o_b69_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 513) [0xF3, 0x0F, 0x11, 0x43, 0xFC] (o_b69_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 514) [0xF3, 0x0F, 0x58, 0xD0] (o_b69_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 515) [0x49, 0x39, 0xDD] (o_b69_3 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 516) [0x75, 0xD3] 1 (t_b69 π)))))

theorem instrs_b69_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b69 place_forward) :=
  .cons (instr_b69_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b69_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b69_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b69_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b69 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b69 : ∀ x ∈ codeRange (place_forward.blockAddr code 69) (instrs_b69 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2369 20 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b69 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 69 (b69 place_forward) (instrs_b69 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b69_lockstep cm _, fun x hx => hcode x (code_b69 x hx)⟩

noncomputable def instrs_b70 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 70)) (π.pc code 517) [0x83, 0x7C, 0x24, 0x4C, 0x02] (o_b70_0 π)
    (.cons rmap%[(4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 518) [0x8B, 0x5C, 0x24, 0x50] (o_b70_1 π)
    (.cons rmap%[(3, 58), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 519) [0x4D, 0x89, 0xF9] (o_b70_2 π)
    (.last rmap%[(3, 58), (4, 4), (5, 5), (9, 60), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 520) [0x0F, 0x86, 0xB1, 0x08, 0x00, 0x00] 1 (t_b70 π))))

theorem instrs_b70_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b70 place_forward) :=
  .cons (instr_b70_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b70_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b70_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b70 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b70 : ∀ x ∈ codeRange (place_forward.blockAddr code 70) (instrs_b70 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x237d 18 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b70 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 70 (b70 place_forward) (instrs_b70 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b70_lockstep cm _, fun x hx => hcode x (code_b70 x hx)⟩

noncomputable def instrs_b71 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 71)) (π.pc code 521) [0x48, 0x8B, 0x44, 0x24, 0x40] (o_b71_0 π)
    (.cons rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 522) [0x48, 0x8B, 0xBC, 0x24, 0xA0, 0x00, 0x00, 0x00] (o_b71_1 π)
    (.cons rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (7, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 523) [0x0F, 0x28, 0xCA] (o_b71_2 π)
    (.cons rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (7, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 524) [0x0F, 0xC6, 0xC9, 0x00] (o_b71_3 π)
    (.cons rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (7, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 525) [0x48, 0x8D, 0x14, 0x38] (o_b71_4 π)
    (.cons rmap%[(0, 55), (2, 63), (3, 3), (4, 4), (5, 5), (7, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 526) [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b71_5 π)
    (.cons rmap%[(0, 55), (2, 63), (3, 3), (4, 4), (5, 5), (7, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 527) [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b71_6 π)
    (.last rmap%[(0, 55), (2, 63), (3, 3), (4, 4), (5, 5), (7, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 528) [0x0F, 0x1F, 0x00] 1 (t_b71 π))))))))

theorem instrs_b71_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b71 place_forward) :=
  .cons (instr_b71_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b71_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b71_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b71_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b71_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b71_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b71_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b71 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b71 : ∀ x ∈ codeRange (place_forward.blockAddr code 71) (instrs_b71 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x238f 49 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b71 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 71 (b71 place_forward) (instrs_b71 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b71_lockstep cm _, fun x hx => hcode x (code_b71 x hx)⟩

noncomputable def instrs_b72 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 72)) (π.pc code 529) [0x0F, 0x10, 0x00] (o_b72_0 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 530) [0x48, 0x83, 0xC0, 0x10] (o_b72_1 π)
    (.cons rmap%[(0, 57), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 531) [0x0F, 0x5E, 0xC1] (o_b72_2 π)
    (.cons rmap%[(0, 57), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 532) [0x0F, 0x11, 0x40, 0xF0] (o_b72_3 π)
    (.cons rmap%[(0, 57), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 533) [0x48, 0x39, 0xD0] (o_b72_4 π)
    (.last rmap%[(0, 57), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 63), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 534) [0x75, 0xED] 1 (t_b72 π))))))

theorem instrs_b72_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b72 place_forward) :=
  .cons (instr_b72_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b72_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b72_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b72_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b72_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b72 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b72 : ∀ x ∈ codeRange (place_forward.blockAddr code 72) (instrs_b72 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x23c0 19 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b72 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 72 (b72 place_forward) (instrs_b72 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b72_lockstep cm _, fun x hx => hcode x (code_b72 x hx)⟩

noncomputable def instrs_b73 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 73)) (π.pc code 535) [0x8B, 0x7C, 0x24, 0x58] (o_b73_0 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 536) [0x89, 0xF8] (o_b73_1 π)
    (.cons rmap%[(0, 57), (3, 3), (4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 537) [0x83, 0xE0, 0xFC] (o_b73_2 π)
    (.cons rmap%[(0, 59), (3, 3), (4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 538) [0x83, 0xE7, 0x03] (o_b73_3 π)
    (.cons rmap%[(0, 59), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 539) [0x89, 0xC2] (o_b73_4 π)
    (.last rmap%[(0, 59), (2, 63), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 540) [0x74, 0x55] 1 (t_b73 π))))))

theorem instrs_b73_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b73 place_forward) :=
  .cons (instr_b73_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b73_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b73_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b73_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b73_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b73 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b73 : ∀ x ∈ codeRange (place_forward.blockAddr code 73) (instrs_b73 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x23d3 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b73 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 73 (b73 place_forward) (instrs_b73 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b73_lockstep cm _, fun x hx => hcode x (code_b73 x hx)⟩

noncomputable def instrs_b74 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 74)) (π.pc code 541) [0x8B, 0x4C, 0x24, 0x58] (o_b74_0 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 542) [0x29, 0xC1] (o_b74_1 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 543) [0x39, 0x44, 0x24, 0x4C] (o_b74_2 π)
    (.last rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 59), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 544) [0x74, 0x31] 1 (t_b74 π))))

theorem instrs_b74_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b74 place_forward) :=
  .cons (instr_b74_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b74_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b74_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b74 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b74 : ∀ x ∈ codeRange (place_forward.blockAddr code 74) (instrs_b74 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x23e3 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b74 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 74 (b74 place_forward) (instrs_b74 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b74_lockstep cm _, fun x hx => hcode x (code_b74 x hx)⟩

noncomputable def instrs_b75 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 75)) (π.pc code 545) [0x48, 0x8B, 0x7C, 0x24, 0x68] (o_b75_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 546) [0x0F, 0x28, 0xCA] (o_b75_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 547) [0x0F, 0xC6, 0xC9, 0xE0] (o_b75_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 548) [0x0F, 0x16, 0x0D, 0x9E, 0x03, 0x01, 0x00] (o_b75_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 549) [0x48, 0x01, 0xF8] (o_b75_4 π)
    (.cons rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 550) [0x48, 0x8B, 0x7C, 0x24, 0x60] (o_b75_5 π)
    (.cons rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 65), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 551) [0xF3, 0x0F, 0x7E, 0x04, 0x87] (o_b75_6 π)
    (.cons rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 65), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 67), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 552) [0x0F, 0x5E, 0xC1] (o_b75_7 π)
    (.cons rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 65), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 70), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 553) [0x0F, 0x13, 0x04, 0x87] (o_b75_8 π)
    (.cons rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 65), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 70), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 554) [0xF6, 0xC1, 0x01] (o_b75_9 π)
    (.last rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 65), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 73), (22, 22), (23, 70), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 555) [0x74, 0x1D] 1 (t_b75 π)))))))))))

theorem instrs_b75_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b75 place_forward) :=
  .cons (instr_b75_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b75_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b75_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b75_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b75_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b75_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b75_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b75_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b75_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b75_9 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b75 cm blockCode) (List.cons_ne_nil _ _)))))))))))

theorem code_b75 : ∀ x ∈ codeRange (place_forward.blockAddr code 75) (instrs_b75 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x23ef 44 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b75 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 75 (b75 place_forward) (instrs_b75 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b75_lockstep cm _, fun x hx => hcode x (code_b75 x hx)⟩

noncomputable def instrs_b76 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 76)) (π.pc code 556) [0x83, 0xE1, 0xFE] (o_b76_0 π)
    (.last rmap%[(1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 557) [0x01, 0xCA] 1 (t_b76 π))

theorem instrs_b76_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b76 place_forward) :=
  .cons (instr_b76_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b76 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b76 : ∀ x ∈ codeRange (place_forward.blockAddr code 76) (instrs_b76 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x241b 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b76 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 76 (b76 place_forward) (instrs_b76 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b76_lockstep cm _, fun x hx => hcode x (code_b76 x hx)⟩

noncomputable def instrs_b77 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 77)) (π.pc code 558) [0x48, 0x8B, 0x44, 0x24, 0x40] (o_b77_0 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 559) [0x48, 0x63, 0xD2] (o_b77_1 π)
    (.cons rmap%[(0, 55), (2, 57), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 560) [0x48, 0x8D, 0x04, 0x90] (o_b77_2 π)
    (.cons rmap%[(0, 59), (2, 57), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 561) [0xF3, 0x0F, 0x10, 0x00] (o_b77_3 π)
    (.cons rmap%[(0, 59), (2, 57), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 562) [0xF3, 0x0F, 0x5E, 0xC2] (o_b77_4 π)
    (.last rmap%[(0, 59), (2, 57), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 563) [0xF3, 0x0F, 0x11, 0x00] 1 (t_b77 π))))))

theorem instrs_b77_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b77 place_forward) :=
  .cons (instr_b77_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b77_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b77_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b77_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b77_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b77 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b77 : ∀ x ∈ codeRange (place_forward.blockAddr code 77) (instrs_b77 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2420 24 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b77 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 77 (b77 place_forward) (instrs_b77 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b77_lockstep cm _, fun x hx => hcode x (code_b77 x hx)⟩

noncomputable def instrs_b78 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 78)) (π.pc code 564) [0x4C, 0x8B, 0x7C, 0x24, 0x38] (o_b78_0 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 565) [0x48, 0x8B, 0x4C, 0x24, 0x20] (o_b78_1 π)
    (.cons rmap%[(0, 0), (1, 57), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 566) [0x4C, 0x89, 0xCA] (o_b78_2 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 567) [0x31, 0xF6] (o_b78_3 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 568) [0x4C, 0x89, 0x4C, 0x24, 0x08] (o_b78_4 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 569) [0x4D, 0x8B, 0x87, 0x90, 0x00, 0x00, 0x00] (o_b78_5 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (8, 64), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 570) [0x4C, 0x01, 0xC1] (o_b78_6 π)
    (.cons rmap%[(0, 0), (1, 66), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (8, 64), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 571) [0x4C, 0x89, 0x44, 0x24, 0x18] (o_b78_7 π)
    (.cons rmap%[(0, 0), (1, 66), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (8, 64), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 572) [0x48, 0x89, 0xCF] (o_b78_8 π)
    (.last rmap%[(0, 0), (1, 66), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 69), (8, 64), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 573) [0xE8, 0x69, 0x90, 0x00, 0x00] 1 (t_b78 π))))))))))

theorem instrs_b78_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b78 place_forward) :=
  .cons (instr_b78_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b78_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b78_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b78_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b78_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b78_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b78_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b78_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b78_8 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b78 cm blockCode) (List.cons_ne_nil _ _))))))))))

theorem code_b78 : ∀ x ∈ codeRange (place_forward.blockAddr code 78) (instrs_b78 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2438 43 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b78 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 78 (b78 place_forward) (instrs_b78 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b78_lockstep cm _, fun x hx => hcode x (code_b78 x hx)⟩

noncomputable def instrs_b79 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 79)) (π.pc code 574) [0x85, 0xDB] (o_b79_0 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 575) [0x4C, 0x8B, 0x4C, 0x24, 0x08] (o_b79_1 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 59), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 576) [0x4D, 0x8B, 0x9F, 0x00, 0x01, 0x00, 0x00] (o_b79_2 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 59), (10, 10), (11, 61), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 577) [0x48, 0x89, 0xC1] (o_b79_3 π)
    (.last rmap%[(0, 0), (1, 63), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 59), (10, 10), (11, 61), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 578) [0x0F, 0x8E, 0x66, 0x01, 0x00, 0x00] 1 (t_b79 π)))))

theorem instrs_b79_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b79 place_forward) :=
  .cons (instr_b79_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b79_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b79_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b79_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b79 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b79 : ∀ x ∈ codeRange (place_forward.blockAddr code 79) (instrs_b79 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2463 23 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b79 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 79 (b79 place_forward) (instrs_b79 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b79_lockstep cm _, fun x hx => hcode x (code_b79 x hx)⟩

noncomputable def instrs_b80 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 80)) (π.pc code 579) [0x8B, 0x54, 0x24, 0x2C] (o_b80_0 π)
    (.cons rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 580) [0x4C, 0x8B, 0x44, 0x24, 0x18] (o_b80_1 π)
    (.cons rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 581) [0x4B, 0x8D, 0x04, 0xA3] (o_b80_2 π)
    (.last rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 582) [0x48, 0xC1, 0xE2, 0x04] 1 (t_b80 π))))

theorem instrs_b80_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b80 place_forward) :=
  .cons (instr_b80_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b80_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b80_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b80 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b80 : ∀ x ∈ codeRange (place_forward.blockAddr code 80) (instrs_b80 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x247a 17 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b80 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 80 (b80 place_forward) (instrs_b80 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b80_lockstep cm _, fun x hx => hcode x (code_b80 x hx)⟩

noncomputable def instrs_b81 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 81)) (π.pc code 583) [0xF3, 0x0F, 0x10, 0x55, 0x00] (o_b81_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 584) [0x83, 0xFB, 0x01] (o_b81_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 57), (22, 22), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 585) [0x0F, 0x84, 0xFD, 0x00, 0x00, 0x00] 1 (t_b81 π)))

theorem instrs_b81_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b81 place_forward) :=
  .cons (instr_b81_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b81_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b81 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b81 : ∀ x ∈ codeRange (place_forward.blockAddr code 81) (instrs_b81 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x248b 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b81 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 81 (b81 place_forward) (instrs_b81 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b81_lockstep cm _, fun x hx => hcode x (code_b81 x hx)⟩

noncomputable def instrs_b82 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 82)) (π.pc code 586) [0x48, 0x8D, 0x78, 0x04] (o_b82_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 587) [0x48, 0x89, 0xCE] (o_b82_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 588) [0x48, 0x29, 0xFE] (o_b82_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 589) [0x48, 0x83, 0xFE, 0x08] (o_b82_3 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 61), (19, 62), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 590) [0x0F, 0x86, 0xE9, 0x00, 0x00, 0x00] 1 (t_b82 π)))))

theorem instrs_b82_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b82 place_forward) :=
  .cons (instr_b82_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b82_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b82_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b82_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b82 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b82 : ∀ x ∈ codeRange (place_forward.blockAddr code 82) (instrs_b82 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2499 20 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b82 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 82 (b82 place_forward) (instrs_b82 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b82_lockstep cm _, fun x hx => hcode x (code_b82 x hx)⟩

noncomputable def instrs_b83 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 83)) (π.pc code 591) [0x83, 0x7C, 0x24, 0x28, 0x02] (o_b83_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 55), (19, 56), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 592) [0x0F, 0x86, 0x9D, 0x06, 0x00, 0x00] 1 (t_b83 π))

theorem instrs_b83_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b83 place_forward) :=
  .cons (instr_b83_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b83 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b83 : ∀ x ∈ codeRange (place_forward.blockAddr code 83) (instrs_b83 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x24ad 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b83 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 83 (b83 place_forward) (instrs_b83 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b83_lockstep cm _, fun x hx => hcode x (code_b83 x hx)⟩

noncomputable def instrs_b84 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 84)) (π.pc code 593) [0x0F, 0x28, 0xCA] (o_b84_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 594) [0x31, 0xF6] (o_b84_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 595) [0x0F, 0xC6, 0xC9, 0x00] (o_b84_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 596) [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b84_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 597) [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b84_4 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 598) [0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] 1 (t_b84 π))))))

theorem instrs_b84_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b84 place_forward) :=
  .cons (instr_b84_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b84_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b84_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b84_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b84_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b84 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b84 : ∀ x ∈ codeRange (place_forward.blockAddr code 84) (instrs_b84 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x24b8 40 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b84 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 84 (b84 place_forward) (instrs_b84 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b84_lockstep cm _, fun x hx => hcode x (code_b84 x hx)⟩

noncomputable def instrs_b85 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 85)) (π.pc code 599) [0x0F, 0x10, 0x04, 0x30] (o_b85_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 600) [0x0F, 0x10, 0x34, 0x31] (o_b85_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 601) [0x0F, 0x59, 0xC1] (o_b85_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 602) [0x0F, 0x58, 0xC6] (o_b85_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 603) [0x0F, 0x11, 0x04, 0x31] (o_b85_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 604) [0x48, 0x83, 0xC6, 0x10] (o_b85_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 66), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 605) [0x48, 0x39, 0xD6] (o_b85_6 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 66), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 68), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 606) [0x75, 0xE5] 1 (t_b85 π))))))))

theorem instrs_b85_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b85 place_forward) :=
  .cons (instr_b85_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b85_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b85_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b85_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b85_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b85_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b85_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b85 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b85 : ∀ x ∈ codeRange (place_forward.blockAddr code 85) (instrs_b85 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x24e0 27 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b85 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 85 (b85 place_forward) (instrs_b85 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b85_lockstep cm _, fun x hx => hcode x (code_b85 x hx)⟩

noncomputable def instrs_b86 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 86)) (π.pc code 607) [0x89, 0xDE] (o_b86_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 608) [0x83, 0xE6, 0xFC] (o_b86_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 609) [0x89, 0xF7] (o_b86_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 610) [0x39, 0xDE] (o_b86_3 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 611) [0x74, 0x5E] 1 (t_b86 π)))))

theorem instrs_b86_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b86 place_forward) :=
  .cons (instr_b86_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b86_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b86_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b86_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b86 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b86 : ∀ x ∈ codeRange (place_forward.blockAddr code 86) (instrs_b86 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x24fb 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b86 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 86 (b86 place_forward) (instrs_b86 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b86_lockstep cm _, fun x hx => hcode x (code_b86 x hx)⟩

noncomputable def instrs_b87 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 87)) (π.pc code 612) [0x41, 0x89, 0xDA] (o_b87_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 613) [0x41, 0x29, 0xF2] (o_b87_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 614) [0x41, 0x83, 0xFA, 0x01] (o_b87_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 615) [0x74, 0x3A] 1 (t_b87 π))))

theorem instrs_b87_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b87 place_forward) :=
  .cons (instr_b87_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b87_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b87_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b87 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b87 : ∀ x ∈ codeRange (place_forward.blockAddr code 87) (instrs_b87 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2506 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b87 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 87 (b87 place_forward) (instrs_b87 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b87_lockstep cm _, fun x hx => hcode x (code_b87 x hx)⟩

noncomputable def instrs_b88 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 88)) (π.pc code 616) [0x4E, 0x8D, 0x3C, 0x37] (o_b88_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 617) [0x4C, 0x01, 0xE7] (o_b88_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 618) [0x0F, 0x28, 0xCA] (o_b88_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 619) [0xF3, 0x41, 0x0F, 0x7E, 0x04, 0xBB] (o_b88_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 61), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 620) [0x0F, 0xC6, 0xC9, 0xE0] (o_b88_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 61), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 621) [0xF3, 0x0F, 0x7E, 0xC9] (o_b88_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 61), (24, 65), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 622) [0x0F, 0x59, 0xC1] (o_b88_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 68), (24, 65), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 623) [0xF3, 0x43, 0x0F, 0x7E, 0x0C, 0xB8] (o_b88_7 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 68), (24, 70), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 624) [0xF3, 0x0F, 0x7E, 0xC0] (o_b88_8 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 72), (24, 70), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 625) [0x0F, 0x58, 0xC1] (o_b88_9 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 75), (24, 70), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 74), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 626) [0x43, 0x0F, 0x13, 0x04, 0xB8] (o_b88_10 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 75), (24, 70), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 74), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 627) [0x41, 0xF6, 0xC2, 0x01] (o_b88_11 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (19, 78), (22, 22), (23, 75), (24, 70), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 74), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 628) [0x74, 0x1F] 1 (t_b88 π)))))))))))))

theorem instrs_b88_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b88 place_forward) :=
  .cons (instr_b88_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b88_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b88_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b88_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b88_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b88_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b88_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b88_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b88_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b88_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b88_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b88_11 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b88 cm blockCode) (List.cons_ne_nil _ _)))))))))))))

theorem code_b88 : ∀ x ∈ codeRange (place_forward.blockAddr code 88) (instrs_b88 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2512 51 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b88 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 88 (b88 place_forward) (instrs_b88 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b88_lockstep cm _, fun x hx => hcode x (code_b88 x hx)⟩

noncomputable def instrs_b89 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 89)) (π.pc code 629) [0x41, 0x83, 0xE2, 0xFE] (o_b89_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 630) [0x44, 0x01, 0xD6] 1 (t_b89 π))

theorem instrs_b89_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b89 place_forward) :=
  .cons (instr_b89_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b89 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b89 : ∀ x ∈ codeRange (place_forward.blockAddr code 89) (instrs_b89 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2545 7 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b89 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 89 (b89 place_forward) (instrs_b89 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b89_lockstep cm _, fun x hx => hcode x (code_b89 x hx)⟩

noncomputable def instrs_b90 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 90)) (π.pc code 631) [0x48, 0x63, 0xF6] (o_b90_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 632) [0x48, 0x8D, 0x3C, 0xB1] (o_b90_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 633) [0x4C, 0x01, 0xE6] (o_b90_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 634) [0xF3, 0x41, 0x0F, 0x59, 0x14, 0xB3] (o_b90_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 635) [0xF3, 0x0F, 0x58, 0x17] (o_b90_4 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 65), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 636) [0xF3, 0x0F, 0x11, 0x17] 1 (t_b90 π))))))

theorem instrs_b90_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b90 place_forward) :=
  .cons (instr_b90_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b90_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b90_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b90_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b90_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b90 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b90 : ∀ x ∈ codeRange (place_forward.blockAddr code 90) (instrs_b90 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x254c 24 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b90 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 90 (b90 place_forward) (instrs_b90 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b90_lockstep cm _, fun x hx => hcode x (code_b90 x hx)⟩

noncomputable def instrs_b91 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 91)) (π.pc code 637) [0x48, 0x8B, 0x7C, 0x24, 0x10] (o_b91_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 638) [0x48, 0x83, 0xC5, 0x04] (o_b91_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 639) [0x49, 0x01, 0xFC] (o_b91_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 640) [0x48, 0x8B, 0x7C, 0x24, 0x30] (o_b91_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 641) [0x48, 0x01, 0xF8] (o_b91_4 π)
    (.cons rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 642) [0x49, 0x39, 0xED] (o_b91_5 π)
    (.last rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 643) [0x74, 0x63] 1 (t_b91 π)))))))

theorem instrs_b91_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b91 place_forward) :=
  .cons (instr_b91_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b91_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b91_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b91_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b91_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b91_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b91 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b91 : ∀ x ∈ codeRange (place_forward.blockAddr code 91) (instrs_b91 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2564 25 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b91 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 91 (b91 place_forward) (instrs_b91 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b91_lockstep cm _, fun x hx => hcode x (code_b91 x hx)⟩

noncomputable def instrs_b92 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 92)) (π.pc code 644) [0x48, 0x8D, 0x78, 0x04] (o_b92_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 645) [0x48, 0x89, 0xCE] (o_b92_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 646) [0xF3, 0x0F, 0x10, 0x55, 0x00] (o_b92_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 647) [0x48, 0x29, 0xFE] (o_b92_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 648) [0x48, 0x83, 0xFE, 0x08] (o_b92_4 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 63), (19, 64), (22, 22), (24, 24), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 649) [0x0F, 0x87, 0x17, 0xFF, 0xFF, 0xFF] 1 (t_b92 π))))))

theorem instrs_b92_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b92 place_forward) :=
  .cons (instr_b92_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b92_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b92_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b92_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b92_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b92 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b92 : ∀ x ∈ codeRange (place_forward.blockAddr code 92) (instrs_b92 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x257d 25 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b92 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 92 (b92 place_forward) (instrs_b92 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b92_lockstep cm _, fun x hx => hcode x (code_b92 x hx)⟩

noncomputable def instrs_b93 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 93)) (π.pc code 650) [0x31, 0xF6] (o_b93_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 651) [0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] 1 (t_b93 π))

theorem instrs_b93_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b93 place_forward) :=
  .cons (instr_b93_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b93 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b93 : ∀ x ∈ codeRange (place_forward.blockAddr code 93) (instrs_b93 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2596 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b93 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 93 (b93 place_forward) (instrs_b93 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b93_lockstep cm _, fun x hx => hcode x (code_b93 x hx)⟩

noncomputable def instrs_b94 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 94)) (π.pc code 652) [0xF3, 0x0F, 0x10, 0x04, 0x30] (o_b94_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 653) [0xF3, 0x0F, 0x59, 0xC2] (o_b94_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 654) [0xF3, 0x0F, 0x58, 0x04, 0x31] (o_b94_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 655) [0xF3, 0x0F, 0x11, 0x04, 0x31] (o_b94_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 656) [0x48, 0x83, 0xC6, 0x04] (o_b94_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 64), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 657) [0x49, 0x39, 0xF1] (o_b94_5 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 64), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 66), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 658) [0x75, 0xE4] 1 (t_b94 π)))))))

theorem instrs_b94_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b94 place_forward) :=
  .cons (instr_b94_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b94_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b94_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b94_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b94_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b94_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b94 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b94 : ∀ x ∈ codeRange (place_forward.blockAddr code 94) (instrs_b94 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x25a0 28 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b94 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 94 (b94 place_forward) (instrs_b94 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b94_lockstep cm _, fun x hx => hcode x (code_b94 x hx)⟩

noncomputable def instrs_b95 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 95)) (π.pc code 659) [0x48, 0x8B, 0x7C, 0x24, 0x10] (o_b95_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 660) [0x48, 0x83, 0xC5, 0x04] (o_b95_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 661) [0x49, 0x01, 0xFC] (o_b95_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 662) [0x48, 0x8B, 0x7C, 0x24, 0x30] (o_b95_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 663) [0x48, 0x01, 0xF8] (o_b95_4 π)
    (.cons rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 664) [0x49, 0x39, 0xED] (o_b95_5 π)
    (.last rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 665) [0x0F, 0x85, 0xB2, 0xFE, 0xFF, 0xFF] 1 (t_b95 π)))))))

theorem instrs_b95_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b95 place_forward) :=
  .cons (instr_b95_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b95_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b95_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b95_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b95_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b95_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b95 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b95 : ∀ x ∈ codeRange (place_forward.blockAddr code 95) (instrs_b95 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x25bc 29 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b95 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 95 (b95 place_forward) (instrs_b95 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b95_lockstep cm _, fun x hx => hcode x (code_b95 x hx)⟩

noncomputable def instrs_b96 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 96)) (π.pc code 666) [0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00] 1 (t_b96 π)

theorem instrs_b96_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b96 place_forward) :=
  .last (last_b96 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b96 : ∀ x ∈ codeRange (place_forward.blockAddr code 96) (instrs_b96 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x25d9 7 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b96 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 96 (b96 place_forward) (instrs_b96 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b96_lockstep cm _, fun x hx => hcode x (code_b96 x hx)⟩

noncomputable def instrs_b97 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 97)) (π.pc code 667) [0x48, 0x8B, 0x7C, 0x24, 0x78] (o_b97_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 668) [0x83, 0x44, 0x24, 0x48, 0x01] (o_b97_1 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 669) [0x8B, 0x44, 0x24, 0x48] (o_b97_2 π)
    (.cons rmap%[(0, 58), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 670) [0x49, 0x01, 0xFE] (o_b97_3 π)
    (.cons rmap%[(0, 58), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 671) [0x48, 0x8B, 0x7C, 0x24, 0x38] (o_b97_4 π)
    (.cons rmap%[(0, 58), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 62), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 672) [0x39, 0x47, 0x0C] (o_b97_5 π)
    (.last rmap%[(0, 58), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 62), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 60), (19, 64), (20, 65), (21, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 673) [0x0F, 0x8F, 0x21, 0xFB, 0xFF, 0xFF] 1 (t_b97 π)))))))

theorem instrs_b97_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b97 place_forward) :=
  .cons (instr_b97_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b97_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b97_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b97_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b97_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b97_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b97 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b97 : ∀ x ∈ codeRange (place_forward.blockAddr code 97) (instrs_b97 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x25e0 31 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b97 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 97 (b97 place_forward) (instrs_b97 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b97_lockstep cm _, fun x hx => hcode x (code_b97 x hx)⟩

noncomputable def instrs_b98 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 98)) (π.pc code 674) [0x4C, 0x8B, 0xB4, 0x24, 0x08, 0x01, 0x00, 0x00] (o_b98_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 675) [0x44, 0x8B, 0xA4, 0x24, 0x14, 0x01, 0x00, 0x00] (o_b98_1 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 57), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 676) [0x41, 0x89, 0xD9] (o_b98_2 π)
    (.last rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 57), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 677) [0x48, 0x89, 0xFB] 1 (t_b98 π))))

theorem instrs_b98_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b98 place_forward) :=
  .cons (instr_b98_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b98_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b98_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b98 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b98 : ∀ x ∈ codeRange (place_forward.blockAddr code 98) (instrs_b98 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x25ff 22 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b98 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 98 (b98 place_forward) (instrs_b98 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b98_lockstep cm _, fun x hx => hcode x (code_b98 x hx)⟩

noncomputable def instrs_b99 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 99)) (π.pc code 678) [0x4C, 0x8B, 0x7C, 0x24, 0x70] (o_b99_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 679) [0x48, 0x8B, 0xB3, 0x90, 0x00, 0x00, 0x00] (o_b99_1 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 680) [0x44, 0x89, 0xE2] (o_b99_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 681) [0x44, 0x89, 0x4C, 0x24, 0x08] (o_b99_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 682) [0x4C, 0x89, 0xFF] (o_b99_4 π)
    (.last rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 62), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 683) [0xE8, 0x7F, 0xE2, 0xFF, 0xFF] 1 (t_b99 π))))))

theorem instrs_b99_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b99 place_forward) :=
  .cons (instr_b99_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b99_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b99_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b99_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b99_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b99 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b99 : ∀ x ∈ codeRange (place_forward.blockAddr code 99) (instrs_b99 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2615 28 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b99 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 99 (b99 place_forward) (instrs_b99 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b99_lockstep cm _, fun x hx => hcode x (code_b99 x hx)⟩

noncomputable def instrs_b100 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 100)) (π.pc code 684) [0x48, 0x89, 0xD8] (o_b100_0 π)
    (.cons rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 685) [0x45, 0x89, 0xE0] (o_b100_1 π)
    (.cons rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 686) [0x44, 0x89, 0xE1] (o_b100_2 π)
    (.cons rmap%[(0, 55), (1, 59), (3, 3), (4, 4), (5, 5), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 687) [0x48, 0x8B, 0x9B, 0x98, 0x00, 0x00, 0x00] (o_b100_3 π)
    (.cons rmap%[(0, 55), (1, 59), (3, 61), (4, 4), (5, 5), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 688) [0x48, 0x8B, 0x94, 0x24, 0xD0, 0x00, 0x00, 0x00] (o_b100_4 π)
    (.cons rmap%[(0, 55), (1, 59), (2, 63), (3, 61), (4, 4), (5, 5), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 689) [0x4C, 0x89, 0xFE] (o_b100_5 π)
    (.cons rmap%[(0, 55), (1, 59), (2, 63), (3, 61), (4, 4), (5, 5), (6, 65), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 690) [0x48, 0x03, 0x50, 0x58] (o_b100_6 π)
    (.cons rmap%[(0, 55), (1, 59), (2, 67), (3, 61), (4, 4), (5, 5), (6, 65), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 691) [0x48, 0x89, 0xDF] (o_b100_7 π)
    (.last rmap%[(0, 55), (1, 59), (2, 67), (3, 61), (4, 4), (5, 5), (6, 65), (7, 69), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 692) [0xE8, 0x68, 0xF0, 0xFF, 0xFF] 1 (t_b100 π)))))))))

theorem instrs_b100_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b100 place_forward) :=
  .cons (instr_b100_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b100_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b100_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b100_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b100_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b100_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b100_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b100_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b100 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b100 : ∀ x ∈ codeRange (place_forward.blockAddr code 100) (instrs_b100 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2631 39 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b100 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 100 (b100 place_forward) (instrs_b100 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b100_lockstep cm _, fun x hx => hcode x (code_b100 x hx)⟩

noncomputable def instrs_b101 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 101)) (π.pc code 693) [0x45, 0x85, 0xE4] (o_b101_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 694) [0x44, 0x8B, 0x4C, 0x24, 0x08] (o_b101_1 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 695) [0x0F, 0x8E, 0x7C, 0x07, 0x00, 0x00] 1 (t_b101 π)))

theorem instrs_b101_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b101 place_forward) :=
  .cons (instr_b101_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b101_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b101 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b101 : ∀ x ∈ codeRange (place_forward.blockAddr code 101) (instrs_b101 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2658 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b101 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 101 (b101 place_forward) (instrs_b101 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b101_lockstep cm _, fun x hx => hcode x (code_b101 x hx)⟩

noncomputable def instrs_b102 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 102)) (π.pc code 696) [0x41, 0x83, 0xFC, 0x01] (o_b102_0 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 697) [0x0F, 0x84, 0xFB, 0x06, 0x00, 0x00] 1 (t_b102 π))

theorem instrs_b102_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b102 place_forward) :=
  .cons (instr_b102_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b102 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b102 : ∀ x ∈ codeRange (place_forward.blockAddr code 102) (instrs_b102 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2666 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b102 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 102 (b102 place_forward) (instrs_b102 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b102_lockstep cm _, fun x hx => hcode x (code_b102 x hx)⟩

noncomputable def instrs_b103 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 103)) (π.pc code 698) [0x48, 0x8D, 0x53, 0x04] (o_b103_0 π)
    (.cons rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 699) [0x4C, 0x89, 0xF0] (o_b103_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 700) [0x48, 0x29, 0xD0] (o_b103_2 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 701) [0x48, 0x83, 0xF8, 0x08] (o_b103_3 π)
    (.last rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 702) [0x0F, 0x86, 0xE7, 0x06, 0x00, 0x00] 1 (t_b103 π)))))

theorem instrs_b103_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b103 place_forward) :=
  .cons (instr_b103_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b103_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b103_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b103_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b103 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b103 : ∀ x ∈ codeRange (place_forward.blockAddr code 103) (instrs_b103 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2670 20 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b103 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 103 (b103 place_forward) (instrs_b103 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b103_lockstep cm _, fun x hx => hcode x (code_b103 x hx)⟩

noncomputable def instrs_b104 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 104)) (π.pc code 703) [0x83, 0xBC, 0x24, 0xC0, 0x00, 0x00, 0x00, 0x02] (o_b104_0 π)
    (.cons rmap%[(3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 704) [0x44, 0x89, 0xE2] (o_b104_1 π)
    (.last rmap%[(2, 58), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 705) [0x0F, 0x86, 0xB3, 0x09, 0x00, 0x00] 1 (t_b104 π)))

theorem instrs_b104_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b104 place_forward) :=
  .cons (instr_b104_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b104_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b104 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b104 : ∀ x ∈ codeRange (place_forward.blockAddr code 104) (instrs_b104 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2684 17 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b104 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 104 (b104 place_forward) (instrs_b104 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b104_lockstep cm _, fun x hx => hcode x (code_b104 x hx)⟩

noncomputable def instrs_b105 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 105)) (π.pc code 706) [0xC1, 0xEA, 0x02] (o_b105_0 π)
    (.cons rmap%[(2, 55), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 707) [0x31, 0xC0] (o_b105_1 π)
    (.last rmap%[(0, 57), (2, 55), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 708) [0x48, 0xC1, 0xE2, 0x04] 1 (t_b105 π)))

theorem instrs_b105_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b105 place_forward) :=
  .cons (instr_b105_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b105_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b105 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b105 : ∀ x ∈ codeRange (place_forward.blockAddr code 105) (instrs_b105 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2695 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b105 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 105 (b105 place_forward) (instrs_b105 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b105_lockstep cm _, fun x hx => hcode x (code_b105 x hx)⟩

noncomputable def instrs_b106 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 106)) (π.pc code 709) [0x41, 0x0F, 0x10, 0x04, 0x06] (o_b106_0 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 710) [0x0F, 0x10, 0x24, 0x03] (o_b106_1 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 711) [0x0F, 0x58, 0xC4] (o_b106_2 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 712) [0x41, 0x0F, 0x11, 0x04, 0x06] (o_b106_3 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 713) [0x48, 0x83, 0xC0, 0x10] (o_b106_4 π)
    (.cons rmap%[(0, 63), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 714) [0x48, 0x39, 0xD0] (o_b106_5 π)
    (.last rmap%[(0, 63), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 715) [0x75, 0xE6] 1 (t_b106 π)))))))

theorem instrs_b106_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b106 place_forward) :=
  .cons (instr_b106_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b106_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b106_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b106_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b106_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b106_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b106 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b106 : ∀ x ∈ codeRange (place_forward.blockAddr code 106) (instrs_b106 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x269e 26 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b106 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 106 (b106 place_forward) (instrs_b106 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b106_lockstep cm _, fun x hx => hcode x (code_b106 x hx)⟩

noncomputable def instrs_b107 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 107)) (π.pc code 716) [0x44, 0x89, 0xE0] (o_b107_0 π)
    (.cons rmap%[(0, 55), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 717) [0x83, 0xE0, 0xFC] (o_b107_1 π)
    (.cons rmap%[(0, 57), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 718) [0x89, 0xC1] (o_b107_2 π)
    (.cons rmap%[(0, 57), (1, 59), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 719) [0x44, 0x39, 0xE0] (o_b107_3 π)
    (.last rmap%[(0, 57), (1, 59), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 720) [0x0F, 0x84, 0x8D, 0x06, 0x00, 0x00] 1 (t_b107 π)))))

theorem instrs_b107_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b107 place_forward) :=
  .cons (instr_b107_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b107_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b107_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b107_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b107 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b107 : ∀ x ∈ codeRange (place_forward.blockAddr code 107) (instrs_b107 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x26b8 17 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b107 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 107 (b107 place_forward) (instrs_b107 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b107_lockstep cm _, fun x hx => hcode x (code_b107 x hx)⟩

noncomputable def instrs_b108 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 108)) (π.pc code 721) [0x44, 0x89, 0xE2] (o_b108_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 722) [0x29, 0xC2] (o_b108_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 723) [0x83, 0xFA, 0x01] (o_b108_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 724) [0x74, 0x1D] 1 (t_b108 π))))

theorem instrs_b108_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b108 place_forward) :=
  .cons (instr_b108_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b108_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b108_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b108 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b108 : ∀ x ∈ codeRange (place_forward.blockAddr code 108) (instrs_b108 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x26c9 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b108 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 108 (b108 place_forward) (instrs_b108 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b108_lockstep cm _, fun x hx => hcode x (code_b108 x hx)⟩

noncomputable def instrs_b109 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 109)) (π.pc code 725) [0xF3, 0x41, 0x0F, 0x7E, 0x0C, 0x8E] (o_b109_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 726) [0xF3, 0x0F, 0x7E, 0x04, 0x8B] (o_b109_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 727) [0x0F, 0x58, 0xC1] (o_b109_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 728) [0x41, 0x0F, 0x13, 0x04, 0x8E] (o_b109_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 729) [0xF6, 0xC2, 0x01] (o_b109_4 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 60), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 730) [0x74, 0x18] 1 (t_b109 π))))))

theorem instrs_b109_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b109 place_forward) :=
  .cons (instr_b109_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b109_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b109_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b109_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b109_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b109 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b109 : ∀ x ∈ codeRange (place_forward.blockAddr code 109) (instrs_b109 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x26d3 24 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b109 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 109 (b109 place_forward) (instrs_b109 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b109_lockstep cm _, fun x hx => hcode x (code_b109 x hx)⟩

noncomputable def instrs_b110 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 110)) (π.pc code 731) [0x83, 0xE2, 0xFE] (o_b110_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 732) [0x01, 0xD0] 1 (t_b110 π))

theorem instrs_b110_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b110 place_forward) :=
  .cons (instr_b110_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b110 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b110 : ∀ x ∈ codeRange (place_forward.blockAddr code 110) (instrs_b110 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x26eb 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b110 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 110 (b110 place_forward) (instrs_b110 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b110_lockstep cm _, fun x hx => hcode x (code_b110 x hx)⟩

noncomputable def instrs_b111 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 111)) (π.pc code 733) [0x48, 0x98] (o_b111_0 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 734) [0x49, 0x8D, 0x14, 0x86] (o_b111_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 735) [0xF3, 0x0F, 0x10, 0x02] (o_b111_2 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 736) [0xF3, 0x0F, 0x58, 0x04, 0x83] (o_b111_3 π)
    (.last rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 737) [0xF3, 0x0F, 0x11, 0x02] 1 (t_b111 π)))))

theorem instrs_b111_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b111 place_forward) :=
  .cons (instr_b111_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b111_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b111_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b111_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b111 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b111 : ∀ x ∈ codeRange (place_forward.blockAddr code 111) (instrs_b111 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x26f0 19 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b111 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 111 (b111 place_forward) (instrs_b111 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b111_lockstep cm _, fun x hx => hcode x (code_b111 x hx)⟩

noncomputable def instrs_b112 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 112)) (π.pc code 738) [0x48, 0x8B, 0x44, 0x24, 0x38] (o_b112_0 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 739) [0x83, 0xBC, 0x24, 0xC0, 0x00, 0x00, 0x00, 0x02] (o_b112_1 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 740) [0x48, 0x8B, 0x68, 0x38] (o_b112_2 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 741) [0x48, 0x8B, 0x98, 0x90, 0x00, 0x00, 0x00] (o_b112_3 π)
    (.last rmap%[(0, 55), (1, 1), (3, 62), (4, 4), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 742) [0x0F, 0x86, 0x0D, 0x09, 0x00, 0x00] 1 (t_b112 π)))))

theorem instrs_b112_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b112 place_forward) :=
  .cons (instr_b112_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b112_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b112_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b112_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b112 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b112 : ∀ x ∈ codeRange (place_forward.blockAddr code 112) (instrs_b112 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2703 30 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b112 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 112 (b112 place_forward) (instrs_b112 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b112_lockstep cm _, fun x hx => hcode x (code_b112 x hx)⟩

noncomputable def instrs_b113 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 113)) (π.pc code 743) [0x44, 0x89, 0xE2] (o_b113_0 π)
    (.cons rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 744) [0x4C, 0x89, 0xF0] (o_b113_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 745) [0x66, 0x0F, 0xEF, 0xC9] (o_b113_2 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 746) [0xC1, 0xEA, 0x02] (o_b113_3 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 747) [0x48, 0xC1, 0xE2, 0x04] (o_b113_4 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 748) [0x4C, 0x01, 0xF2] (o_b113_5 π)
    (.last rmap%[(0, 57), (1, 1), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 749) [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] 1 (t_b113 π)))))))

theorem instrs_b113_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b113 place_forward) :=
  .cons (instr_b113_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b113_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b113_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b113_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b113_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b113_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b113 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b113 : ∀ x ∈ codeRange (place_forward.blockAddr code 113) (instrs_b113 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2721 31 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b113 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 113 (b113 place_forward) (instrs_b113 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b113_lockstep cm _, fun x hx => hcode x (code_b113 x hx)⟩

noncomputable def instrs_b114 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 114)) (π.pc code 750) [0x0F, 0x10, 0x00] (o_b114_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 751) [0x48, 0x83, 0xC0, 0x10] (o_b114_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 752) [0x0F, 0x59, 0xC0] (o_b114_2 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 753) [0xF3, 0x0F, 0x58, 0xC8] (o_b114_3 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 63), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 754) [0x0F, 0x28, 0xD0] (o_b114_4 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 63), (25, 65), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 755) [0x0F, 0xC6, 0xD0, 0x55] (o_b114_5 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 63), (25, 67), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 756) [0xF3, 0x0F, 0x58, 0xCA] (o_b114_6 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 70), (25, 67), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 757) [0x0F, 0x28, 0xD0] (o_b114_7 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 70), (25, 72), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 758) [0x0F, 0x15, 0xD0] (o_b114_8 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 70), (25, 74), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 759) [0x0F, 0xC6, 0xC0, 0xFF] (o_b114_9 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (24, 70), (25, 74), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 760) [0xF3, 0x0F, 0x58, 0xCA] (o_b114_10 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (24, 79), (25, 74), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 761) [0xF3, 0x0F, 0x58, 0xC8] (o_b114_11 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (24, 82), (25, 74), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 762) [0x48, 0x39, 0xD0] (o_b114_12 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 84), (22, 22), (23, 76), (24, 82), (25, 74), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 763) [0x75, 0xD0] 1 (t_b114 π))))))))))))))

theorem instrs_b114_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b114 place_forward) :=
  .cons (instr_b114_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b114_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b114_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b114_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b114_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b114_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b114_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b114_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b114_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b114_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b114_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b114_11 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b114_12 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b114 cm blockCode) (List.cons_ne_nil _ _))))))))))))))

theorem code_b114 : ∀ x ∈ codeRange (place_forward.blockAddr code 114) (instrs_b114 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2740 48 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b114 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 114 (b114 place_forward) (instrs_b114 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b114_lockstep cm _, fun x hx => hcode x (code_b114 x hx)⟩

noncomputable def instrs_b115 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 115)) (π.pc code 764) [0x44, 0x89, 0xE0] (o_b115_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 765) [0x83, 0xE0, 0xFC] (o_b115_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 766) [0x41, 0xF6, 0xC4, 0x03] (o_b115_2 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 767) [0x0F, 0x84, 0x68, 0x05, 0x00, 0x00] 1 (t_b115 π))))

theorem instrs_b115_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b115 place_forward) :=
  .cons (instr_b115_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b115_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b115_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b115 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b115 : ∀ x ∈ codeRange (place_forward.blockAddr code 115) (instrs_b115 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2770 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b115 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 115 (b115 place_forward) (instrs_b115 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b115_lockstep cm _, fun x hx => hcode x (code_b115 x hx)⟩

noncomputable def instrs_b116 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 116)) (π.pc code 768) [0x48, 0x63, 0xC8] (o_b116_0 π)
    (.cons rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 769) [0xF3, 0x41, 0x0F, 0x10, 0x04, 0x8E] (o_b116_1 π)
    (.cons rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 770) [0x48, 0x8D, 0x14, 0x8D, 0x00, 0x00, 0x00, 0x00] (o_b116_2 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 771) [0x8D, 0x48, 0x01] (o_b116_3 π)
    (.cons rmap%[(0, 0), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 772) [0xF3, 0x0F, 0x59, 0xC0] (o_b116_4 π)
    (.cons rmap%[(0, 0), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 773) [0xF3, 0x0F, 0x58, 0xC1] (o_b116_5 π)
    (.cons rmap%[(0, 0), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 774) [0x41, 0x39, 0xCC] (o_b116_6 π)
    (.last rmap%[(0, 0), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 69), (20, 70), (21, 71), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 775) [0x0F, 0x8E, 0xA4, 0x04, 0x00, 0x00] 1 (t_b116 π))))))))

theorem instrs_b116_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b116 place_forward) :=
  .cons (instr_b116_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b116_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b116_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b116_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b116_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b116_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b116_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b116 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b116 : ∀ x ∈ codeRange (place_forward.blockAddr code 116) (instrs_b116 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2780 37 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b116 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 116 (b116 place_forward) (instrs_b116 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b116_lockstep cm _, fun x hx => hcode x (code_b116 x hx)⟩

noncomputable def instrs_b117 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 117)) (π.pc code 776) [0xF3, 0x41, 0x0F, 0x10, 0x4C, 0x16, 0x04] (o_b117_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 777) [0x83, 0xC0, 0x02] (o_b117_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 778) [0xF3, 0x0F, 0x59, 0xC9] (o_b117_2 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 779) [0xF3, 0x0F, 0x58, 0xC8] (o_b117_3 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 780) [0x41, 0x39, 0xC4] (o_b117_4 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 23), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 781) [0x0F, 0x8E, 0xF2, 0x04, 0x00, 0x00] 1 (t_b117 π))))))

theorem instrs_b117_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b117 place_forward) :=
  .cons (instr_b117_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b117_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b117_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b117_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b117_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b117 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b117 : ∀ x ∈ codeRange (place_forward.blockAddr code 117) (instrs_b117 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x27a5 27 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b117 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 117 (b117 place_forward) (instrs_b117 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b117_lockstep cm _, fun x hx => hcode x (code_b117 x hx)⟩

noncomputable def instrs_b118 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 118)) (π.pc code 782) [0xF3, 0x41, 0x0F, 0x10, 0x44, 0x16, 0x08] (o_b118_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 783) [0xF3, 0x0F, 0x59, 0xC0] (o_b118_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 784) [0xF3, 0x0F, 0x58, 0xC1] (o_b118_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 785) [0x66, 0x0F, 0xEF, 0xC9] (o_b118_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 786) [0xF3, 0x0F, 0x5E, 0x84, 0x24, 0xC4, 0x00, 0x00, 0x00] (o_b118_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 66), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 787) [0xF3, 0x0F, 0x58, 0x05, 0x60, 0xFF, 0x00, 0x00] (o_b118_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 69), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 788) [0x0F, 0x2E, 0xC8] (o_b118_6 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 72), (19, 73), (22, 22), (23, 69), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 71), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 789) [0x0F, 0x87, 0xE7, 0x04, 0x00, 0x00] 1 (t_b118 π))))))))

theorem instrs_b118_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b118 place_forward) :=
  .cons (instr_b118_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b118_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b118_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b118_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b118_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b118_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b118_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b118 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b118 : ∀ x ∈ codeRange (place_forward.blockAddr code 118) (instrs_b118 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x27c0 45 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b118 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 118 (b118 place_forward) (instrs_b118 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b118_lockstep cm _, fun x hx => hcode x (code_b118 x hx)⟩

noncomputable def instrs_b119 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 119)) (π.pc code 790) [0xF3, 0x0F, 0x51, 0xC0] (o_b119_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 56), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 791) [0xF3, 0x0F, 0x10, 0x15, 0xA7, 0xFF, 0x00, 0x00] (o_b119_1 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 56), (24, 24), (25, 58), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 792) [0xF3, 0x0F, 0x5E, 0xD0] 1 (t_b119 π)))

theorem instrs_b119_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b119 place_forward) :=
  .cons (instr_b119_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b119_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b119 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b119 : ∀ x ∈ codeRange (place_forward.blockAddr code 119) (instrs_b119 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x27ed 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b119 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 119 (b119 place_forward) (instrs_b119 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b119_lockstep cm _, fun x hx => hcode x (code_b119 x hx)⟩

noncomputable def instrs_b120 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 120)) (π.pc code 793) [0x48, 0x8B, 0xBC, 0x24, 0xC8, 0x00, 0x00, 0x00] (o_b120_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 794) [0x48, 0x89, 0xD8] (o_b120_1 π)
    (.cons rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 795) [0x48, 0x8D, 0x54, 0x3D, 0x04] (o_b120_2 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 796) [0x48, 0x29, 0xD0] (o_b120_3 π)
    (.cons rmap%[(0, 61), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 797) [0x48, 0x83, 0xF8, 0x08] (o_b120_4 π)
    (.last rmap%[(0, 61), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 63), (19, 64), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 798) [0x0F, 0x86, 0x63, 0x04, 0x00, 0x00] 1 (t_b120 π))))))

theorem instrs_b120_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b120 place_forward) :=
  .cons (instr_b120_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b120_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b120_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b120_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b120_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b120 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b120 : ∀ x ∈ codeRange (place_forward.blockAddr code 120) (instrs_b120 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x27fd 29 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b120 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 120 (b120 place_forward) (instrs_b120 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b120_lockstep cm _, fun x hx => hcode x (code_b120 x hx)⟩

noncomputable def instrs_b121 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 121)) (π.pc code 799) [0x49, 0x8D, 0x56, 0x04] (o_b121_0 π)
    (.cons rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 800) [0x48, 0x89, 0xD8] (o_b121_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 801) [0x48, 0x29, 0xD0] (o_b121_2 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 802) [0x48, 0x83, 0xF8, 0x08] (o_b121_3 π)
    (.last rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 61), (19, 62), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 803) [0x0F, 0x86, 0x4F, 0x04, 0x00, 0x00] 1 (t_b121 π)))))

theorem instrs_b121_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b121 place_forward) :=
  .cons (instr_b121_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b121_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b121_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b121_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b121 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b121 : ∀ x ∈ codeRange (place_forward.blockAddr code 121) (instrs_b121 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x281a 20 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b121 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 121 (b121 place_forward) (instrs_b121 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b121_lockstep cm _, fun x hx => hcode x (code_b121 x hx)⟩

noncomputable def instrs_b122 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 122)) (π.pc code 804) [0x83, 0xBC, 0x24, 0xC0, 0x00, 0x00, 0x00, 0x02] (o_b122_0 π)
    (.last rmap%[(3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 55), (19, 56), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 805) [0x0F, 0x86, 0xE6, 0x07, 0x00, 0x00] 1 (t_b122 π))

theorem instrs_b122_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b122 place_forward) :=
  .cons (instr_b122_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b122 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b122 : ∀ x ∈ codeRange (place_forward.blockAddr code 122) (instrs_b122 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x282e 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b122 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 122 (b122 place_forward) (instrs_b122 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b122_lockstep cm _, fun x hx => hcode x (code_b122 x hx)⟩

noncomputable def instrs_b123 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 123)) (π.pc code 806) [0x44, 0x89, 0xE2] (o_b123_0 π)
    (.cons rmap%[(2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 807) [0x0F, 0x28, 0xCA] (o_b123_1 π)
    (.cons rmap%[(2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 57), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 808) [0x48, 0x8D, 0x4C, 0x3D, 0x00] (o_b123_2 π)
    (.cons rmap%[(1, 59), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 57), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 809) [0x31, 0xC0] (o_b123_3 π)
    (.cons rmap%[(0, 61), (1, 59), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 57), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 810) [0xC1, 0xEA, 0x02] (o_b123_4 π)
    (.cons rmap%[(0, 61), (1, 59), (2, 63), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 57), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 811) [0x0F, 0xC6, 0xC9, 0x00] (o_b123_5 π)
    (.last rmap%[(0, 61), (1, 59), (2, 63), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 65), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 812) [0x48, 0xC1, 0xE2, 0x04] 1 (t_b123 π)))))))

theorem instrs_b123_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b123 place_forward) :=
  .cons (instr_b123_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b123_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b123_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b123_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b123_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b123_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b123 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b123 : ∀ x ∈ codeRange (place_forward.blockAddr code 123) (instrs_b123 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x283c 24 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b123 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 123 (b123 place_forward) (instrs_b123 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b123_lockstep cm _, fun x hx => hcode x (code_b123 x hx)⟩

noncomputable def instrs_b124 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 124)) (π.pc code 813) [0x41, 0x0F, 0x10, 0x04, 0x06] (o_b124_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 814) [0x0F, 0x10, 0x24, 0x01] (o_b124_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 815) [0x0F, 0x59, 0xC1] (o_b124_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 816) [0x0F, 0x59, 0xC4] (o_b124_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 817) [0x0F, 0x11, 0x04, 0x03] (o_b124_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 818) [0x48, 0x83, 0xC0, 0x10] (o_b124_5 π)
    (.cons rmap%[(0, 66), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 819) [0x48, 0x39, 0xC2] (o_b124_6 π)
    (.last rmap%[(0, 66), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 68), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 820) [0x75, 0xE4] 1 (t_b124 π))))))))

theorem instrs_b124_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b124 place_forward) :=
  .cons (instr_b124_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b124_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b124_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b124_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b124_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b124_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b124_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b124 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b124 : ∀ x ∈ codeRange (place_forward.blockAddr code 124) (instrs_b124 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2854 28 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b124 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 124 (b124 place_forward) (instrs_b124 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b124_lockstep cm _, fun x hx => hcode x (code_b124 x hx)⟩

noncomputable def instrs_b125 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 125)) (π.pc code 821) [0x44, 0x89, 0xE0] (o_b125_0 π)
    (.cons rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 822) [0x83, 0xE0, 0xFC] (o_b125_1 π)
    (.cons rmap%[(0, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 823) [0x89, 0xC1] (o_b125_2 π)
    (.cons rmap%[(0, 57), (1, 59), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 824) [0x44, 0x39, 0xE0] (o_b125_3 π)
    (.last rmap%[(0, 57), (1, 59), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 825) [0x74, 0x64] 1 (t_b125 π)))))

theorem instrs_b125_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b125 place_forward) :=
  .cons (instr_b125_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b125_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b125_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b125_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b125 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b125 : ∀ x ∈ codeRange (place_forward.blockAddr code 125) (instrs_b125 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2870 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b125 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 125 (b125 place_forward) (instrs_b125 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b125_lockstep cm _, fun x hx => hcode x (code_b125 x hx)⟩

noncomputable def instrs_b126 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 126)) (π.pc code 826) [0x44, 0x89, 0xE2] (o_b126_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 827) [0x29, 0xC2] (o_b126_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 828) [0x83, 0xFA, 0x01] (o_b126_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 829) [0x74, 0x3B] 1 (t_b126 π))))

theorem instrs_b126_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b126 place_forward) :=
  .cons (instr_b126_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b126_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b126_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b126 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b126 : ∀ x ∈ codeRange (place_forward.blockAddr code 126) (instrs_b126 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x287d 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b126 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 126 (b126 place_forward) (instrs_b126 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b126_lockstep cm _, fun x hx => hcode x (code_b126 x hx)⟩

noncomputable def instrs_b127 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 127)) (π.pc code 830) [0xF3, 0x41, 0x0F, 0x7E, 0x0C, 0x8E] (o_b127_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 831) [0x0F, 0x28, 0xC2] (o_b127_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 57), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 832) [0x48, 0x8B, 0xBC, 0x24, 0xB8, 0x00, 0x00, 0x00] (o_b127_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 57), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 833) [0x0F, 0xC6, 0xC0, 0xE0] (o_b127_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 61), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 834) [0xF3, 0x0F, 0x7E, 0xC0] (o_b127_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 835) [0x0F, 0x59, 0xC8] (o_b127_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 66), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 836) [0x48, 0x8D, 0x34, 0x0F] (o_b127_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 68), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 66), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 837) [0xF3, 0x0F, 0x7E, 0x44, 0xB5, 0x00] (o_b127_7 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 68), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 70), (24, 66), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 838) [0xF3, 0x0F, 0x7E, 0xC9] (o_b127_8 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 68), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 70), (24, 72), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 839) [0x0F, 0x59, 0xC1] (o_b127_9 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 68), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 75), (24, 72), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 74), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 840) [0x0F, 0x13, 0x04, 0x8B] (o_b127_10 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 68), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 75), (24, 72), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 74), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 841) [0xF6, 0xC2, 0x01] (o_b127_11 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 68), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 78), (22, 22), (23, 75), (24, 72), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 74), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 842) [0x74, 0x24] 1 (t_b127 π)))))))))))))

theorem instrs_b127_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b127 place_forward) :=
  .cons (instr_b127_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b127_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b127_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b127_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b127_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b127_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b127_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b127_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b127_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b127_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b127_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b127_11 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b127 cm blockCode) (List.cons_ne_nil _ _)))))))))))))

theorem code_b127 : ∀ x ∈ codeRange (place_forward.blockAddr code 127) (instrs_b127 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2887 54 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b127 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 127 (b127 place_forward) (instrs_b127 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b127_lockstep cm _, fun x hx => hcode x (code_b127 x hx)⟩

noncomputable def instrs_b128 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 128)) (π.pc code 843) [0x83, 0xE2, 0xFE] (o_b128_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 844) [0x01, 0xD0] 1 (t_b128 π))

theorem instrs_b128_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b128 place_forward) :=
  .cons (instr_b128_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b128 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b128 : ∀ x ∈ codeRange (place_forward.blockAddr code 128) (instrs_b128 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x28bd 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b128 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 128 (b128 place_forward) (instrs_b128 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b128_lockstep cm _, fun x hx => hcode x (code_b128 x hx)⟩

noncomputable def instrs_b129 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 129)) (π.pc code 845) [0x48, 0x98] (o_b129_0 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 846) [0x48, 0x8B, 0xBC, 0x24, 0xC8, 0x00, 0x00, 0x00] (o_b129_1 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 847) [0xF3, 0x41, 0x0F, 0x59, 0x14, 0x86] (o_b129_2 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 848) [0x48, 0x8D, 0x54, 0x85, 0x00] (o_b129_3 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 62), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 849) [0xF3, 0x0F, 0x59, 0x14, 0x3A] (o_b129_4 π)
    (.last rmap%[(0, 55), (1, 1), (2, 62), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 65), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 850) [0xF3, 0x0F, 0x11, 0x14, 0x83] 1 (t_b129 π))))))

theorem instrs_b129_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b129 place_forward) :=
  .cons (instr_b129_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b129_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b129_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b129_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b129_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b129 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b129 : ∀ x ∈ codeRange (place_forward.blockAddr code 129) (instrs_b129 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x28c2 31 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b129 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 129 (b129 place_forward) (instrs_b129 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b129_lockstep cm _, fun x hx => hcode x (code_b129 x hx)⟩

noncomputable def instrs_b130 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 130)) (π.pc code 851) [0x4C, 0x8B, 0x7C, 0x24, 0x70] (o_b130_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 852) [0x48, 0x89, 0xDE] (o_b130_1 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 853) [0x44, 0x89, 0xE2] (o_b130_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 854) [0x44, 0x89, 0x4C, 0x24, 0x08] (o_b130_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 855) [0x4C, 0x89, 0xFF] (o_b130_4 π)
    (.last rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 62), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 856) [0xE8, 0xB7, 0xDF, 0xFF, 0xFF] 1 (t_b130 π))))))

theorem instrs_b130_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b130 place_forward) :=
  .cons (instr_b130_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b130_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b130_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b130_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b130_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b130 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b130 : ∀ x ∈ codeRange (place_forward.blockAddr code 130) (instrs_b130 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x28e1 24 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b130 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 130 (b130 place_forward) (instrs_b130 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b130_lockstep cm _, fun x hx => hcode x (code_b130 x hx)⟩

noncomputable def instrs_b131 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 131)) (π.pc code 857) [0x48, 0x8B, 0x5C, 0x24, 0x38] (o_b131_0 π)
    (.cons rmap%[(0, 0), (3, 55), (4, 4), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 858) [0x4C, 0x89, 0xFE] (o_b131_1 π)
    (.cons rmap%[(0, 0), (3, 55), (4, 4), (6, 57), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 859) [0x44, 0x89, 0xE1] (o_b131_2 π)
    (.cons rmap%[(0, 0), (1, 59), (3, 55), (4, 4), (6, 57), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 860) [0x4C, 0x8B, 0xAC, 0x24, 0xD0, 0x00, 0x00, 0x00] (o_b131_3 π)
    (.cons rmap%[(0, 0), (1, 59), (3, 55), (4, 4), (6, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 861) [0x44, 0x8B, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00] (o_b131_4 π)
    (.cons rmap%[(0, 0), (1, 59), (3, 55), (4, 4), (6, 57), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 862) [0x4C, 0x89, 0x7C, 0x24, 0x70] (o_b131_5 π)
    (.cons rmap%[(0, 0), (1, 59), (3, 55), (4, 4), (6, 57), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 863) [0x48, 0x8B, 0xAB, 0xA0, 0x00, 0x00, 0x00] (o_b131_6 π)
    (.cons rmap%[(0, 0), (1, 59), (3, 55), (4, 4), (5, 66), (6, 57), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 864) [0x48, 0x8B, 0x53, 0x60] (o_b131_7 π)
    (.cons rmap%[(0, 0), (1, 59), (2, 68), (3, 55), (4, 4), (5, 66), (6, 57), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 865) [0x48, 0x89, 0xEF] (o_b131_8 π)
    (.cons rmap%[(0, 0), (1, 59), (2, 68), (3, 55), (4, 4), (5, 66), (6, 57), (7, 70), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 866) [0x4C, 0x01, 0xEA] (o_b131_9 π)
    (.last rmap%[(0, 0), (1, 59), (2, 72), (3, 55), (4, 4), (5, 66), (6, 57), (7, 70), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 867) [0xE8, 0x91, 0xED, 0xFF, 0xFF] 1 (t_b131 π)))))))))))

theorem instrs_b131_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b131 place_forward) :=
  .cons (instr_b131_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b131_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b131_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b131_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b131_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b131_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b131_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b131_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b131_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b131_9 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b131 cm blockCode) (List.cons_ne_nil _ _)))))))))))

theorem code_b131 : ∀ x ∈ codeRange (place_forward.blockAddr code 131) (instrs_b131 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x28f9 54 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b131 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 131 (b131 place_forward) (instrs_b131 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b131_lockstep cm _, fun x hx => hcode x (code_b131 x hx)⟩

noncomputable def instrs_b132 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 132)) (π.pc code 868) [0x4C, 0x8B, 0xBB, 0xA8, 0x00, 0x00, 0x00] (o_b132_0 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 869) [0x48, 0x8B, 0x53, 0x70] (o_b132_1 π)
    (.cons rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 870) [0x44, 0x89, 0xE1] (o_b132_2 π)
    (.cons rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 871) [0x8B, 0x9C, 0x24, 0x10, 0x01, 0x00, 0x00] (o_b132_3 π)
    (.cons rmap%[(0, 0), (1, 59), (2, 57), (3, 61), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 872) [0x48, 0x8B, 0x74, 0x24, 0x70] (o_b132_4 π)
    (.cons rmap%[(0, 0), (1, 59), (2, 57), (3, 61), (4, 4), (5, 5), (6, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 873) [0x4C, 0x01, 0xEA] (o_b132_5 π)
    (.cons rmap%[(0, 0), (1, 59), (2, 65), (3, 61), (4, 4), (5, 5), (6, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 874) [0x4C, 0x89, 0xFF] (o_b132_6 π)
    (.cons rmap%[(0, 0), (1, 59), (2, 65), (3, 61), (4, 4), (5, 5), (6, 63), (7, 67), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 875) [0x41, 0x89, 0xD8] (o_b132_7 π)
    (.last rmap%[(0, 0), (1, 59), (2, 65), (3, 61), (4, 4), (5, 5), (6, 63), (7, 67), (8, 69), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 876) [0xE8, 0x69, 0xED, 0xFF, 0xFF] 1 (t_b132 π)))))))))

theorem instrs_b132_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b132 place_forward) :=
  .cons (instr_b132_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b132_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b132_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b132_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b132_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b132_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b132_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b132_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b132 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b132 : ∀ x ∈ codeRange (place_forward.blockAddr code 132) (instrs_b132 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x292f 40 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b132 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 132 (b132 place_forward) (instrs_b132 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b132_lockstep cm _, fun x hx => hcode x (code_b132 x hx)⟩

noncomputable def instrs_b133 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 133)) (π.pc code 877) [0x85, 0xDB] (o_b133_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 878) [0x44, 0x8B, 0x4C, 0x24, 0x08] (o_b133_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 879) [0x0F, 0x8E, 0x84, 0x00, 0x00, 0x00] 1 (t_b133 π)))

theorem instrs_b133_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b133 place_forward) :=
  .cons (instr_b133_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b133_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b133 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b133 : ∀ x ∈ codeRange (place_forward.blockAddr code 133) (instrs_b133 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2957 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b133 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 133 (b133 place_forward) (instrs_b133 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b133_lockstep cm _, fun x hx => hcode x (code_b133 x hx)⟩

noncomputable def instrs_b134 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 134)) (π.pc code 880) [0x48, 0x8B, 0x84, 0x24, 0xF8, 0x00, 0x00, 0x00] (o_b134_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (24, 24), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 881) [0xF3, 0x0F, 0x10, 0x15, 0x2C, 0xFE, 0x00, 0x00] (o_b134_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (24, 24), (25, 57), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 882) [0x49, 0x89, 0xED] (o_b134_2 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (24, 24), (25, 57), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 883) [0x48, 0x89, 0x6C, 0x24, 0x20] (o_b134_3 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (24, 24), (25, 57), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 884) [0x48, 0x8D, 0x5C, 0x05, 0x00] (o_b134_4 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 62), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (24, 24), (25, 57), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 885) [0xF3, 0x0F, 0x11, 0x54, 0x24, 0x18] (o_b134_5 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 62), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (24, 24), (25, 57), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 886) [0x4C, 0x89, 0xFD] (o_b134_6 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 62), (4, 4), (5, 65), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (24, 24), (25, 57), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 887) [0x4D, 0x89, 0xEF] (o_b134_7 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 62), (4, 4), (5, 65), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 59), (14, 14), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 888) [0x45, 0x89, 0xCD] 1 (t_b134 π)))))))))

theorem instrs_b134_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b134 place_forward) :=
  .cons (instr_b134_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b134_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b134_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b134_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b134_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b134_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b134_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b134_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b134 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b134 : ∀ x ∈ codeRange (place_forward.blockAddr code 134) (instrs_b134 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2964 44 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b134 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 134 (b134 place_forward) (instrs_b134 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b134_lockstep cm _, fun x hx => hcode x (code_b134 x hx)⟩

noncomputable def instrs_b135 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 135)) (π.pc code 889) [0xF3, 0x41, 0x0F, 0x10, 0x27] (o_b135_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 890) [0x49, 0x83, 0xC7, 0x04] (o_b135_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (24, 24), (25, 25), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 891) [0x48, 0x83, 0xC5, 0x04] (o_b135_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (24, 24), (25, 25), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 892) [0x0F, 0x28, 0xC4] (o_b135_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 893) [0x0F, 0x57, 0x05, 0xF9, 0xFA, 0x00, 0x00] (o_b135_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 894) [0xF3, 0x0F, 0x11, 0x64, 0x24, 0x08] (o_b135_5 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 895) [0xE8, 0x59, 0x42, 0x00, 0x00] 1 (t_b135 π)))))))

theorem instrs_b135_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b135 place_forward) :=
  .cons (instr_b135_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b135_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b135_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b135_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b135_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b135_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b135 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b135 : ∀ x ∈ codeRange (place_forward.blockAddr code 135) (instrs_b135 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2990 34 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b135 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 135 (b135 place_forward) (instrs_b135 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b135_lockstep cm _, fun x hx => hcode x (code_b135 x hx)⟩

noncomputable def instrs_b136 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 136)) (π.pc code 896) [0xF3, 0x0F, 0x10, 0x64, 0x24, 0x18] (o_b136_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 897) [0x0F, 0x28, 0xC8] (o_b136_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 57), (25, 25), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 898) [0xF3, 0x0F, 0x58, 0xCC] (o_b136_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 899) [0xF3, 0x0F, 0x5E, 0xE1] (o_b136_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 900) [0x0F, 0x28, 0xC4] (o_b136_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 60), (25, 25), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 901) [0xF3, 0x0F, 0x10, 0x64, 0x24, 0x08] (o_b136_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 60), (25, 25), (26, 26), (27, 67), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 902) [0xF3, 0x0F, 0x59, 0xC4] (o_b136_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 60), (25, 25), (26, 26), (27, 67), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 903) [0xF3, 0x0F, 0x59, 0x45, 0xFC] (o_b136_7 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 60), (25, 25), (26, 26), (27, 67), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 904) [0xF3, 0x41, 0x0F, 0x11, 0x47, 0xFC] (o_b136_8 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 60), (25, 25), (26, 26), (27, 67), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 905) [0x49, 0x39, 0xDF] (o_b136_9 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 76), (22, 22), (23, 73), (24, 60), (25, 25), (26, 26), (27, 67), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 906) [0x75, 0xB0] 1 (t_b136 π)))))))))))

theorem instrs_b136_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b136 place_forward) :=
  .cons (instr_b136_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b136_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b136_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b136_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b136_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b136_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b136_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b136_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b136_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b136_9 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b136 cm blockCode) (List.cons_ne_nil _ _)))))))))))

theorem code_b136 : ∀ x ∈ codeRange (place_forward.blockAddr code 136) (instrs_b136 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x29b2 46 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b136 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 136 (b136 place_forward) (instrs_b136 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b136_lockstep cm _, fun x hx => hcode x (code_b136 x hx)⟩

noncomputable def instrs_b137 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 137)) (π.pc code 907) [0x48, 0x8B, 0x6C, 0x24, 0x20] (o_b137_0 π)
    (.last rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 908) [0x45, 0x89, 0xE9] 1 (t_b137 π))

theorem instrs_b137_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b137 place_forward) :=
  .cons (instr_b137_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b137 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b137 : ∀ x ∈ codeRange (place_forward.blockAddr code 137) (instrs_b137 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x29e0 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b137 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 137 (b137 place_forward) (instrs_b137 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b137_lockstep cm _, fun x hx => hcode x (code_b137 x hx)⟩

noncomputable def instrs_b138 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 138)) (π.pc code 909) [0x44, 0x8B, 0xAC, 0x24, 0x10, 0x01, 0x00, 0x00] (o_b138_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 910) [0x4C, 0x8B, 0xBC, 0x24, 0xE0, 0x00, 0x00, 0x00] (o_b138_1 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 911) [0x48, 0x89, 0xEE] (o_b138_2 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 912) [0x44, 0x89, 0x4C, 0x24, 0x08] (o_b138_3 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 913) [0x44, 0x89, 0xEA] (o_b138_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 62), (3, 3), (4, 4), (5, 5), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 914) [0x4C, 0x89, 0xFF] (o_b138_5 π)
    (.last rmap%[(0, 0), (1, 1), (2, 62), (3, 3), (4, 4), (5, 5), (6, 59), (7, 64), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 915) [0xE8, 0xA5, 0xDE, 0xFF, 0xFF] 1 (t_b138 π)))))))

theorem instrs_b138_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b138 place_forward) :=
  .cons (instr_b138_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b138_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b138_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b138_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b138_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b138_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b138 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b138 : ∀ x ∈ codeRange (place_forward.blockAddr code 138) (instrs_b138 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x29e8 35 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b138 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 138 (b138 place_forward) (instrs_b138 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b138_lockstep cm _, fun x hx => hcode x (code_b138 x hx)⟩

noncomputable def instrs_b139 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 139)) (π.pc code 916) [0x48, 0x8B, 0x44, 0x24, 0x38] (o_b139_0 π)
    (.cons rmap%[(0, 55), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 917) [0x45, 0x89, 0xE0] (o_b139_1 π)
    (.cons rmap%[(0, 55), (4, 4), (5, 5), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 918) [0x44, 0x89, 0xE9] (o_b139_2 π)
    (.cons rmap%[(0, 55), (1, 59), (4, 4), (5, 5), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 919) [0x48, 0x8B, 0x94, 0x24, 0xD0, 0x00, 0x00, 0x00] (o_b139_3 π)
    (.cons rmap%[(0, 55), (1, 59), (2, 61), (4, 4), (5, 5), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 920) [0x4C, 0x89, 0xFE] (o_b139_4 π)
    (.cons rmap%[(0, 55), (1, 59), (2, 61), (4, 4), (5, 5), (6, 63), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 921) [0x48, 0x8B, 0x98, 0x90, 0x00, 0x00, 0x00] (o_b139_5 π)
    (.cons rmap%[(0, 55), (1, 59), (2, 61), (3, 65), (4, 4), (5, 5), (6, 63), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 922) [0x48, 0x03, 0x50, 0x68] (o_b139_6 π)
    (.cons rmap%[(0, 55), (1, 59), (2, 67), (3, 65), (4, 4), (5, 5), (6, 63), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 923) [0x48, 0x89, 0xDF] (o_b139_7 π)
    (.last rmap%[(0, 55), (1, 59), (2, 67), (3, 65), (4, 4), (5, 5), (6, 63), (7, 69), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 924) [0xE8, 0x8C, 0xEC, 0xFF, 0xFF] 1 (t_b139 π)))))))))

theorem instrs_b139_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b139 place_forward) :=
  .cons (instr_b139_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b139_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b139_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b139_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b139_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b139_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b139_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b139_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b139 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b139 : ∀ x ∈ codeRange (place_forward.blockAddr code 139) (instrs_b139 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2a0b 41 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b139 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 139 (b139 place_forward) (instrs_b139 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b139_lockstep cm _, fun x hx => hcode x (code_b139 x hx)⟩

noncomputable def instrs_b140 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 140)) (π.pc code 925) [0x45, 0x85, 0xE4] (o_b140_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (6, 6), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 926) [0x44, 0x8B, 0x4C, 0x24, 0x08] (o_b140_1 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (6, 6), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 927) [0x0F, 0x8E, 0x90, 0x05, 0x00, 0x00] 1 (t_b140 π)))

theorem instrs_b140_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b140 place_forward) :=
  .cons (instr_b140_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b140_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b140 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b140 : ∀ x ∈ codeRange (place_forward.blockAddr code 140) (instrs_b140 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2a34 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b140 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 140 (b140 place_forward) (instrs_b140 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b140_lockstep cm _, fun x hx => hcode x (code_b140 x hx)⟩

noncomputable def instrs_b141 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 141)) (π.pc code 928) [0x8B, 0x7C, 0x24, 0x5C] (o_b141_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (6, 6), (7, 55), (9, 9), (10, 10), (12, 12), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 929) [0x45, 0x89, 0xCB] (o_b141_1 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (6, 6), (7, 55), (9, 9), (10, 10), (11, 57), (12, 12), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 930) [0x48, 0x8B, 0x6C, 0x24, 0x10] (o_b141_2 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 59), (6, 6), (7, 55), (9, 9), (10, 10), (11, 57), (12, 12), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 931) [0x4C, 0x8B, 0x84, 0x24, 0xB8, 0x00, 0x00, 0x00] (o_b141_3 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 59), (6, 6), (7, 55), (8, 61), (9, 9), (10, 10), (11, 57), (12, 12), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 932) [0x4C, 0x8B, 0xAC, 0x24, 0x00, 0x01, 0x00, 0x00] (o_b141_4 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 59), (6, 6), (7, 55), (8, 61), (9, 9), (10, 10), (11, 57), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 933) [0x44, 0x8B, 0x8C, 0x24, 0xC0, 0x00, 0x00, 0x00] (o_b141_5 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 59), (6, 6), (7, 55), (8, 61), (9, 65), (10, 10), (11, 57), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 934) [0xF3, 0x0F, 0x10, 0x9C, 0x24, 0xC4, 0x00, 0x00, 0x00] (o_b141_6 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 59), (6, 6), (7, 55), (8, 61), (9, 65), (10, 10), (11, 57), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 67), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 935) [0x83, 0xFF, 0x01] (o_b141_7 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 59), (6, 6), (7, 55), (8, 61), (9, 65), (10, 10), (11, 57), (12, 12), (13, 63), (14, 14), (15, 15), (19, 69), (22, 22), (24, 24), (25, 25), (26, 67), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 936) [0x0F, 0x84, 0xB8, 0x02, 0x00, 0x00] 1 (t_b141 π)))))))))

theorem instrs_b141_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b141 place_forward) :=
  .cons (instr_b141_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b141_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b141_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b141_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b141_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b141_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b141_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b141_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b141 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b141 : ∀ x ∈ codeRange (place_forward.blockAddr code 141) (instrs_b141 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2a42 54 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b141 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 141 (b141 place_forward) (instrs_b141 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b141_lockstep cm _, fun x hx => hcode x (code_b141 x hx)⟩

noncomputable def instrs_b142 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 142)) (π.pc code 937) [0x48, 0x8D, 0x53, 0x04] (o_b142_0 π)
    (.cons rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 938) [0x4C, 0x89, 0xF0] (o_b142_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 939) [0x48, 0x29, 0xD0] (o_b142_2 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 940) [0x48, 0x83, 0xF8, 0x08] (o_b142_3 π)
    (.last rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 941) [0x0F, 0x86, 0xA4, 0x02, 0x00, 0x00] 1 (t_b142 π)))))

theorem instrs_b142_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b142 place_forward) :=
  .cons (instr_b142_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b142_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b142_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b142_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b142 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b142 : ∀ x ∈ codeRange (place_forward.blockAddr code 142) (instrs_b142 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2a78 20 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b142 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 142 (b142 place_forward) (instrs_b142 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b142_lockstep cm _, fun x hx => hcode x (code_b142 x hx)⟩

noncomputable def instrs_b143 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 143)) (π.pc code 942) [0x41, 0x83, 0xF9, 0x02] (o_b143_0 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 943) [0x0F, 0x86, 0xBB, 0x05, 0x00, 0x00] 1 (t_b143 π))

theorem instrs_b143_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b143 place_forward) :=
  .cons (instr_b143_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b143 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b143 : ∀ x ∈ codeRange (place_forward.blockAddr code 143) (instrs_b143 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2a8c 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b143 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 143 (b143 place_forward) (instrs_b143 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b143_lockstep cm _, fun x hx => hcode x (code_b143 x hx)⟩

noncomputable def instrs_b144 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 144)) (π.pc code 944) [0xC1, 0xEF, 0x02] (o_b144_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 945) [0x31, 0xC0] (o_b144_1 π)
    (.cons rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 946) [0x89, 0xFA] (o_b144_2 π)
    (.last rmap%[(0, 57), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 947) [0x48, 0xC1, 0xE2, 0x04] 1 (t_b144 π))))

theorem instrs_b144_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b144 place_forward) :=
  .cons (instr_b144_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b144_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b144_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b144 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b144 : ∀ x ∈ codeRange (place_forward.blockAddr code 144) (instrs_b144 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2a96 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b144 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 144 (b144 place_forward) (instrs_b144 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b144_lockstep cm _, fun x hx => hcode x (code_b144 x hx)⟩

noncomputable def instrs_b145 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 145)) (π.pc code 948) [0x0F, 0x10, 0x04, 0x03] (o_b145_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 949) [0x41, 0x0F, 0x10, 0x24, 0x06] (o_b145_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 950) [0x0F, 0x58, 0xC4] (o_b145_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 951) [0x41, 0x0F, 0x11, 0x04, 0x06] (o_b145_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 952) [0x48, 0x83, 0xC0, 0x10] (o_b145_4 π)
    (.cons rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 953) [0x48, 0x39, 0xC2] (o_b145_5 π)
    (.last rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 954) [0x75, 0xE6] 1 (t_b145 π)))))))

theorem instrs_b145_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b145 place_forward) :=
  .cons (instr_b145_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b145_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b145_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b145_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b145_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b145_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b145 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b145 : ∀ x ∈ codeRange (place_forward.blockAddr code 145) (instrs_b145 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2aa1 26 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b145 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 145 (b145 place_forward) (instrs_b145 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b145_lockstep cm _, fun x hx => hcode x (code_b145 x hx)⟩

noncomputable def instrs_b146 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 146)) (π.pc code 955) [0x8B, 0x7C, 0x24, 0x5C] (o_b146_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 956) [0x89, 0xFA] (o_b146_1 π)
    (.cons rmap%[(1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 957) [0x83, 0xE2, 0xFC] (o_b146_2 π)
    (.cons rmap%[(1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 958) [0x89, 0xD0] (o_b146_3 π)
    (.cons rmap%[(0, 61), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 959) [0x39, 0xFA] (o_b146_4 π)
    (.last rmap%[(0, 61), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 960) [0x74, 0x3C] 1 (t_b146 π))))))

theorem instrs_b146_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b146 place_forward) :=
  .cons (instr_b146_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b146_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b146_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b146_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b146_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b146 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b146 : ∀ x ∈ codeRange (place_forward.blockAddr code 146) (instrs_b146 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2abb 15 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b146 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 146 (b146 place_forward) (instrs_b146 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b146_lockstep cm _, fun x hx => hcode x (code_b146 x hx)⟩

noncomputable def instrs_b147 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 147)) (π.pc code 961) [0x29, 0xD7] (o_b147_0 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 962) [0x89, 0xF9] (o_b147_1 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 963) [0x83, 0xFF, 0x01] (o_b147_2 π)
    (.last rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 964) [0x74, 0x1F] 1 (t_b147 π))))

theorem instrs_b147_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b147 place_forward) :=
  .cons (instr_b147_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b147_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b147_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b147 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b147 : ∀ x ∈ codeRange (place_forward.blockAddr code 147) (instrs_b147 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2aca 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b147 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 147 (b147 place_forward) (instrs_b147 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b147_lockstep cm _, fun x hx => hcode x (code_b147 x hx)⟩

noncomputable def instrs_b148 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 148)) (π.pc code 965) [0xF3, 0x41, 0x0F, 0x7E, 0x0C, 0x86] (o_b148_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 966) [0xF3, 0x0F, 0x7E, 0x04, 0x83] (o_b148_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 967) [0x0F, 0x58, 0xC1] (o_b148_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 968) [0x41, 0x0F, 0x13, 0x04, 0x86] (o_b148_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 969) [0xF6, 0xC1, 0x01] (o_b148_4 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 60), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 970) [0x74, 0x1B] 1 (t_b148 π))))))

theorem instrs_b148_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b148 place_forward) :=
  .cons (instr_b148_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b148_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b148_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b148_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b148_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b148 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b148 : ∀ x ∈ codeRange (place_forward.blockAddr code 148) (instrs_b148 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2ad3 24 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b148 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 148 (b148 place_forward) (instrs_b148 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b148_lockstep cm _, fun x hx => hcode x (code_b148 x hx)⟩

noncomputable def instrs_b149 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 149)) (π.pc code 971) [0x89, 0xC8] (o_b149_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 972) [0x83, 0xE0, 0xFE] (o_b149_1 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 973) [0x01, 0xC2] 1 (t_b149 π)))

theorem instrs_b149_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b149 place_forward) :=
  .cons (instr_b149_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b149_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b149 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b149 : ∀ x ∈ codeRange (place_forward.blockAddr code 149) (instrs_b149 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2aeb 7 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b149 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 149 (b149 place_forward) (instrs_b149 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b149_lockstep cm _, fun x hx => hcode x (code_b149 x hx)⟩

noncomputable def instrs_b150 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 150)) (π.pc code 974) [0x48, 0x63, 0xC2] (o_b150_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 975) [0x49, 0x8D, 0x14, 0x86] (o_b150_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 976) [0xF3, 0x0F, 0x10, 0x02] (o_b150_2 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 977) [0xF3, 0x0F, 0x58, 0x04, 0x83] (o_b150_3 π)
    (.last rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 978) [0xF3, 0x0F, 0x11, 0x02] 1 (t_b150 π)))))

theorem instrs_b150_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b150 place_forward) :=
  .cons (instr_b150_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b150_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b150_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b150_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b150 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b150 : ∀ x ∈ codeRange (place_forward.blockAddr code 150) (instrs_b150 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2af2 20 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b150 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 150 (b150 place_forward) (instrs_b150 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b150_lockstep cm _, fun x hx => hcode x (code_b150 x hx)⟩

noncomputable def instrs_b151 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 151)) (π.pc code 979) [0x48, 0x8B, 0xBC, 0x24, 0xD8, 0x00, 0x00, 0x00] (o_b151_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 980) [0x48, 0x83, 0x84, 0x24, 0xB0, 0x00, 0x00, 0x00, 0x01] (o_b151_1 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 981) [0x48, 0x8B, 0x84, 0x24, 0xB0, 0x00, 0x00, 0x00] (o_b151_2 π)
    (.cons rmap%[(0, 58), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 982) [0x49, 0x01, 0xF8] (o_b151_3 π)
    (.cons rmap%[(0, 58), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 60), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 983) [0x48, 0x8B, 0x7C, 0x24, 0x38] (o_b151_4 π)
    (.cons rmap%[(0, 58), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 62), (8, 60), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 984) [0x39, 0x47, 0x08] (o_b151_5 π)
    (.last rmap%[(0, 58), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 62), (8, 60), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (20, 65), (21, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 985) [0x0F, 0x8E, 0xC3, 0x02, 0x00, 0x00] 1 (t_b151 π)))))))

theorem instrs_b151_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b151 place_forward) :=
  .cons (instr_b151_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b151_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b151_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b151_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b151_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b151_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b151 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b151 : ∀ x ∈ codeRange (place_forward.blockAddr code 151) (instrs_b151 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2b06 42 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b151 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 151 (b151 place_forward) (instrs_b151 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b151_lockstep cm _, fun x hx => hcode x (code_b151 x hx)⟩

noncomputable def instrs_b152 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 152)) (π.pc code 986) [0x89, 0x44, 0x24, 0x2C] (o_b152_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 987) [0x4C, 0x8B, 0x67, 0x30] (o_b152_1 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 56), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 988) [0x4E, 0x8D, 0x14, 0x85, 0x00, 0x00, 0x00, 0x00] (o_b152_2 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 58), (11, 11), (12, 56), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 989) [0x41, 0x83, 0xF9, 0x02] (o_b152_3 π)
    (.last rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 58), (11, 11), (12, 56), (13, 13), (14, 14), (15, 15), (16, 60), (19, 61), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 990) [0x0F, 0x87, 0xE4, 0xF0, 0xFF, 0xFF] 1 (t_b152 π)))))

theorem instrs_b152_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b152 place_forward) :=
  .cons (instr_b152_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b152_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b152_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b152_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b152 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b152 : ∀ x ∈ codeRange (place_forward.blockAddr code 152) (instrs_b152 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2b30 26 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b152 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 152 (b152 place_forward) (instrs_b152 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b152_lockstep cm _, fun x hx => hcode x (code_b152 x hx)⟩

noncomputable def instrs_b153 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 153)) (π.pc code 991) [0x66, 0x0F, 0xEF, 0xC9] (o_b153_0 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 992) [0x31, 0xD2] (o_b153_1 π)
    (.last rmap%[(2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 993) [0xE9, 0x68, 0xF1, 0xFF, 0xFF] 1 (t_b153 π)))

theorem instrs_b153_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b153 place_forward) :=
  .cons (instr_b153_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b153_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b153 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b153 : ∀ x ∈ codeRange (place_forward.blockAddr code 153) (instrs_b153 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2b4a 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b153 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 153 (b153 place_forward) (instrs_b153 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b153_lockstep cm _, fun x hx => hcode x (code_b153 x hx)⟩

noncomputable def instrs_b154 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 154)) (π.pc code 994) [0x41, 0x89, 0xDA] (o_b154_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 995) [0x31, 0xFF] (o_b154_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 996) [0x31, 0xF6] (o_b154_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 997) [0xE9, 0xB1, 0xF9, 0xFF, 0xFF] 1 (t_b154 π))))

theorem instrs_b154_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b154 place_forward) :=
  .cons (instr_b154_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b154_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b154_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b154 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b154 : ∀ x ∈ codeRange (place_forward.blockAddr code 154) (instrs_b154 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2b55 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b154 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 154 (b154 place_forward) (instrs_b154 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b154_lockstep cm _, fun x hx => hcode x (code_b154 x hx)⟩

noncomputable def instrs_b155 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 155)) (π.pc code 998) [0x48, 0x89, 0xF8] (o_b155_0 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 999) [0x4C, 0x89, 0xCA] (o_b155_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1000) [0x48, 0x8B, 0x7C, 0x24, 0x20] (o_b155_2 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1001) [0x31, 0xF6] (o_b155_3 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 61), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1002) [0x48, 0x03, 0xB8, 0x90, 0x00, 0x00, 0x00] (o_b155_4 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 61), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1003) [0x4C, 0x89, 0x4C, 0x24, 0x08] (o_b155_5 π)
    (.last rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 61), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1004) [0xE8, 0x4D, 0x89, 0x00, 0x00] 1 (t_b155 π)))))))

theorem instrs_b155_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b155 place_forward) :=
  .cons (instr_b155_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b155_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b155_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b155_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b155_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b155_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b155 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b155 : ∀ x ∈ codeRange (place_forward.blockAddr code 155) (instrs_b155 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2b61 30 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b155 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 155 (b155 place_forward) (instrs_b155 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b155_lockstep cm _, fun x hx => hcode x (code_b155 x hx)⟩

noncomputable def instrs_b156 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 156)) (π.pc code 1005) [0x4C, 0x8B, 0x4C, 0x24, 0x08] (o_b156_0 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1006) [0xE9, 0x57, 0xFA, 0xFF, 0xFF] 1 (t_b156 π))

theorem instrs_b156_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b156 place_forward) :=
  .cons (instr_b156_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b156 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b156 : ∀ x ∈ codeRange (place_forward.blockAddr code 156) (instrs_b156 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2b7f 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b156 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 156 (b156 place_forward) (instrs_b156 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b156_lockstep cm _, fun x hx => hcode x (code_b156 x hx)⟩

noncomputable def instrs_b157 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 157)) (π.pc code 1007) [0x66, 0x0F, 0xEF, 0xC0] (o_b157_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1008) [0x4C, 0x89, 0xE7] (o_b157_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1009) [0x66, 0x0F, 0xEF, 0xC9] (o_b157_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1010) [0x0F, 0x2E, 0xC2] (o_b157_3 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 55), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1011) [0x0F, 0x86, 0x0A, 0xF7, 0xFF, 0xFF] 1 (t_b157 π)))))

theorem instrs_b157_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b157 place_forward) :=
  .cons (instr_b157_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b157_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b157_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b157_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b157 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b157 : ∀ x ∈ codeRange (place_forward.blockAddr code 157) (instrs_b157 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2b89 20 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b157 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 157 (b157 place_forward) (instrs_b157 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b157_lockstep cm _, fun x hx => hcode x (code_b157 x hx)⟩

noncomputable def instrs_b158 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 158)) (π.pc code 1012) [0x4C, 0x89, 0x64, 0x24, 0x08] (o_b158_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1013) [0x41, 0x89, 0xDC] (o_b158_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 56), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1014) [0x4C, 0x89, 0xD3] (o_b158_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 58), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 56), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1015) [0x48, 0x89, 0x6C, 0x24, 0x18] (o_b158_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 58), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 56), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1016) [0x48, 0x89, 0xFD] (o_b158_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 58), (4, 4), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 56), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1017) [0x4C, 0x89, 0x74, 0x24, 0x50] (o_b158_5 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 58), (4, 4), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 56), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1018) [0x4D, 0x89, 0xCE] 1 (t_b158 π)))))))

theorem instrs_b158_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b158 place_forward) :=
  .cons (instr_b158_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b158_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b158_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b158_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b158_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b158_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b158 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b158 : ∀ x ∈ codeRange (place_forward.blockAddr code 158) (instrs_b158 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2b9d 27 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b158 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 158 (b158 place_forward) (instrs_b158 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b158_lockstep cm _, fun x hx => hcode x (code_b158 x hx)⟩

noncomputable def instrs_b159 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 159)) (π.pc code 1019) [0x0F, 0x28, 0xC2] (o_b159_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1020) [0x48, 0x83, 0xC3, 0x04] (o_b159_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1021) [0xF3, 0x0F, 0x11, 0x8C, 0x24, 0x1C, 0x01, 0x00, 0x00] (o_b159_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1022) [0x4C, 0x89, 0x9C, 0x24, 0x20, 0x01, 0x00, 0x00] (o_b159_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1023) [0xF3, 0x0F, 0x11, 0x94, 0x24, 0x18, 0x01, 0x00, 0x00] (o_b159_4 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1024) [0xE8, 0x24, 0x47, 0x00, 0x00] 1 (t_b159 π))))))

theorem instrs_b159_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b159 place_forward) :=
  .cons (instr_b159_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b159_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b159_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b159_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b159_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b159 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b159 : ∀ x ∈ codeRange (place_forward.blockAddr code 159) (instrs_b159 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2bb8 38 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b159 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 159 (b159 place_forward) (instrs_b159 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b159_lockstep cm _, fun x hx => hcode x (code_b159 x hx)⟩

noncomputable def instrs_b160 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 160)) (π.pc code 1025) [0x48, 0x8B, 0x44, 0x24, 0x10] (o_b160_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1026) [0xF3, 0x0F, 0x10, 0x8C, 0x24, 0x1C, 0x01, 0x00, 0x00] (o_b160_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1027) [0xF3, 0x0F, 0x5E, 0xC8] (o_b160_2 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1028) [0x48, 0x01, 0xC5] (o_b160_3 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1029) [0xF3, 0x0F, 0x11, 0x4B, 0xFC] (o_b160_4 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1030) [0x4C, 0x39, 0xEB] (o_b160_5 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1031) [0x0F, 0x84, 0xE6, 0xF6, 0xFF, 0xFF] 1 (t_b160 π)))))))

theorem instrs_b160_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b160 place_forward) :=
  .cons (instr_b160_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b160_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b160_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b160_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b160_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b160_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b160 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b160 : ∀ x ∈ codeRange (place_forward.blockAddr code 160) (instrs_b160 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2bde 35 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b160 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 160 (b160 place_forward) (instrs_b160 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b160_lockstep cm _, fun x hx => hcode x (code_b160 x hx)⟩

noncomputable def instrs_b161 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 161)) (π.pc code 1032) [0x45, 0x85, 0xE4] (o_b161_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1033) [0x4C, 0x8B, 0x9C, 0x24, 0x20, 0x01, 0x00, 0x00] (o_b161_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1034) [0x66, 0x0F, 0xEF, 0xC9] (o_b161_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (24, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1035) [0xF3, 0x0F, 0x10, 0x94, 0x24, 0x18, 0x01, 0x00, 0x00] (o_b161_3 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (24, 61), (25, 63), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1036) [0x7E, 0x9D] 1 (t_b161 π)))))

theorem instrs_b161_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b161 place_forward) :=
  .cons (instr_b161_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b161_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b161_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b161_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b161 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b161 : ∀ x ∈ codeRange (place_forward.blockAddr code 161) (instrs_b161 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2c01 26 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b161 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 161 (b161 place_forward) (instrs_b161 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b161_lockstep cm _, fun x hx => hcode x (code_b161 x hx)⟩

noncomputable def instrs_b162 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 162)) (π.pc code 1037) [0x4D, 0x89, 0xF1] (o_b162_0 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1038) [0x48, 0x89, 0xEF] (o_b162_1 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1039) [0x49, 0x89, 0xDA] (o_b162_2 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 55), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1040) [0x48, 0x8B, 0x6C, 0x24, 0x18] (o_b162_3 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 61), (6, 6), (7, 57), (8, 8), (9, 55), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1041) [0x44, 0x89, 0xE3] (o_b162_4 π)
    (.cons rmap%[(3, 63), (4, 4), (5, 61), (6, 6), (7, 57), (8, 8), (9, 55), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1042) [0x4C, 0x8B, 0x74, 0x24, 0x50] (o_b162_5 π)
    (.cons rmap%[(3, 63), (4, 4), (5, 61), (6, 6), (7, 57), (8, 8), (9, 55), (10, 59), (11, 11), (12, 12), (13, 13), (14, 65), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1043) [0x4C, 0x8B, 0x64, 0x24, 0x08] (o_b162_6 π)
    (.last rmap%[(3, 63), (4, 4), (5, 61), (6, 6), (7, 57), (8, 8), (9, 55), (10, 59), (11, 11), (12, 67), (13, 13), (14, 65), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1044) [0xE9, 0x77, 0xF5, 0xFF, 0xFF] 1 (t_b162 π))))))))

theorem instrs_b162_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b162 place_forward) :=
  .cons (instr_b162_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b162_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b162_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b162_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b162_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b162_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b162_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b162 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b162 : ∀ x ∈ codeRange (place_forward.blockAddr code 162) (instrs_b162 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2c1b 32 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b162 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 162 (b162 place_forward) (instrs_b162 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b162_lockstep cm _, fun x hx => hcode x (code_b162 x hx)⟩

noncomputable def instrs_b163 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 163)) (π.pc code 1045) [0x31, 0xC0] (o_b163_0 π)
    (.cons rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1046) [0x31, 0xD2] (o_b163_1 π)
    (.last rmap%[(0, 55), (2, 57), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1047) [0xE9, 0x9A, 0xF7, 0xFF, 0xFF] 1 (t_b163 π)))

theorem instrs_b163_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b163 place_forward) :=
  .cons (instr_b163_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b163_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b163 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b163 : ∀ x ∈ codeRange (place_forward.blockAddr code 163) (instrs_b163 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2c40 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b163 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 163 (b163 place_forward) (instrs_b163 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b163_lockstep cm _, fun x hx => hcode x (code_b163 x hx)⟩

noncomputable def instrs_b164 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 164)) (π.pc code 1048) [0xF3, 0x0F, 0x5E, 0x84, 0x24, 0xC4, 0x00, 0x00, 0x00] (o_b164_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1049) [0x66, 0x0F, 0xEF, 0xC9] (o_b164_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1050) [0xF3, 0x0F, 0x58, 0x05, 0xE6, 0xFA, 0x00, 0x00] (o_b164_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1051) [0x0F, 0x2E, 0xC8] (o_b164_3 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 64), (19, 65), (22, 22), (23, 61), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1052) [0x77, 0x71] 1 (t_b164 π)))))

theorem instrs_b164_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b164 place_forward) :=
  .cons (instr_b164_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b164_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b164_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b164_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b164 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b164 : ∀ x ∈ codeRange (place_forward.blockAddr code 164) (instrs_b164 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2c49 26 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b164 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 164 (b164 place_forward) (instrs_b164 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b164_lockstep cm _, fun x hx => hcode x (code_b164 x hx)⟩

noncomputable def instrs_b165 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 165)) (π.pc code 1053) [0xF3, 0x0F, 0x51, 0xC0] 1 (t_b165 π)

theorem instrs_b165_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b165 place_forward) :=
  .last (last_b165 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b165 : ∀ x ∈ codeRange (place_forward.blockAddr code 165) (instrs_b165 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2c63 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b165 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 165 (b165 place_forward) (instrs_b165 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b165_lockstep cm _, fun x hx => hcode x (code_b165 x hx)⟩

noncomputable def instrs_b166 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 166)) (π.pc code 1054) [0xF3, 0x0F, 0x10, 0x15, 0x31, 0xFB, 0x00, 0x00] (o_b166_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1055) [0xF3, 0x0F, 0x5E, 0xD0] (o_b166_1 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 58), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1056) [0x41, 0x83, 0xFC, 0x01] (o_b166_2 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 60), (22, 22), (23, 23), (24, 24), (25, 58), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1057) [0x0F, 0x85, 0x80, 0xFB, 0xFF, 0xFF] 1 (t_b166 π))))

theorem instrs_b166_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b166 place_forward) :=
  .cons (instr_b166_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b166_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b166_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b166 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b166 : ∀ x ∈ codeRange (place_forward.blockAddr code 166) (instrs_b166 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2c67 22 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b166 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 166 (b166 place_forward) (instrs_b166 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b166_lockstep cm _, fun x hx => hcode x (code_b166 x hx)⟩

noncomputable def instrs_b167 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 167)) (π.pc code 1058) [0x48, 0x8B, 0x84, 0x24, 0xC8, 0x00, 0x00, 0x00] (o_b167_0 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1059) [0x48, 0x01, 0xC5] (o_b167_1 π)
    (.last rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1060) [0x31, 0xC0] 1 (t_b167 π)))

theorem instrs_b167_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b167 place_forward) :=
  .cons (instr_b167_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b167_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b167 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b167 : ∀ x ∈ codeRange (place_forward.blockAddr code 167) (instrs_b167 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2c7d 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b167 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 167 (b167 place_forward) (instrs_b167 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b167_lockstep cm _, fun x hx => hcode x (code_b167 x hx)⟩

noncomputable def instrs_b168 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 168)) (π.pc code 1061) [0xF3, 0x41, 0x0F, 0x10, 0x04, 0x06] (o_b168_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1062) [0xF3, 0x0F, 0x59, 0xC2] (o_b168_1 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1063) [0xF3, 0x0F, 0x59, 0x44, 0x05, 0x00] (o_b168_2 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1064) [0xF3, 0x0F, 0x11, 0x04, 0x03] (o_b168_3 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1065) [0x48, 0x83, 0xC0, 0x04] (o_b168_4 π)
    (.cons rmap%[(0, 64), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1066) [0x48, 0x39, 0x84, 0x24, 0xA8, 0x00, 0x00, 0x00] (o_b168_5 π)
    (.last rmap%[(0, 64), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 66), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1067) [0x75, 0xDD] 1 (t_b168 π)))))))

theorem instrs_b168_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b168 place_forward) :=
  .cons (instr_b168_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b168_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b168_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b168_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b168_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b168_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b168 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b168 : ∀ x ∈ codeRange (place_forward.blockAddr code 168) (instrs_b168 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2c8a 35 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b168 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 168 (b168 place_forward) (instrs_b168 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b168_lockstep cm _, fun x hx => hcode x (code_b168 x hx)⟩

noncomputable def instrs_b169 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 169)) (π.pc code 1068) [0xE9, 0x2F, 0xFC, 0xFF, 0xFF] 1 (t_b169 π)

theorem instrs_b169_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b169 place_forward) :=
  .last (last_b169 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b169 : ∀ x ∈ codeRange (place_forward.blockAddr code 169) (instrs_b169 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2cad 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b169 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 169 (b169 place_forward) (instrs_b169 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b169_lockstep cm _, fun x hx => hcode x (code_b169 x hx)⟩

noncomputable def instrs_b170 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 170)) (π.pc code 1069) [0xF3, 0x0F, 0x10, 0x05, 0x8A, 0xFA, 0x00, 0x00] (o_b170_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1070) [0xF3, 0x0F, 0x5E, 0x8C, 0x24, 0xC4, 0x00, 0x00, 0x00] (o_b170_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1071) [0xF3, 0x0F, 0x58, 0xC1] (o_b170_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1072) [0x66, 0x0F, 0xEF, 0xC9] (o_b170_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1073) [0x0F, 0x2E, 0xC8] (o_b170_4 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 66), (19, 67), (22, 22), (23, 61), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1074) [0x0F, 0x86, 0x19, 0xFB, 0xFF, 0xFF] 1 (t_b170 π))))))

theorem instrs_b170_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b170 place_forward) :=
  .cons (instr_b170_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b170_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b170_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b170_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b170_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b170 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b170 : ∀ x ∈ codeRange (place_forward.blockAddr code 170) (instrs_b170 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2cb2 34 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b170 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 170 (b170 place_forward) (instrs_b170 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b170_lockstep cm _, fun x hx => hcode x (code_b170 x hx)⟩

noncomputable def instrs_b171 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 171)) (π.pc code 1075) [0x44, 0x89, 0x4C, 0x24, 0x08] (o_b171_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1076) [0xE8, 0x24, 0x46, 0x00, 0x00] 1 (t_b171 π))

theorem instrs_b171_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b171 place_forward) :=
  .cons (instr_b171_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b171 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b171 : ∀ x ∈ codeRange (place_forward.blockAddr code 171) (instrs_b171 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2cd4 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b171 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 171 (b171 place_forward) (instrs_b171 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b171_lockstep cm _, fun x hx => hcode x (code_b171 x hx)⟩

noncomputable def instrs_b172 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 172)) (π.pc code 1077) [0x44, 0x8B, 0x4C, 0x24, 0x08] (o_b172_0 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1078) [0xEB, 0x82] 1 (t_b172 π))

theorem instrs_b172_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b172 place_forward) :=
  .cons (instr_b172_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b172 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b172 : ∀ x ∈ codeRange (place_forward.blockAddr code 172) (instrs_b172 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2cde 7 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b172 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 172 (b172 place_forward) (instrs_b172 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b172_lockstep cm _, fun x hx => hcode x (code_b172 x hx)⟩

noncomputable def instrs_b173 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 173)) (π.pc code 1079) [0xF3, 0x0F, 0x10, 0x05, 0x54, 0xFA, 0x00, 0x00] (o_b173_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1080) [0xF3, 0x0F, 0x5E, 0x8C, 0x24, 0xC4, 0x00, 0x00, 0x00] (o_b173_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1081) [0xF3, 0x0F, 0x58, 0xC1] (o_b173_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1082) [0x66, 0x0F, 0xEF, 0xC9] (o_b173_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1083) [0x0F, 0x2E, 0xC8] (o_b173_4 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 66), (19, 67), (22, 22), (23, 61), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1084) [0x0F, 0x86, 0xE3, 0xFA, 0xFF, 0xFF] 1 (t_b173 π))))))

theorem instrs_b173_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b173 place_forward) :=
  .cons (instr_b173_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b173_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b173_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b173_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b173_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b173 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b173 : ∀ x ∈ codeRange (place_forward.blockAddr code 173) (instrs_b173 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2ce8 34 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b173 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 173 (b173 place_forward) (instrs_b173 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b173_lockstep cm _, fun x hx => hcode x (code_b173 x hx)⟩

noncomputable def instrs_b174 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 174)) (π.pc code 1085) [0x44, 0x89, 0x4C, 0x24, 0x08] (o_b174_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1086) [0xE8, 0xEE, 0x45, 0x00, 0x00] 1 (t_b174 π))

theorem instrs_b174_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b174 place_forward) :=
  .cons (instr_b174_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b174 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b174 : ∀ x ∈ codeRange (place_forward.blockAddr code 174) (instrs_b174 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2d0a 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b174 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 174 (b174 place_forward) (instrs_b174 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b174_lockstep cm _, fun x hx => hcode x (code_b174 x hx)⟩

noncomputable def instrs_b175 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 175)) (π.pc code 1087) [0xF3, 0x0F, 0x10, 0x15, 0x84, 0xFA, 0x00, 0x00] (o_b175_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1088) [0x44, 0x8B, 0x4C, 0x24, 0x08] (o_b175_1 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1089) [0xF3, 0x0F, 0x5E, 0xD0] (o_b175_2 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1090) [0xE9, 0xD3, 0xFA, 0xFF, 0xFF] 1 (t_b175 π))))

theorem instrs_b175_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b175 place_forward) :=
  .cons (instr_b175_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b175_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b175_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b175 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b175 : ∀ x ∈ codeRange (place_forward.blockAddr code 175) (instrs_b175 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2d14 22 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b175 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 175 (b175 place_forward) (instrs_b175 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b175_lockstep cm _, fun x hx => hcode x (code_b175 x hx)⟩

noncomputable def instrs_b176 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 176)) (π.pc code 1091) [0x31, 0xC0] 1 (t_b176 π)

theorem instrs_b176_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b176 place_forward) :=
  .last (last_b176 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b176 : ∀ x ∈ codeRange (place_forward.blockAddr code 176) (instrs_b176 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2d30 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b176 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 176 (b176 place_forward) (instrs_b176 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b176_lockstep cm _, fun x hx => hcode x (code_b176 x hx)⟩

noncomputable def instrs_b177 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 177)) (π.pc code 1092) [0xF3, 0x41, 0x0F, 0x10, 0x04, 0x06] (o_b177_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1093) [0xF3, 0x0F, 0x58, 0x04, 0x03] (o_b177_1 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1094) [0xF3, 0x41, 0x0F, 0x11, 0x04, 0x06] (o_b177_2 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1095) [0x48, 0x83, 0xC0, 0x04] (o_b177_3 π)
    (.cons rmap%[(0, 61), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1096) [0x48, 0x39, 0x84, 0x24, 0xA8, 0x00, 0x00, 0x00] (o_b177_4 π)
    (.last rmap%[(0, 61), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1097) [0x75, 0xE1] 1 (t_b177 π))))))

theorem instrs_b177_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b177 place_forward) :=
  .cons (instr_b177_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b177_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b177_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b177_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b177_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b177 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b177 : ∀ x ∈ codeRange (place_forward.blockAddr code 177) (instrs_b177 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2d32 31 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b177 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 177 (b177 place_forward) (instrs_b177 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b177_lockstep cm _, fun x hx => hcode x (code_b177 x hx)⟩

noncomputable def instrs_b178 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 178)) (π.pc code 1098) [0xE9, 0xB0, 0xFD, 0xFF, 0xFF] 1 (t_b178 π)

theorem instrs_b178_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b178 place_forward) :=
  .last (last_b178 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b178 : ∀ x ∈ codeRange (place_forward.blockAddr code 178) (instrs_b178 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2d51 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b178 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 178 (b178 place_forward) (instrs_b178 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b178_lockstep cm _, fun x hx => hcode x (code_b178 x hx)⟩

noncomputable def instrs_b179 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 179)) (π.pc code 1099) [0x48, 0x8B, 0x44, 0x24, 0x38] (o_b179_0 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1100) [0x48, 0x8B, 0x68, 0x38] (o_b179_1 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1101) [0x48, 0x8B, 0x98, 0x90, 0x00, 0x00, 0x00] (o_b179_2 π)
    (.last rmap%[(0, 55), (1, 1), (3, 59), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1102) [0xE9, 0xB6, 0xF9, 0xFF, 0xFF] 1 (t_b179 π))))

theorem instrs_b179_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b179 place_forward) :=
  .cons (instr_b179_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b179_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b179_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b179 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b179 : ∀ x ∈ codeRange (place_forward.blockAddr code 179) (instrs_b179 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2d56 21 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b179 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 179 (b179 place_forward) (instrs_b179 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b179_lockstep cm _, fun x hx => hcode x (code_b179 x hx)⟩

noncomputable def instrs_b180 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 180)) (π.pc code 1103) [0x31, 0xC0] 1 (t_b180 π)

theorem instrs_b180_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b180 place_forward) :=
  .last (last_b180 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b180 : ∀ x ∈ codeRange (place_forward.blockAddr code 180) (instrs_b180 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2d6b 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b180 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 180 (b180 place_forward) (instrs_b180 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b180_lockstep cm _, fun x hx => hcode x (code_b180 x hx)⟩

noncomputable def instrs_b181 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 181)) (π.pc code 1104) [0xF3, 0x41, 0x0F, 0x10, 0x04, 0x06] (o_b181_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1105) [0xF3, 0x0F, 0x58, 0x04, 0x03] (o_b181_1 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1106) [0xF3, 0x41, 0x0F, 0x11, 0x04, 0x06] (o_b181_2 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1107) [0x48, 0x83, 0xC0, 0x04] (o_b181_3 π)
    (.cons rmap%[(0, 61), (1, 1), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1108) [0x48, 0x39, 0x84, 0x24, 0xA8, 0x00, 0x00, 0x00] (o_b181_4 π)
    (.last rmap%[(0, 61), (1, 1), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1109) [0x75, 0xE1] 1 (t_b181 π))))))

theorem instrs_b181_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b181 place_forward) :=
  .cons (instr_b181_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b181_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b181_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b181_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b181_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b181 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b181 : ∀ x ∈ codeRange (place_forward.blockAddr code 181) (instrs_b181 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2d6d 31 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b181 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 181 (b181 place_forward) (instrs_b181 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b181_lockstep cm _, fun x hx => hcode x (code_b181 x hx)⟩

noncomputable def instrs_b182 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 182)) (π.pc code 1110) [0x48, 0x8B, 0x44, 0x24, 0x38] (o_b182_0 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1111) [0x83, 0xBC, 0x24, 0xC0, 0x00, 0x00, 0x00, 0x02] (o_b182_1 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1112) [0x48, 0x8B, 0x68, 0x38] (o_b182_2 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1113) [0x48, 0x8B, 0x98, 0x90, 0x00, 0x00, 0x00] (o_b182_3 π)
    (.last rmap%[(0, 55), (1, 1), (3, 62), (4, 4), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1114) [0x0F, 0x87, 0x77, 0xF9, 0xFF, 0xFF] 1 (t_b182 π)))))

theorem instrs_b182_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b182 place_forward) :=
  .cons (instr_b182_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b182_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b182_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b182_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b182 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b182 : ∀ x ∈ codeRange (place_forward.blockAddr code 182) (instrs_b182 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2d8c 30 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b182 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 182 (b182 place_forward) (instrs_b182 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b182_lockstep cm _, fun x hx => hcode x (code_b182 x hx)⟩

noncomputable def instrs_b183 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 183)) (π.pc code 1115) [0x66, 0x0F, 0xEF, 0xC9] (o_b183_0 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1116) [0x31, 0xC0] (o_b183_1 π)
    (.last rmap%[(0, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1117) [0xE9, 0xCB, 0xF9, 0xFF, 0xFF] 1 (t_b183 π)))

theorem instrs_b183_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b183 place_forward) :=
  .cons (instr_b183_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b183_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b183 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b183 : ∀ x ∈ codeRange (place_forward.blockAddr code 183) (instrs_b183 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2daa 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b183 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 183 (b183 place_forward) (instrs_b183 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b183_lockstep cm _, fun x hx => hcode x (code_b183 x hx)⟩

noncomputable def instrs_b184 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 184)) (π.pc code 1118) [0x4B, 0x8D, 0x14, 0x14] (o_b184_0 π)
    (.last rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1119) [0x31, 0xC0] 1 (t_b184 π))

theorem instrs_b184_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b184 place_forward) :=
  .cons (instr_b184_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b184 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b184 : ∀ x ∈ codeRange (place_forward.blockAddr code 184) (instrs_b184 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2db5 6 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b184 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 184 (b184 place_forward) (instrs_b184 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b184_lockstep cm _, fun x hx => hcode x (code_b184 x hx)⟩

noncomputable def instrs_b185 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 185)) (π.pc code 1120) [0xF3, 0x41, 0x0F, 0x10, 0x04, 0x06] (o_b185_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1121) [0xF3, 0x0F, 0x59, 0xC2] (o_b185_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1122) [0xF3, 0x0F, 0x59, 0x04, 0x02] (o_b185_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1123) [0xF3, 0x0F, 0x11, 0x04, 0x03] (o_b185_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1124) [0x48, 0x83, 0xC0, 0x04] (o_b185_4 π)
    (.cons rmap%[(0, 64), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1125) [0x48, 0x39, 0x84, 0x24, 0xA8, 0x00, 0x00, 0x00] (o_b185_5 π)
    (.last rmap%[(0, 64), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 66), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1126) [0x75, 0xDE] 1 (t_b185 π)))))))

theorem instrs_b185_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b185 place_forward) :=
  .cons (instr_b185_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b185_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b185_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b185_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b185_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b185_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b185 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b185 : ∀ x ∈ codeRange (place_forward.blockAddr code 185) (instrs_b185 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2dbb 34 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b185 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 185 (b185 place_forward) (instrs_b185 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b185_lockstep cm _, fun x hx => hcode x (code_b185 x hx)⟩

noncomputable def instrs_b186 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 186)) (π.pc code 1127) [0xE9, 0x26, 0xF0, 0xFF, 0xFF] 1 (t_b186 π)

theorem instrs_b186_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b186 place_forward) :=
  .last (last_b186 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b186 : ∀ x ∈ codeRange (place_forward.blockAddr code 186) (instrs_b186 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2ddd 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b186 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 186 (b186 place_forward) (instrs_b186 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b186_lockstep cm _, fun x hx => hcode x (code_b186 x hx)⟩

noncomputable def instrs_b187 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 187)) (π.pc code 1128) [0x48, 0x8B, 0x44, 0x24, 0x38] (o_b187_0 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1129) [0x48, 0x8B, 0x98, 0x90, 0x00, 0x00, 0x00] (o_b187_1 π)
    (.last rmap%[(0, 55), (1, 1), (3, 57), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1130) [0xE9, 0xEE, 0xFA, 0xFF, 0xFF] 1 (t_b187 π)))

theorem instrs_b187_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b187 place_forward) :=
  .cons (instr_b187_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b187_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b187 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b187 : ∀ x ∈ codeRange (place_forward.blockAddr code 187) (instrs_b187 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2de2 17 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b187 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 187 (b187 place_forward) (instrs_b187 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b187_lockstep cm _, fun x hx => hcode x (code_b187 x hx)⟩

noncomputable def instrs_b188 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 188)) (π.pc code 1131) [0x48, 0x8B, 0x5F, 0x78] 1 (t_b188 π)

theorem instrs_b188_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b188 place_forward) :=
  .last (last_b188 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b188 : ∀ x ∈ codeRange (place_forward.blockAddr code 188) (instrs_b188 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2df3 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b188 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 188 (b188 place_forward) (instrs_b188 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b188_lockstep cm _, fun x hx => hcode x (code_b188 x hx)⟩

noncomputable def instrs_b189 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 189)) (π.pc code 1132) [0x8B, 0x44, 0x24, 0x5C] (o_b189_0 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1133) [0x89, 0xC5] (o_b189_1 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 57), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1134) [0x41, 0x83, 0xF9, 0x02] (o_b189_2 π)
    (.last rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 57), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1135) [0x0F, 0x86, 0x63, 0x03, 0x00, 0x00] 1 (t_b189 π))))

theorem instrs_b189_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b189 place_forward) :=
  .cons (instr_b189_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b189_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b189_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b189 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b189 : ∀ x ∈ codeRange (place_forward.blockAddr code 189) (instrs_b189 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2df7 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b189 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 189 (b189 place_forward) (instrs_b189 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b189_lockstep cm _, fun x hx => hcode x (code_b189 x hx)⟩

noncomputable def instrs_b190 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 190)) (π.pc code 1136) [0xC1, 0xE8, 0x02] (o_b190_0 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1137) [0x4C, 0x89, 0xF2] (o_b190_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1138) [0x66, 0x0F, 0xEF, 0xC0] (o_b190_2 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1139) [0x48, 0xC1, 0xE0, 0x04] (o_b190_3 π)
    (.last rmap%[(0, 61), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1140) [0x4C, 0x01, 0xF0] 1 (t_b190 π)))))

theorem instrs_b190_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b190 place_forward) :=
  .cons (instr_b190_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b190_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b190_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b190_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b190 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b190 : ∀ x ∈ codeRange (place_forward.blockAddr code 190) (instrs_b190 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2e07 17 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b190 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 190 (b190 place_forward) (instrs_b190 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b190_lockstep cm _, fun x hx => hcode x (code_b190 x hx)⟩

noncomputable def instrs_b191 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 191)) (π.pc code 1141) [0x0F, 0x10, 0x12] (o_b191_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1142) [0x48, 0x83, 0xC2, 0x10] (o_b191_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1143) [0x0F, 0x59, 0xD2] (o_b191_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1144) [0xF3, 0x0F, 0x58, 0xC2] (o_b191_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1145) [0x0F, 0x28, 0xCA] (o_b191_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 65), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1146) [0x0F, 0xC6, 0xCA, 0x55] (o_b191_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 67), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1147) [0xF3, 0x0F, 0x58, 0xC8] (o_b191_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 70), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1148) [0x0F, 0x28, 0xC2] (o_b191_7 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 72), (24, 70), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1149) [0x0F, 0x15, 0xC2] (o_b191_8 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 74), (24, 70), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1150) [0x0F, 0xC6, 0xD2, 0xFF] (o_b191_9 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 74), (24, 70), (25, 76), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1151) [0xF3, 0x0F, 0x58, 0xC1] (o_b191_10 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 79), (24, 70), (25, 76), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1152) [0xF3, 0x0F, 0x58, 0xC2] (o_b191_11 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 82), (24, 70), (25, 76), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1153) [0x48, 0x39, 0xD0] (o_b191_12 π)
    (.last rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 84), (22, 22), (23, 82), (24, 70), (25, 76), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1154) [0x75, 0xD0] 1 (t_b191 π))))))))))))))

theorem instrs_b191_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b191 place_forward) :=
  .cons (instr_b191_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b191_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b191_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b191_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b191_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b191_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b191_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b191_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b191_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b191_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b191_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b191_11 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b191_12 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b191 cm blockCode) (List.cons_ne_nil _ _))))))))))))))

theorem code_b191 : ∀ x ∈ codeRange (place_forward.blockAddr code 191) (instrs_b191 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2e18 48 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b191 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 191 (b191 place_forward) (instrs_b191 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b191_lockstep cm _, fun x hx => hcode x (code_b191 x hx)⟩

noncomputable def instrs_b192 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 192)) (π.pc code 1155) [0x8B, 0x7C, 0x24, 0x5C] (o_b192_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1156) [0x89, 0xF8] (o_b192_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1157) [0x83, 0xE0, 0xFC] (o_b192_2 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1158) [0x83, 0xE7, 0x03] (o_b192_3 π)
    (.last rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1159) [0x0F, 0x84, 0x0B, 0x02, 0x00, 0x00] 1 (t_b192 π)))))

theorem instrs_b192_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b192 place_forward) :=
  .cons (instr_b192_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b192_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b192_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b192_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b192 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b192 : ∀ x ∈ codeRange (place_forward.blockAddr code 192) (instrs_b192 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2e48 18 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b192 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 192 (b192 place_forward) (instrs_b192 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b192_lockstep cm _, fun x hx => hcode x (code_b192 x hx)⟩

noncomputable def instrs_b193 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 193)) (π.pc code 1160) [0x48, 0x63, 0xC8] (o_b193_0 π)
    (.cons rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1161) [0x8B, 0x7C, 0x24, 0x5C] (o_b193_1 π)
    (.cons rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1162) [0xF3, 0x41, 0x0F, 0x10, 0x0C, 0x8E] (o_b193_2 π)
    (.cons rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1163) [0x48, 0x8D, 0x14, 0x8D, 0x00, 0x00, 0x00, 0x00] (o_b193_3 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1164) [0x8D, 0x48, 0x01] (o_b193_4 π)
    (.cons rmap%[(0, 0), (1, 63), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1165) [0xF3, 0x0F, 0x59, 0xC9] (o_b193_5 π)
    (.cons rmap%[(0, 0), (1, 63), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 66), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1166) [0xF3, 0x0F, 0x58, 0xC1] (o_b193_6 π)
    (.cons rmap%[(0, 0), (1, 63), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 69), (24, 66), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1167) [0x39, 0xCF] (o_b193_7 π)
    (.last rmap%[(0, 0), (1, 63), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (20, 72), (21, 73), (22, 22), (23, 69), (24, 66), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1168) [0x0F, 0x8E, 0x0E, 0x02, 0x00, 0x00] 1 (t_b193 π)))))))))

theorem instrs_b193_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b193 place_forward) :=
  .cons (instr_b193_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b193_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b193_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b193_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b193_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b193_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b193_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b193_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b193 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b193 : ∀ x ∈ codeRange (place_forward.blockAddr code 193) (instrs_b193 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2e5a 40 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b193 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 193 (b193 place_forward) (instrs_b193 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b193_lockstep cm _, fun x hx => hcode x (code_b193 x hx)⟩

noncomputable def instrs_b194 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 194)) (π.pc code 1169) [0xF3, 0x41, 0x0F, 0x10, 0x4C, 0x16, 0x04] (o_b194_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1170) [0x83, 0xC0, 0x02] (o_b194_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1171) [0xF3, 0x0F, 0x59, 0xC9] (o_b194_2 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1172) [0xF3, 0x0F, 0x58, 0xC1] (o_b194_3 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1173) [0x39, 0xC7] (o_b194_4 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 63), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1174) [0x0F, 0x8E, 0xC9, 0x01, 0x00, 0x00] 1 (t_b194 π))))))

theorem instrs_b194_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b194 place_forward) :=
  .cons (instr_b194_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b194_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b194_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b194_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b194_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b194 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b194 : ∀ x ∈ codeRange (place_forward.blockAddr code 194) (instrs_b194 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2e82 26 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b194 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 194 (b194 place_forward) (instrs_b194 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b194_lockstep cm _, fun x hx => hcode x (code_b194 x hx)⟩

noncomputable def instrs_b195 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 195)) (π.pc code 1175) [0xF3, 0x41, 0x0F, 0x10, 0x4C, 0x16, 0x08] (o_b195_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1176) [0xF3, 0x0F, 0x59, 0xC9] (o_b195_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1177) [0xF3, 0x0F, 0x58, 0xC8] (o_b195_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1178) [0xF3, 0x0F, 0x5E, 0xCB] (o_b195_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 64), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1179) [0xF3, 0x0F, 0x58, 0x0D, 0x8D, 0xF8, 0x00, 0x00] (o_b195_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 67), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1180) [0x0F, 0x28, 0xC1] (o_b195_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 69), (24, 67), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1181) [0x66, 0x0F, 0xEF, 0xC9] (o_b195_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 69), (24, 71), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1182) [0x0F, 0x2E, 0xC8] (o_b195_7 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 74), (19, 75), (22, 22), (23, 69), (24, 71), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 73), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1183) [0x0F, 0x87, 0xB7, 0x01, 0x00, 0x00] 1 (t_b195 π)))))))))

theorem instrs_b195_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b195 place_forward) :=
  .cons (instr_b195_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b195_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b195_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b195_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b195_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b195_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b195_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b195_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b195 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b195 : ∀ x ∈ codeRange (place_forward.blockAddr code 195) (instrs_b195 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2e9c 43 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b195 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 195 (b195 place_forward) (instrs_b195 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b195_lockstep cm _, fun x hx => hcode x (code_b195 x hx)⟩

noncomputable def instrs_b196 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 196)) (π.pc code 1184) [0xF3, 0x0F, 0x51, 0xC0] (o_b196_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1185) [0xF3, 0x0F, 0x10, 0x0D, 0xCD, 0xF8, 0x00, 0x00] (o_b196_1 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 56), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1186) [0xF3, 0x0F, 0x5E, 0xC8] 1 (t_b196 π)))

theorem instrs_b196_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b196 place_forward) :=
  .cons (instr_b196_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b196_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b196 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b196 : ∀ x ∈ codeRange (place_forward.blockAddr code 196) (instrs_b196 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2ec7 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b196 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 196 (b196 place_forward) (instrs_b196 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b196_lockstep cm _, fun x hx => hcode x (code_b196 x hx)⟩

noncomputable def instrs_b197 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 197)) (π.pc code 1187) [0x48, 0x8D, 0x53, 0x04] (o_b197_0 π)
    (.cons rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1188) [0x4C, 0x89, 0xF0] (o_b197_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1189) [0x48, 0x29, 0xD0] (o_b197_2 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1190) [0x48, 0x83, 0xF8, 0x08] (o_b197_3 π)
    (.last rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 61), (19, 62), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1191) [0x0F, 0x86, 0xD5, 0x01, 0x00, 0x00] 1 (t_b197 π)))))

theorem instrs_b197_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b197 place_forward) :=
  .cons (instr_b197_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b197_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b197_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b197_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b197 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b197 : ∀ x ∈ codeRange (place_forward.blockAddr code 197) (instrs_b197 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2ed7 20 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b197 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 197 (b197 place_forward) (instrs_b197 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b197_lockstep cm _, fun x hx => hcode x (code_b197 x hx)⟩

noncomputable def instrs_b198 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 198)) (π.pc code 1192) [0x41, 0x83, 0xF9, 0x02] (o_b198_0 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 55), (19, 56), (22, 22), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1193) [0x0F, 0x86, 0x80, 0x02, 0x00, 0x00] 1 (t_b198 π))

theorem instrs_b198_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b198 place_forward) :=
  .cons (instr_b198_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b198 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b198 : ∀ x ∈ codeRange (place_forward.blockAddr code 198) (instrs_b198 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2eeb 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b198 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 198 (b198 place_forward) (instrs_b198 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b198_lockstep cm _, fun x hx => hcode x (code_b198 x hx)⟩

noncomputable def instrs_b199 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 199)) (π.pc code 1194) [0x8B, 0x54, 0x24, 0x5C] (o_b199_0 π)
    (.cons rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1195) [0x0F, 0x28, 0xD1] (o_b199_1 π)
    (.cons rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 57), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1196) [0x31, 0xC0] (o_b199_2 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 57), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1197) [0x0F, 0xC6, 0xD2, 0x00] (o_b199_3 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 61), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1198) [0xC1, 0xEA, 0x02] (o_b199_4 π)
    (.last rmap%[(0, 59), (1, 1), (2, 63), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 61), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1199) [0x48, 0xC1, 0xE2, 0x04] 1 (t_b199 π))))))

theorem instrs_b199_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b199 place_forward) :=
  .cons (instr_b199_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b199_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b199_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b199_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b199_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b199 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b199 : ∀ x ∈ codeRange (place_forward.blockAddr code 199) (instrs_b199 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2ef5 20 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b199 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 199 (b199 place_forward) (instrs_b199 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b199_lockstep cm _, fun x hx => hcode x (code_b199 x hx)⟩

noncomputable def instrs_b200 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 200)) (π.pc code 1200) [0x41, 0x0F, 0x10, 0x04, 0x06] (o_b200_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1201) [0x0F, 0x10, 0x24, 0x03] (o_b200_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1202) [0x0F, 0x59, 0xC2] (o_b200_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1203) [0x0F, 0x59, 0xC4] (o_b200_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1204) [0x41, 0x0F, 0x11, 0x04, 0x06] (o_b200_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1205) [0x48, 0x83, 0xC0, 0x10] (o_b200_5 π)
    (.cons rmap%[(0, 66), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1206) [0x48, 0x39, 0xC2] (o_b200_6 π)
    (.last rmap%[(0, 66), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 68), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1207) [0x75, 0xE3] 1 (t_b200 π))))))))

theorem instrs_b200_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b200 place_forward) :=
  .cons (instr_b200_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b200_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b200_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b200_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b200_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b200_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b200_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b200 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b200 : ∀ x ∈ codeRange (place_forward.blockAddr code 200) (instrs_b200 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2f09 29 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b200 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 200 (b200 place_forward) (instrs_b200 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b200_lockstep cm _, fun x hx => hcode x (code_b200 x hx)⟩

noncomputable def instrs_b201 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 201)) (π.pc code 1208) [0x8B, 0x7C, 0x24, 0x5C] (o_b201_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1209) [0x89, 0xF8] (o_b201_1 π)
    (.cons rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1210) [0x83, 0xE0, 0xFC] (o_b201_2 π)
    (.cons rmap%[(0, 59), (1, 1), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1211) [0x89, 0xC2] (o_b201_3 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1212) [0x39, 0xC7] (o_b201_4 π)
    (.last rmap%[(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1213) [0x74, 0x4E] 1 (t_b201 π))))))

theorem instrs_b201_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b201 place_forward) :=
  .cons (instr_b201_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b201_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b201_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b201_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b201_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b201 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b201 : ∀ x ∈ codeRange (place_forward.blockAddr code 201) (instrs_b201 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2f26 15 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b201 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 201 (b201 place_forward) (instrs_b201 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b201_lockstep cm _, fun x hx => hcode x (code_b201 x hx)⟩

noncomputable def instrs_b202 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 202)) (π.pc code 1214) [0x29, 0xC7] (o_b202_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1215) [0x89, 0xFD] (o_b202_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1216) [0x83, 0xFF, 0x01] (o_b202_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1217) [0x74, 0x32] 1 (t_b202 π))))

theorem instrs_b202_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b202 place_forward) :=
  .cons (instr_b202_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b202_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b202_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b202 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b202 : ∀ x ∈ codeRange (place_forward.blockAddr code 202) (instrs_b202 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2f35 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b202 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 202 (b202 place_forward) (instrs_b202 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b202_lockstep cm _, fun x hx => hcode x (code_b202 x hx)⟩

noncomputable def instrs_b203 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 203)) (π.pc code 1218) [0xF3, 0x41, 0x0F, 0x7E, 0x04, 0x96] (o_b203_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1219) [0x0F, 0x28, 0xD1] (o_b203_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1220) [0x0F, 0xC6, 0xD2, 0xE0] (o_b203_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1221) [0xF3, 0x0F, 0x7E, 0xD2] (o_b203_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1222) [0x0F, 0x59, 0xC2] (o_b203_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 64), (24, 24), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1223) [0xF3, 0x0F, 0x7E, 0x14, 0x93] (o_b203_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 64), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1224) [0xF3, 0x0F, 0x7E, 0xC0] (o_b203_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 68), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1225) [0x0F, 0x59, 0xC2] (o_b203_7 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 71), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1226) [0x41, 0x0F, 0x13, 0x04, 0x96] (o_b203_8 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 71), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1227) [0x40, 0xF6, 0xC5, 0x01] (o_b203_9 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 74), (22, 22), (23, 71), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1228) [0x74, 0x1A] 1 (t_b203 π)))))))))))

theorem instrs_b203_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b203 place_forward) :=
  .cons (instr_b203_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b203_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b203_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b203_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b203_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b203_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b203_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b203_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b203_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b203_9 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b203 cm blockCode) (List.cons_ne_nil _ _)))))))))))

theorem code_b203 : ∀ x ∈ codeRange (place_forward.blockAddr code 203) (instrs_b203 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2f3e 43 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b203 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 203 (b203 place_forward) (instrs_b203 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b203_lockstep cm _, fun x hx => hcode x (code_b203 x hx)⟩

noncomputable def instrs_b204 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 204)) (π.pc code 1229) [0x89, 0xEA] (o_b204_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1230) [0x83, 0xE2, 0xFE] (o_b204_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1231) [0x01, 0xD0] 1 (t_b204 π)))

theorem instrs_b204_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b204 place_forward) :=
  .cons (instr_b204_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b204_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b204 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b204 : ∀ x ∈ codeRange (place_forward.blockAddr code 204) (instrs_b204 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2f69 7 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b204 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 204 (b204 place_forward) (instrs_b204 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b204_lockstep cm _, fun x hx => hcode x (code_b204 x hx)⟩

noncomputable def instrs_b205 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 205)) (π.pc code 1232) [0x48, 0x98] (o_b205_0 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1233) [0x49, 0x8D, 0x14, 0x86] (o_b205_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1234) [0xF3, 0x0F, 0x59, 0x0A] (o_b205_2 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1235) [0xF3, 0x0F, 0x59, 0x0C, 0x83] (o_b205_3 π)
    (.last rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1236) [0xF3, 0x0F, 0x11, 0x0A] 1 (t_b205 π)))))

theorem instrs_b205_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b205 place_forward) :=
  .cons (instr_b205_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b205_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b205_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b205_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b205 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b205 : ∀ x ∈ codeRange (place_forward.blockAddr code 205) (instrs_b205 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2f70 19 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b205 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 205 (b205 place_forward) (instrs_b205 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b205_lockstep cm _, fun x hx => hcode x (code_b205 x hx)⟩

noncomputable def instrs_b206 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 206)) (π.pc code 1237) [0x8B, 0x6C, 0x24, 0x5C] (o_b206_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1238) [0x4C, 0x8B, 0x7C, 0x24, 0x70] (o_b206_1 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1239) [0x4C, 0x89, 0xF6] (o_b206_2 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1240) [0x89, 0xEA] (o_b206_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 61), (3, 3), (4, 4), (5, 55), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1241) [0x4C, 0x89, 0xFF] (o_b206_4 π)
    (.last rmap%[(0, 0), (1, 1), (2, 61), (3, 3), (4, 4), (5, 55), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1242) [0xE8, 0x17, 0xD9, 0xFF, 0xFF] 1 (t_b206 π))))))

theorem instrs_b206_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b206 place_forward) :=
  .cons (instr_b206_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b206_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b206_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b206_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b206_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b206 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b206 : ∀ x ∈ codeRange (place_forward.blockAddr code 206) (instrs_b206 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2f83 22 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b206 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 206 (b206 place_forward) (instrs_b206 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b206_lockstep cm _, fun x hx => hcode x (code_b206 x hx)⟩

noncomputable def instrs_b207 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 207)) (π.pc code 1243) [0x48, 0x8B, 0x44, 0x24, 0x38] (o_b207_0 π)
    (.cons rmap%[(0, 55), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1244) [0x89, 0xE9] (o_b207_1 π)
    (.cons rmap%[(0, 55), (1, 57), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1245) [0x4C, 0x89, 0xFE] (o_b207_2 π)
    (.cons rmap%[(0, 55), (1, 57), (4, 4), (5, 5), (6, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1246) [0x48, 0x8B, 0x98, 0xF0, 0x00, 0x00, 0x00] (o_b207_3 π)
    (.cons rmap%[(0, 55), (1, 57), (3, 61), (4, 4), (5, 5), (6, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1247) [0x48, 0x8B, 0x90, 0x80, 0x00, 0x00, 0x00] (o_b207_4 π)
    (.cons rmap%[(0, 55), (1, 57), (2, 63), (3, 61), (4, 4), (5, 5), (6, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1248) [0x44, 0x8B, 0x40, 0x14] (o_b207_5 π)
    (.cons rmap%[(0, 55), (1, 57), (2, 63), (3, 61), (4, 4), (5, 5), (6, 59), (8, 65), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1249) [0x48, 0x89, 0xDF] (o_b207_6 π)
    (.last rmap%[(0, 55), (1, 57), (2, 63), (3, 61), (4, 4), (5, 5), (6, 59), (7, 67), (8, 65), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1250) [0xE8, 0x03, 0xE7, 0xFF, 0xFF] 1 (t_b207 π))))))))

theorem instrs_b207_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b207 place_forward) :=
  .cons (instr_b207_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b207_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b207_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b207_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b207_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b207_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b207_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b207 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b207 : ∀ x ∈ codeRange (place_forward.blockAddr code 207) (instrs_b207 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2f99 36 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b207 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 207 (b207 place_forward) (instrs_b207 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b207_lockstep cm _, fun x hx => hcode x (code_b207 x hx)⟩

noncomputable def instrs_b208 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 208)) (π.pc code 1251) [0x48, 0x81, 0xC4, 0x38, 0x01, 0x00, 0x00] (o_b208_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1252) [0x48, 0x89, 0xD8] (o_b208_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1253) [0x5B] (o_b208_2 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1254) [0x5D] (o_b208_3 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 63), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1255) [0x41, 0x5C] (o_b208_4 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 66), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1256) [0x41, 0x5D] (o_b208_5 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 69), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1257) [0x41, 0x5E] (o_b208_6 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 72), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1258) [0x41, 0x5F] (o_b208_7 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 75), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1259) [0xC3] 1 (t_b208 π)))))))))

theorem instrs_b208_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b208 place_forward) :=
  .cons (instr_b208_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b208_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b208_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b208_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b208_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b208_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b208_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b208_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b208 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b208 : ∀ x ∈ codeRange (place_forward.blockAddr code 208) (instrs_b208 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2fbd 21 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b208 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 208 (b208 place_forward) (instrs_b208 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b208_lockstep cm _, fun x hx => hcode x (code_b208 x hx)⟩

noncomputable def instrs_b209 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 209)) (π.pc code 1260) [0x48, 0x8B, 0x8C, 0x24, 0xD8, 0x00, 0x00, 0x00] (o_b209_0 π)
    (.cons rmap%[(1, 55), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1261) [0x48, 0x01, 0x8C, 0x24, 0xB8, 0x00, 0x00, 0x00] (o_b209_1 π)
    (.cons rmap%[(1, 55), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1262) [0x48, 0x8B, 0x4C, 0x24, 0x38] (o_b209_2 π)
    (.cons rmap%[(1, 58), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1263) [0x48, 0x8B, 0xBC, 0x24, 0xB8, 0x00, 0x00, 0x00] (o_b209_3 π)
    (.cons rmap%[(1, 58), (3, 3), (4, 4), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1264) [0x48, 0x83, 0x84, 0x24, 0xB0, 0x00, 0x00, 0x00, 0x01] (o_b209_4 π)
    (.cons rmap%[(1, 58), (3, 3), (4, 4), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1265) [0x48, 0x8B, 0x84, 0x24, 0xB0, 0x00, 0x00, 0x00] (o_b209_5 π)
    (.cons rmap%[(0, 63), (1, 58), (3, 3), (4, 4), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1266) [0x39, 0x41, 0x08] (o_b209_6 π)
    (.last rmap%[(0, 63), (1, 58), (3, 3), (4, 4), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1267) [0x0F, 0x8E, 0x7A, 0xFF, 0xFF, 0xFF] 1 (t_b209 π))))))))

theorem instrs_b209_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b209 place_forward) :=
  .cons (instr_b209_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b209_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b209_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b209_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b209_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b209_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b209_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b209 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b209 : ∀ x ∈ codeRange (place_forward.blockAddr code 209) (instrs_b209 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x2fd2 55 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b209 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 209 (b209 place_forward) (instrs_b209 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b209_lockstep cm _, fun x hx => hcode x (code_b209 x hx)⟩

noncomputable def instrs_b210 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 210)) (π.pc code 1268) [0x89, 0x44, 0x24, 0x2C] (o_b210_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1269) [0x48, 0x8D, 0x04, 0xBD, 0x00, 0x00, 0x00, 0x00] (o_b210_1 π)
    (.cons rmap%[(0, 56), (1, 1), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1270) [0x48, 0x89, 0x84, 0x24, 0xC8, 0x00, 0x00, 0x00] (o_b210_2 π)
    (.last rmap%[(0, 56), (1, 1), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1271) [0xE9, 0x3B, 0xEE, 0xFF, 0xFF] 1 (t_b210 π))))

theorem instrs_b210_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b210 place_forward) :=
  .cons (instr_b210_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b210_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b210_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b210 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b210 : ∀ x ∈ codeRange (place_forward.blockAddr code 210) (instrs_b210 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x3009 25 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b210 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 210 (b210 place_forward) (instrs_b210 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b210_lockstep cm _, fun x hx => hcode x (code_b210 x hx)⟩

noncomputable def instrs_b211 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 211)) (π.pc code 1272) [0x44, 0x89, 0xE2] (o_b211_0 π)
    (.cons rmap%[(2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1273) [0x31, 0xC0] (o_b211_1 π)
    (.cons rmap%[(0, 57), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1274) [0x31, 0xC9] (o_b211_2 π)
    (.last rmap%[(0, 57), (1, 59), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1275) [0xE9, 0x59, 0xF8, 0xFF, 0xFF] 1 (t_b211 π))))

theorem instrs_b211_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b211 place_forward) :=
  .cons (instr_b211_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b211_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b211_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b211 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b211 : ∀ x ∈ codeRange (place_forward.blockAddr code 211) (instrs_b211 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x3022 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b211 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 211 (b211 place_forward) (instrs_b211 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b211_lockstep cm _, fun x hx => hcode x (code_b211 x hx)⟩

noncomputable def instrs_b212 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 212)) (π.pc code 1276) [0xF3, 0x41, 0x0F, 0x10, 0x06] (o_b212_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1277) [0x66, 0x0F, 0xEF, 0xC9] (o_b212_1 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1278) [0x31, 0xC0] (o_b212_2 π)
    (.cons rmap%[(0, 59), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1279) [0x31, 0xD2] (o_b212_3 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1280) [0xF3, 0x0F, 0x59, 0xC0] (o_b212_4 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1281) [0xF3, 0x0F, 0x58, 0xC1] (o_b212_5 π)
    (.last rmap%[(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1282) [0xE9, 0x5D, 0xF7, 0xFF, 0xFF] 1 (t_b212 π)))))))

theorem instrs_b212_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b212 place_forward) :=
  .cons (instr_b212_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b212_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b212_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b212_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b212_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b212_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b212 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b212 : ∀ x ∈ codeRange (place_forward.blockAddr code 212) (instrs_b212 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x302e 26 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b212 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 212 (b212 place_forward) (instrs_b212 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b212_lockstep cm _, fun x hx => hcode x (code_b212 x hx)⟩

noncomputable def instrs_b213 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 213)) (π.pc code 1283) [0x31, 0xC9] (o_b213_0 π)
    (.cons rmap%[(1, 55), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1284) [0x31, 0xC0] (o_b213_1 π)
    (.last rmap%[(0, 57), (1, 55), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1285) [0xE9, 0x82, 0xF6, 0xFF, 0xFF] 1 (t_b213 π)))

theorem instrs_b213_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b213 place_forward) :=
  .cons (instr_b213_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b213_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b213 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b213 : ∀ x ∈ codeRange (place_forward.blockAddr code 213) (instrs_b213 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x3048 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b213 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 213 (b213 place_forward) (instrs_b213 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b213_lockstep cm _, fun x hx => hcode x (code_b213 x hx)⟩

noncomputable def instrs_b214 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 214)) (π.pc code 1286) [0x89, 0xF9] (o_b214_0 π)
    (.cons rmap%[(1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1287) [0x31, 0xD2] (o_b214_1 π)
    (.cons rmap%[(1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1288) [0x31, 0xC0] (o_b214_2 π)
    (.last rmap%[(0, 59), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1289) [0xE9, 0x77, 0xFA, 0xFF, 0xFF] 1 (t_b214 π))))

theorem instrs_b214_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b214 place_forward) :=
  .cons (instr_b214_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b214_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b214_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b214 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b214 : ∀ x ∈ codeRange (place_forward.blockAddr code 214) (instrs_b214 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x3051 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b214 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 214 (b214 place_forward) (instrs_b214 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b214_lockstep cm _, fun x hx => hcode x (code_b214 x hx)⟩

noncomputable def instrs_b215 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 215)) (π.pc code 1290) [0x31, 0xC0] (o_b215_0 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1291) [0x31, 0xF6] (o_b215_1 π)
    (.last rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1292) [0xE9, 0x56, 0xED, 0xFF, 0xFF] 1 (t_b215 π)))

theorem instrs_b215_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b215 place_forward) :=
  .cons (instr_b215_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b215_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b215 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b215 : ∀ x ∈ codeRange (place_forward.blockAddr code 215) (instrs_b215 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x305c 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b215 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 215 (b215 place_forward) (instrs_b215 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b215_lockstep cm _, fun x hx => hcode x (code_b215 x hx)⟩

noncomputable def instrs_b216 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 216)) (π.pc code 1293) [0xF3, 0x0F, 0x5E, 0xC3] (o_b216_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1294) [0x66, 0x0F, 0xEF, 0xC9] (o_b216_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1295) [0xF3, 0x0F, 0x58, 0x05, 0xCF, 0xF6, 0x00, 0x00] (o_b216_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1296) [0x0F, 0x2E, 0xC8] (o_b216_3 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 64), (19, 65), (22, 22), (23, 61), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1297) [0x0F, 0x86, 0x49, 0xFE, 0xFF, 0xFF] 1 (t_b216 π)))))

theorem instrs_b216_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b216 place_forward) :=
  .cons (instr_b216_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b216_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b216_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b216_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b216 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b216 : ∀ x ∈ codeRange (place_forward.blockAddr code 216) (instrs_b216 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x3065 25 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b216 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 216 (b216 place_forward) (instrs_b216 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b216_lockstep cm _, fun x hx => hcode x (code_b216 x hx)⟩

noncomputable def instrs_b217 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 217)) (π.pc code 1298) [0x44, 0x89, 0x4C, 0x24, 0x08] (o_b217_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1299) [0xE8, 0x7A, 0x42, 0x00, 0x00] 1 (t_b217 π))

theorem instrs_b217_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b217 place_forward) :=
  .cons (instr_b217_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b217 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b217 : ∀ x ∈ codeRange (place_forward.blockAddr code 217) (instrs_b217 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x307e 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b217 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 217 (b217 place_forward) (instrs_b217 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b217_lockstep cm _, fun x hx => hcode x (code_b217 x hx)⟩

noncomputable def instrs_b218 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 218)) (π.pc code 1300) [0x44, 0x8B, 0x4C, 0x24, 0x08] (o_b218_0 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1301) [0xEB, 0x1A] 1 (t_b218 π))

theorem instrs_b218_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b218 place_forward) :=
  .cons (instr_b218_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b218 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b218 : ∀ x ∈ codeRange (place_forward.blockAddr code 218) (instrs_b218 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x3088 7 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b218 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 218 (b218 place_forward) (instrs_b218 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b218_lockstep cm _, fun x hx => hcode x (code_b218 x hx)⟩

noncomputable def instrs_b219 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 219)) (π.pc code 1302) [0xF3, 0x0F, 0x5E, 0xC3] (o_b219_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1303) [0x66, 0x0F, 0xEF, 0xC9] (o_b219_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1304) [0xF3, 0x0F, 0x58, 0x05, 0xA4, 0xF6, 0x00, 0x00] (o_b219_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1305) [0x0F, 0x2E, 0xC8] (o_b219_3 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 64), (19, 65), (22, 22), (23, 61), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1306) [0x77, 0xD9] 1 (t_b219 π)))))

theorem instrs_b219_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b219 place_forward) :=
  .cons (instr_b219_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b219_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b219_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b219_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b219 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b219 : ∀ x ∈ codeRange (place_forward.blockAddr code 219) (instrs_b219 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x3090 21 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b219 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 219 (b219 place_forward) (instrs_b219 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b219_lockstep cm _, fun x hx => hcode x (code_b219 x hx)⟩

noncomputable def instrs_b220 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 220)) (π.pc code 1307) [0xF3, 0x0F, 0x51, 0xC0] 1 (t_b220 π)

theorem instrs_b220_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b220 place_forward) :=
  .last (last_b220 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b220 : ∀ x ∈ codeRange (place_forward.blockAddr code 220) (instrs_b220 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x30a5 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b220 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 220 (b220 place_forward) (instrs_b220 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b220_lockstep cm _, fun x hx => hcode x (code_b220 x hx)⟩

noncomputable def instrs_b221 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 221)) (π.pc code 1308) [0xF3, 0x0F, 0x10, 0x0D, 0xEF, 0xF6, 0x00, 0x00] (o_b221_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1309) [0x83, 0x7C, 0x24, 0x5C, 0x01] (o_b221_1 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 57), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1310) [0xF3, 0x0F, 0x5E, 0xC8] (o_b221_2 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 57), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1311) [0x0F, 0x85, 0x17, 0xFE, 0xFF, 0xFF] 1 (t_b221 π))))

theorem instrs_b221_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b221 place_forward) :=
  .cons (instr_b221_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b221_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b221_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b221 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b221 : ∀ x ∈ codeRange (place_forward.blockAddr code 221) (instrs_b221 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x30a9 23 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b221 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 221 (b221 place_forward) (instrs_b221 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b221_lockstep cm _, fun x hx => hcode x (code_b221 x hx)⟩

noncomputable def instrs_b222 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 222)) (π.pc code 1312) [0x31, 0xC0] 1 (t_b222 π)

theorem instrs_b222_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b222 place_forward) :=
  .last (last_b222 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b222 : ∀ x ∈ codeRange (place_forward.blockAddr code 222) (instrs_b222 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x30c0 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b222 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 222 (b222 place_forward) (instrs_b222 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b222_lockstep cm _, fun x hx => hcode x (code_b222 x hx)⟩

noncomputable def instrs_b223 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 223)) (π.pc code 1313) [0xF3, 0x41, 0x0F, 0x10, 0x04, 0x06] (o_b223_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1314) [0xF3, 0x0F, 0x59, 0xC1] (o_b223_1 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1315) [0xF3, 0x0F, 0x59, 0x04, 0x03] (o_b223_2 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1316) [0xF3, 0x41, 0x0F, 0x11, 0x04, 0x06] (o_b223_3 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1317) [0x48, 0x83, 0xC0, 0x04] (o_b223_4 π)
    (.cons rmap%[(0, 64), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1318) [0x48, 0x39, 0x84, 0x24, 0xA8, 0x00, 0x00, 0x00] (o_b223_5 π)
    (.last rmap%[(0, 64), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 66), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1319) [0x75, 0xDD] 1 (t_b223 π)))))))

theorem instrs_b223_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b223 place_forward) :=
  .cons (instr_b223_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b223_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b223_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b223_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b223_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b223_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b223 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b223 : ∀ x ∈ codeRange (place_forward.blockAddr code 223) (instrs_b223 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x30c2 35 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b223 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 223 (b223 place_forward) (instrs_b223 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b223_lockstep cm _, fun x hx => hcode x (code_b223 x hx)⟩

noncomputable def instrs_b224 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 224)) (π.pc code 1320) [0xE9, 0x99, 0xFE, 0xFF, 0xFF] 1 (t_b224 π)

theorem instrs_b224_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b224 place_forward) :=
  .last (last_b224 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b224 : ∀ x ∈ codeRange (place_forward.blockAddr code 224) (instrs_b224 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x30e5 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b224 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 224 (b224 place_forward) (instrs_b224 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b224_lockstep cm _, fun x hx => hcode x (code_b224 x hx)⟩

noncomputable def instrs_b225 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 225)) (π.pc code 1321) [0x48, 0x8B, 0x44, 0x24, 0x38] (o_b225_0 π)
    (.cons rmap%[(0, 55), (4, 4), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1322) [0x8B, 0x4C, 0x24, 0x5C] (o_b225_1 π)
    (.cons rmap%[(0, 55), (1, 57), (4, 4), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1323) [0x48, 0x8B, 0x58, 0x78] (o_b225_2 π)
    (.cons rmap%[(0, 55), (1, 57), (3, 59), (4, 4), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1324) [0x85, 0xC9] (o_b225_3 π)
    (.last rmap%[(0, 55), (1, 57), (3, 59), (4, 4), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (20, 62), (21, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1325) [0x0F, 0x8E, 0xC9, 0x00, 0x00, 0x00] 1 (t_b225 π)))))

theorem instrs_b225_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b225 place_forward) :=
  .cons (instr_b225_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b225_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b225_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b225_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b225 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b225 : ∀ x ∈ codeRange (place_forward.blockAddr code 225) (instrs_b225 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x30ea 21 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b225 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 225 (b225 place_forward) (instrs_b225 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b225_lockstep cm _, fun x hx => hcode x (code_b225 x hx)⟩

noncomputable def instrs_b226 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 226)) (π.pc code 1326) [0x8B, 0x44, 0x24, 0x5C] (o_b226_0 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (6, 6), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1327) [0x66, 0x0F, 0xEF, 0xDB] (o_b226_1 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (6, 6), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 57), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1328) [0xF3, 0x0F, 0x2A, 0xD8] (o_b226_2 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (6, 6), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 60), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1329) [0x44, 0x8D, 0x48, 0xFF] (o_b226_3 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (6, 6), (8, 8), (9, 62), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 60), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1330) [0x48, 0x8B, 0x44, 0x24, 0x38] (o_b226_4 π)
    (.cons rmap%[(0, 64), (1, 1), (3, 3), (4, 4), (6, 6), (8, 8), (9, 62), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 60), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1331) [0x48, 0x05, 0xB0, 0x00, 0x00, 0x00] (o_b226_5 π)
    (.cons rmap%[(0, 66), (1, 1), (3, 3), (4, 4), (6, 6), (8, 8), (9, 62), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 60), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1332) [0x48, 0x89, 0x44, 0x24, 0x70] (o_b226_6 π)
    (.last rmap%[(0, 66), (1, 1), (3, 3), (4, 4), (6, 6), (8, 8), (9, 62), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 60), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1333) [0xE9, 0xD3, 0xFC, 0xFF, 0xFF] 1 (t_b226 π))))))))

theorem instrs_b226_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b226 place_forward) :=
  .cons (instr_b226_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b226_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b226_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b226_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b226_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b226_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b226_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b226 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b226 : ∀ x ∈ codeRange (place_forward.blockAddr code 226) (instrs_b226 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x30ff 37 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b226 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 226 (b226 place_forward) (instrs_b226 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b226_lockstep cm _, fun x hx => hcode x (code_b226 x hx)⟩

noncomputable def instrs_b227 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 227)) (π.pc code 1334) [0x48, 0x89, 0xF8] (o_b227_0 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1335) [0x66, 0x0F, 0xEF, 0xDB] (o_b227_1 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 57), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1336) [0x45, 0x31, 0xC0] (o_b227_2 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (9, 9), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 57), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1337) [0x45, 0x31, 0xD2] (o_b227_3 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (9, 9), (10, 61), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 57), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1338) [0x48, 0x8D, 0xBF, 0xB0, 0x00, 0x00, 0x00] (o_b227_4 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 63), (8, 59), (9, 9), (10, 61), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 57), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1339) [0x48, 0x05, 0xC0, 0x00, 0x00, 0x00] (o_b227_5 π)
    (.cons rmap%[(0, 65), (1, 1), (3, 3), (4, 4), (5, 5), (7, 63), (8, 59), (9, 9), (10, 61), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 57), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1340) [0x48, 0xC7, 0x84, 0x24, 0xB0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b227_6 π)
    (.cons rmap%[(0, 65), (1, 1), (3, 3), (4, 4), (5, 5), (7, 63), (8, 59), (9, 9), (10, 61), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 57), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1341) [0xF3, 0x0F, 0x2A, 0x5C, 0x24, 0x5C] (o_b227_7 π)
    (.cons rmap%[(0, 65), (1, 1), (3, 3), (4, 4), (5, 5), (7, 63), (8, 59), (9, 9), (10, 61), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1342) [0xC7, 0x44, 0x24, 0x2C, 0x00, 0x00, 0x00, 0x00] (o_b227_8 π)
    (.cons rmap%[(0, 65), (1, 1), (3, 3), (4, 4), (5, 5), (7, 63), (8, 59), (9, 9), (10, 61), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1343) [0x48, 0x89, 0x7C, 0x24, 0x70] (o_b227_9 π)
    (.cons rmap%[(0, 65), (1, 1), (3, 3), (4, 4), (5, 5), (7, 63), (8, 59), (9, 9), (10, 61), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1344) [0x48, 0x89, 0x84, 0x24, 0xE0, 0x00, 0x00, 0x00] (o_b227_10 π)
    (.last rmap%[(0, 65), (1, 1), (3, 3), (4, 4), (5, 5), (7, 63), (8, 59), (9, 9), (10, 61), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1345) [0xE9, 0x9E, 0xEC, 0xFF, 0xFF] 1 (t_b227 π))))))))))))

theorem instrs_b227_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b227 place_forward) :=
  .cons (instr_b227_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b227_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b227_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b227_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b227_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b227_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b227_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b227_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b227_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b227_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b227_10 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b227 cm blockCode) (List.cons_ne_nil _ _))))))))))))

theorem code_b227 : ∀ x ∈ codeRange (place_forward.blockAddr code 227) (instrs_b227 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x3124 70 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b227 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 227 (b227 place_forward) (instrs_b227 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b227_lockstep cm _, fun x hx => hcode x (code_b227 x hx)⟩

noncomputable def instrs_b228 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 228)) (π.pc code 1346) [0x66, 0x0F, 0xEF, 0xC0] (o_b228_0 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1347) [0x31, 0xC0] (o_b228_1 π)
    (.last rmap%[(0, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1348) [0xE9, 0xE5, 0xFC, 0xFF, 0xFF] 1 (t_b228 π)))

theorem instrs_b228_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b228 place_forward) :=
  .cons (instr_b228_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b228_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b228 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b228 : ∀ x ∈ codeRange (place_forward.blockAddr code 228) (instrs_b228 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x316a 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b228 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 228 (b228 place_forward) (instrs_b228 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b228_lockstep cm _, fun x hx => hcode x (code_b228 x hx)⟩

noncomputable def instrs_b229 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 229)) (π.pc code 1349) [0x31, 0xC0] (o_b229_0 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1350) [0x31, 0xD2] (o_b229_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1351) [0xE9, 0xC0, 0xFD, 0xFF, 0xFF] 1 (t_b229 π)))

theorem instrs_b229_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b229 place_forward) :=
  .cons (instr_b229_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b229_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b229 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b229 : ∀ x ∈ codeRange (place_forward.blockAddr code 229) (instrs_b229 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x3175 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b229 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 229 (b229 place_forward) (instrs_b229 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b229_lockstep cm _, fun x hx => hcode x (code_b229 x hx)⟩

noncomputable def instrs_b230 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 230)) (π.pc code 1352) [0x44, 0x89, 0x4C, 0x24, 0x20] (o_b230_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1353) [0x44, 0x89, 0x5C, 0x24, 0x18] (o_b230_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1354) [0x4C, 0x89, 0x44, 0x24, 0x10] (o_b230_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1355) [0x4C, 0x89, 0x54, 0x24, 0x08] (o_b230_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1356) [0xF3, 0x0F, 0x11, 0x5C, 0x24, 0x40] (o_b230_4 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1357) [0xE8, 0x65, 0x41, 0x00, 0x00] 1 (t_b230 π))))))

theorem instrs_b230_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b230 place_forward) :=
  .cons (instr_b230_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b230_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b230_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b230_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b230_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b230 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b230 : ∀ x ∈ codeRange (place_forward.blockAddr code 230) (instrs_b230 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x317e 31 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b230 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 230 (b230 place_forward) (instrs_b230 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b230_lockstep cm _, fun x hx => hcode x (code_b230 x hx)⟩

noncomputable def instrs_b231 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 231)) (π.pc code 1358) [0x4C, 0x8B, 0x54, 0x24, 0x08] (o_b231_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1359) [0x4C, 0x8B, 0x44, 0x24, 0x10] (o_b231_1 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1360) [0xF3, 0x0F, 0x10, 0x15, 0xF1, 0xF5, 0x00, 0x00] (o_b231_2 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1361) [0x44, 0x8B, 0x5C, 0x24, 0x18] (o_b231_3 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (10, 55), (11, 61), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1362) [0x44, 0x8B, 0x4C, 0x24, 0x20] (o_b231_4 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (9, 63), (10, 55), (11, 61), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1363) [0xF3, 0x0F, 0x10, 0x5C, 0x24, 0x40] (o_b231_5 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (9, 63), (10, 55), (11, 61), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 59), (26, 65), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1364) [0xF3, 0x0F, 0x5E, 0xD0] (o_b231_6 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (9, 63), (10, 55), (11, 61), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 68), (26, 65), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1365) [0xE9, 0x6B, 0xEB, 0xFF, 0xFF] 1 (t_b231 π))))))))

theorem instrs_b231_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b231 place_forward) :=
  .cons (instr_b231_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b231_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b231_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b231_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b231_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b231_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b231_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b231 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b231 : ∀ x ∈ codeRange (place_forward.blockAddr code 231) (instrs_b231 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x319d 43 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b231 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 231 (b231 place_forward) (instrs_b231 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b231_lockstep cm _, fun x hx => hcode x (code_b231 x hx)⟩

noncomputable def instrs_b232 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 232)) (π.pc code 1366) [0x48, 0x05, 0xB0, 0x00, 0x00, 0x00] (o_b232_0 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1367) [0x48, 0x89, 0x44, 0x24, 0x70] (o_b232_1 π)
    (.last rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1368) [0xE9, 0xAB, 0xFD, 0xFF, 0xFF] 1 (t_b232 π)))

theorem instrs_b232_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) blockCode (instrs_b232 place_forward) :=
  .cons (instr_b232_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b232_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b232 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b232 : ∀ x ∈ codeRange (place_forward.blockAddr code 232) (instrs_b232 place_forward).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x31c8 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b232 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_forward ctx (ir place_forward) 232 (b232 place_forward) (instrs_b232 place_forward) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b232_lockstep cm _, fun x hx => hcode x (code_b232 x hx)⟩

noncomputable def instrs_from232 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  [instrs_b232 place_forward]

theorem blocks_from232 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 232 instrs_from232 :=
  .cons (by kernel_rfl) (block_b232 cm hcode) (.nil (blocks_past place_forward))

noncomputable def instrs_from231 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b231 place_forward :: instrs_from232

theorem blocks_from231 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 231 instrs_from231 :=
  .cons (by kernel_rfl) (block_b231 cm hcode) (blocks_from232 cm hcode)

noncomputable def instrs_from230 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b230 place_forward :: instrs_from231

theorem blocks_from230 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 230 instrs_from230 :=
  .cons (by kernel_rfl) (block_b230 cm hcode) (blocks_from231 cm hcode)

noncomputable def instrs_from229 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b229 place_forward :: instrs_from230

theorem blocks_from229 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 229 instrs_from229 :=
  .cons (by kernel_rfl) (block_b229 cm hcode) (blocks_from230 cm hcode)

noncomputable def instrs_from228 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b228 place_forward :: instrs_from229

theorem blocks_from228 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 228 instrs_from228 :=
  .cons (by kernel_rfl) (block_b228 cm hcode) (blocks_from229 cm hcode)

noncomputable def instrs_from227 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b227 place_forward :: instrs_from228

theorem blocks_from227 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 227 instrs_from227 :=
  .cons (by kernel_rfl) (block_b227 cm hcode) (blocks_from228 cm hcode)

noncomputable def instrs_from226 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b226 place_forward :: instrs_from227

theorem blocks_from226 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 226 instrs_from226 :=
  .cons (by kernel_rfl) (block_b226 cm hcode) (blocks_from227 cm hcode)

noncomputable def instrs_from225 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b225 place_forward :: instrs_from226

theorem blocks_from225 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 225 instrs_from225 :=
  .cons (by kernel_rfl) (block_b225 cm hcode) (blocks_from226 cm hcode)

noncomputable def instrs_from224 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b224 place_forward :: instrs_from225

theorem blocks_from224 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 224 instrs_from224 :=
  .cons (by kernel_rfl) (block_b224 cm hcode) (blocks_from225 cm hcode)

noncomputable def instrs_from223 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b223 place_forward :: instrs_from224

theorem blocks_from223 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 223 instrs_from223 :=
  .cons (by kernel_rfl) (block_b223 cm hcode) (blocks_from224 cm hcode)

noncomputable def instrs_from222 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b222 place_forward :: instrs_from223

theorem blocks_from222 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 222 instrs_from222 :=
  .cons (by kernel_rfl) (block_b222 cm hcode) (blocks_from223 cm hcode)

noncomputable def instrs_from221 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b221 place_forward :: instrs_from222

theorem blocks_from221 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 221 instrs_from221 :=
  .cons (by kernel_rfl) (block_b221 cm hcode) (blocks_from222 cm hcode)

noncomputable def instrs_from220 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b220 place_forward :: instrs_from221

theorem blocks_from220 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 220 instrs_from220 :=
  .cons (by kernel_rfl) (block_b220 cm hcode) (blocks_from221 cm hcode)

noncomputable def instrs_from219 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b219 place_forward :: instrs_from220

theorem blocks_from219 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 219 instrs_from219 :=
  .cons (by kernel_rfl) (block_b219 cm hcode) (blocks_from220 cm hcode)

noncomputable def instrs_from218 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b218 place_forward :: instrs_from219

theorem blocks_from218 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 218 instrs_from218 :=
  .cons (by kernel_rfl) (block_b218 cm hcode) (blocks_from219 cm hcode)

noncomputable def instrs_from217 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b217 place_forward :: instrs_from218

theorem blocks_from217 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 217 instrs_from217 :=
  .cons (by kernel_rfl) (block_b217 cm hcode) (blocks_from218 cm hcode)

noncomputable def instrs_from216 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b216 place_forward :: instrs_from217

theorem blocks_from216 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 216 instrs_from216 :=
  .cons (by kernel_rfl) (block_b216 cm hcode) (blocks_from217 cm hcode)

noncomputable def instrs_from215 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b215 place_forward :: instrs_from216

theorem blocks_from215 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 215 instrs_from215 :=
  .cons (by kernel_rfl) (block_b215 cm hcode) (blocks_from216 cm hcode)

noncomputable def instrs_from214 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b214 place_forward :: instrs_from215

theorem blocks_from214 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 214 instrs_from214 :=
  .cons (by kernel_rfl) (block_b214 cm hcode) (blocks_from215 cm hcode)

noncomputable def instrs_from213 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b213 place_forward :: instrs_from214

theorem blocks_from213 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 213 instrs_from213 :=
  .cons (by kernel_rfl) (block_b213 cm hcode) (blocks_from214 cm hcode)

noncomputable def instrs_from212 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b212 place_forward :: instrs_from213

theorem blocks_from212 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 212 instrs_from212 :=
  .cons (by kernel_rfl) (block_b212 cm hcode) (blocks_from213 cm hcode)

noncomputable def instrs_from211 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b211 place_forward :: instrs_from212

theorem blocks_from211 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 211 instrs_from211 :=
  .cons (by kernel_rfl) (block_b211 cm hcode) (blocks_from212 cm hcode)

noncomputable def instrs_from210 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b210 place_forward :: instrs_from211

theorem blocks_from210 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 210 instrs_from210 :=
  .cons (by kernel_rfl) (block_b210 cm hcode) (blocks_from211 cm hcode)

noncomputable def instrs_from209 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b209 place_forward :: instrs_from210

theorem blocks_from209 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 209 instrs_from209 :=
  .cons (by kernel_rfl) (block_b209 cm hcode) (blocks_from210 cm hcode)

noncomputable def instrs_from208 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b208 place_forward :: instrs_from209

theorem blocks_from208 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 208 instrs_from208 :=
  .cons (by kernel_rfl) (block_b208 cm hcode) (blocks_from209 cm hcode)

noncomputable def instrs_from207 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b207 place_forward :: instrs_from208

theorem blocks_from207 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 207 instrs_from207 :=
  .cons (by kernel_rfl) (block_b207 cm hcode) (blocks_from208 cm hcode)

noncomputable def instrs_from206 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b206 place_forward :: instrs_from207

theorem blocks_from206 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 206 instrs_from206 :=
  .cons (by kernel_rfl) (block_b206 cm hcode) (blocks_from207 cm hcode)

noncomputable def instrs_from205 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b205 place_forward :: instrs_from206

theorem blocks_from205 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 205 instrs_from205 :=
  .cons (by kernel_rfl) (block_b205 cm hcode) (blocks_from206 cm hcode)

noncomputable def instrs_from204 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b204 place_forward :: instrs_from205

theorem blocks_from204 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 204 instrs_from204 :=
  .cons (by kernel_rfl) (block_b204 cm hcode) (blocks_from205 cm hcode)

noncomputable def instrs_from203 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b203 place_forward :: instrs_from204

theorem blocks_from203 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 203 instrs_from203 :=
  .cons (by kernel_rfl) (block_b203 cm hcode) (blocks_from204 cm hcode)

noncomputable def instrs_from202 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b202 place_forward :: instrs_from203

theorem blocks_from202 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 202 instrs_from202 :=
  .cons (by kernel_rfl) (block_b202 cm hcode) (blocks_from203 cm hcode)

noncomputable def instrs_from201 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b201 place_forward :: instrs_from202

theorem blocks_from201 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 201 instrs_from201 :=
  .cons (by kernel_rfl) (block_b201 cm hcode) (blocks_from202 cm hcode)

noncomputable def instrs_from200 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b200 place_forward :: instrs_from201

theorem blocks_from200 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 200 instrs_from200 :=
  .cons (by kernel_rfl) (block_b200 cm hcode) (blocks_from201 cm hcode)

noncomputable def instrs_from199 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b199 place_forward :: instrs_from200

theorem blocks_from199 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 199 instrs_from199 :=
  .cons (by kernel_rfl) (block_b199 cm hcode) (blocks_from200 cm hcode)

noncomputable def instrs_from198 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b198 place_forward :: instrs_from199

theorem blocks_from198 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 198 instrs_from198 :=
  .cons (by kernel_rfl) (block_b198 cm hcode) (blocks_from199 cm hcode)

noncomputable def instrs_from197 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b197 place_forward :: instrs_from198

theorem blocks_from197 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 197 instrs_from197 :=
  .cons (by kernel_rfl) (block_b197 cm hcode) (blocks_from198 cm hcode)

noncomputable def instrs_from196 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b196 place_forward :: instrs_from197

theorem blocks_from196 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 196 instrs_from196 :=
  .cons (by kernel_rfl) (block_b196 cm hcode) (blocks_from197 cm hcode)

noncomputable def instrs_from195 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b195 place_forward :: instrs_from196

theorem blocks_from195 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 195 instrs_from195 :=
  .cons (by kernel_rfl) (block_b195 cm hcode) (blocks_from196 cm hcode)

noncomputable def instrs_from194 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b194 place_forward :: instrs_from195

theorem blocks_from194 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 194 instrs_from194 :=
  .cons (by kernel_rfl) (block_b194 cm hcode) (blocks_from195 cm hcode)

noncomputable def instrs_from193 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b193 place_forward :: instrs_from194

theorem blocks_from193 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 193 instrs_from193 :=
  .cons (by kernel_rfl) (block_b193 cm hcode) (blocks_from194 cm hcode)

noncomputable def instrs_from192 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b192 place_forward :: instrs_from193

theorem blocks_from192 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 192 instrs_from192 :=
  .cons (by kernel_rfl) (block_b192 cm hcode) (blocks_from193 cm hcode)

noncomputable def instrs_from191 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b191 place_forward :: instrs_from192

theorem blocks_from191 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 191 instrs_from191 :=
  .cons (by kernel_rfl) (block_b191 cm hcode) (blocks_from192 cm hcode)

noncomputable def instrs_from190 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b190 place_forward :: instrs_from191

theorem blocks_from190 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 190 instrs_from190 :=
  .cons (by kernel_rfl) (block_b190 cm hcode) (blocks_from191 cm hcode)

noncomputable def instrs_from189 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b189 place_forward :: instrs_from190

theorem blocks_from189 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 189 instrs_from189 :=
  .cons (by kernel_rfl) (block_b189 cm hcode) (blocks_from190 cm hcode)

noncomputable def instrs_from188 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b188 place_forward :: instrs_from189

theorem blocks_from188 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 188 instrs_from188 :=
  .cons (by kernel_rfl) (block_b188 cm hcode) (blocks_from189 cm hcode)

noncomputable def instrs_from187 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b187 place_forward :: instrs_from188

theorem blocks_from187 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 187 instrs_from187 :=
  .cons (by kernel_rfl) (block_b187 cm hcode) (blocks_from188 cm hcode)

noncomputable def instrs_from186 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b186 place_forward :: instrs_from187

theorem blocks_from186 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 186 instrs_from186 :=
  .cons (by kernel_rfl) (block_b186 cm hcode) (blocks_from187 cm hcode)

noncomputable def instrs_from185 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b185 place_forward :: instrs_from186

theorem blocks_from185 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 185 instrs_from185 :=
  .cons (by kernel_rfl) (block_b185 cm hcode) (blocks_from186 cm hcode)

noncomputable def instrs_from184 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b184 place_forward :: instrs_from185

theorem blocks_from184 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 184 instrs_from184 :=
  .cons (by kernel_rfl) (block_b184 cm hcode) (blocks_from185 cm hcode)

noncomputable def instrs_from183 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b183 place_forward :: instrs_from184

theorem blocks_from183 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 183 instrs_from183 :=
  .cons (by kernel_rfl) (block_b183 cm hcode) (blocks_from184 cm hcode)

noncomputable def instrs_from182 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b182 place_forward :: instrs_from183

theorem blocks_from182 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 182 instrs_from182 :=
  .cons (by kernel_rfl) (block_b182 cm hcode) (blocks_from183 cm hcode)

noncomputable def instrs_from181 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b181 place_forward :: instrs_from182

theorem blocks_from181 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 181 instrs_from181 :=
  .cons (by kernel_rfl) (block_b181 cm hcode) (blocks_from182 cm hcode)

noncomputable def instrs_from180 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b180 place_forward :: instrs_from181

theorem blocks_from180 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 180 instrs_from180 :=
  .cons (by kernel_rfl) (block_b180 cm hcode) (blocks_from181 cm hcode)

noncomputable def instrs_from179 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b179 place_forward :: instrs_from180

theorem blocks_from179 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 179 instrs_from179 :=
  .cons (by kernel_rfl) (block_b179 cm hcode) (blocks_from180 cm hcode)

noncomputable def instrs_from178 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b178 place_forward :: instrs_from179

theorem blocks_from178 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 178 instrs_from178 :=
  .cons (by kernel_rfl) (block_b178 cm hcode) (blocks_from179 cm hcode)

noncomputable def instrs_from177 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b177 place_forward :: instrs_from178

theorem blocks_from177 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 177 instrs_from177 :=
  .cons (by kernel_rfl) (block_b177 cm hcode) (blocks_from178 cm hcode)

noncomputable def instrs_from176 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b176 place_forward :: instrs_from177

theorem blocks_from176 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 176 instrs_from176 :=
  .cons (by kernel_rfl) (block_b176 cm hcode) (blocks_from177 cm hcode)

noncomputable def instrs_from175 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b175 place_forward :: instrs_from176

theorem blocks_from175 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 175 instrs_from175 :=
  .cons (by kernel_rfl) (block_b175 cm hcode) (blocks_from176 cm hcode)

noncomputable def instrs_from174 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b174 place_forward :: instrs_from175

theorem blocks_from174 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 174 instrs_from174 :=
  .cons (by kernel_rfl) (block_b174 cm hcode) (blocks_from175 cm hcode)

noncomputable def instrs_from173 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b173 place_forward :: instrs_from174

theorem blocks_from173 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 173 instrs_from173 :=
  .cons (by kernel_rfl) (block_b173 cm hcode) (blocks_from174 cm hcode)

noncomputable def instrs_from172 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b172 place_forward :: instrs_from173

theorem blocks_from172 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 172 instrs_from172 :=
  .cons (by kernel_rfl) (block_b172 cm hcode) (blocks_from173 cm hcode)

noncomputable def instrs_from171 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b171 place_forward :: instrs_from172

theorem blocks_from171 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 171 instrs_from171 :=
  .cons (by kernel_rfl) (block_b171 cm hcode) (blocks_from172 cm hcode)

noncomputable def instrs_from170 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b170 place_forward :: instrs_from171

theorem blocks_from170 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 170 instrs_from170 :=
  .cons (by kernel_rfl) (block_b170 cm hcode) (blocks_from171 cm hcode)

noncomputable def instrs_from169 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b169 place_forward :: instrs_from170

theorem blocks_from169 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 169 instrs_from169 :=
  .cons (by kernel_rfl) (block_b169 cm hcode) (blocks_from170 cm hcode)

noncomputable def instrs_from168 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b168 place_forward :: instrs_from169

theorem blocks_from168 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 168 instrs_from168 :=
  .cons (by kernel_rfl) (block_b168 cm hcode) (blocks_from169 cm hcode)

noncomputable def instrs_from167 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b167 place_forward :: instrs_from168

theorem blocks_from167 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 167 instrs_from167 :=
  .cons (by kernel_rfl) (block_b167 cm hcode) (blocks_from168 cm hcode)

noncomputable def instrs_from166 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b166 place_forward :: instrs_from167

theorem blocks_from166 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 166 instrs_from166 :=
  .cons (by kernel_rfl) (block_b166 cm hcode) (blocks_from167 cm hcode)

noncomputable def instrs_from165 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b165 place_forward :: instrs_from166

theorem blocks_from165 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 165 instrs_from165 :=
  .cons (by kernel_rfl) (block_b165 cm hcode) (blocks_from166 cm hcode)

noncomputable def instrs_from164 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b164 place_forward :: instrs_from165

theorem blocks_from164 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 164 instrs_from164 :=
  .cons (by kernel_rfl) (block_b164 cm hcode) (blocks_from165 cm hcode)

noncomputable def instrs_from163 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b163 place_forward :: instrs_from164

theorem blocks_from163 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 163 instrs_from163 :=
  .cons (by kernel_rfl) (block_b163 cm hcode) (blocks_from164 cm hcode)

noncomputable def instrs_from162 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b162 place_forward :: instrs_from163

theorem blocks_from162 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 162 instrs_from162 :=
  .cons (by kernel_rfl) (block_b162 cm hcode) (blocks_from163 cm hcode)

noncomputable def instrs_from161 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b161 place_forward :: instrs_from162

theorem blocks_from161 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 161 instrs_from161 :=
  .cons (by kernel_rfl) (block_b161 cm hcode) (blocks_from162 cm hcode)

noncomputable def instrs_from160 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b160 place_forward :: instrs_from161

theorem blocks_from160 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 160 instrs_from160 :=
  .cons (by kernel_rfl) (block_b160 cm hcode) (blocks_from161 cm hcode)

noncomputable def instrs_from159 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b159 place_forward :: instrs_from160

theorem blocks_from159 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 159 instrs_from159 :=
  .cons (by kernel_rfl) (block_b159 cm hcode) (blocks_from160 cm hcode)

noncomputable def instrs_from158 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b158 place_forward :: instrs_from159

theorem blocks_from158 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 158 instrs_from158 :=
  .cons (by kernel_rfl) (block_b158 cm hcode) (blocks_from159 cm hcode)

noncomputable def instrs_from157 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b157 place_forward :: instrs_from158

theorem blocks_from157 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 157 instrs_from157 :=
  .cons (by kernel_rfl) (block_b157 cm hcode) (blocks_from158 cm hcode)

noncomputable def instrs_from156 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b156 place_forward :: instrs_from157

theorem blocks_from156 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 156 instrs_from156 :=
  .cons (by kernel_rfl) (block_b156 cm hcode) (blocks_from157 cm hcode)

noncomputable def instrs_from155 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b155 place_forward :: instrs_from156

theorem blocks_from155 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 155 instrs_from155 :=
  .cons (by kernel_rfl) (block_b155 cm hcode) (blocks_from156 cm hcode)

noncomputable def instrs_from154 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b154 place_forward :: instrs_from155

theorem blocks_from154 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 154 instrs_from154 :=
  .cons (by kernel_rfl) (block_b154 cm hcode) (blocks_from155 cm hcode)

noncomputable def instrs_from153 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b153 place_forward :: instrs_from154

theorem blocks_from153 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 153 instrs_from153 :=
  .cons (by kernel_rfl) (block_b153 cm hcode) (blocks_from154 cm hcode)

noncomputable def instrs_from152 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b152 place_forward :: instrs_from153

theorem blocks_from152 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 152 instrs_from152 :=
  .cons (by kernel_rfl) (block_b152 cm hcode) (blocks_from153 cm hcode)

noncomputable def instrs_from151 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b151 place_forward :: instrs_from152

theorem blocks_from151 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 151 instrs_from151 :=
  .cons (by kernel_rfl) (block_b151 cm hcode) (blocks_from152 cm hcode)

noncomputable def instrs_from150 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b150 place_forward :: instrs_from151

theorem blocks_from150 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 150 instrs_from150 :=
  .cons (by kernel_rfl) (block_b150 cm hcode) (blocks_from151 cm hcode)

noncomputable def instrs_from149 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b149 place_forward :: instrs_from150

theorem blocks_from149 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 149 instrs_from149 :=
  .cons (by kernel_rfl) (block_b149 cm hcode) (blocks_from150 cm hcode)

noncomputable def instrs_from148 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b148 place_forward :: instrs_from149

theorem blocks_from148 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 148 instrs_from148 :=
  .cons (by kernel_rfl) (block_b148 cm hcode) (blocks_from149 cm hcode)

noncomputable def instrs_from147 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b147 place_forward :: instrs_from148

theorem blocks_from147 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 147 instrs_from147 :=
  .cons (by kernel_rfl) (block_b147 cm hcode) (blocks_from148 cm hcode)

noncomputable def instrs_from146 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b146 place_forward :: instrs_from147

theorem blocks_from146 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 146 instrs_from146 :=
  .cons (by kernel_rfl) (block_b146 cm hcode) (blocks_from147 cm hcode)

noncomputable def instrs_from145 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b145 place_forward :: instrs_from146

theorem blocks_from145 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 145 instrs_from145 :=
  .cons (by kernel_rfl) (block_b145 cm hcode) (blocks_from146 cm hcode)

noncomputable def instrs_from144 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b144 place_forward :: instrs_from145

theorem blocks_from144 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 144 instrs_from144 :=
  .cons (by kernel_rfl) (block_b144 cm hcode) (blocks_from145 cm hcode)

noncomputable def instrs_from143 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b143 place_forward :: instrs_from144

theorem blocks_from143 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 143 instrs_from143 :=
  .cons (by kernel_rfl) (block_b143 cm hcode) (blocks_from144 cm hcode)

noncomputable def instrs_from142 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b142 place_forward :: instrs_from143

theorem blocks_from142 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 142 instrs_from142 :=
  .cons (by kernel_rfl) (block_b142 cm hcode) (blocks_from143 cm hcode)

noncomputable def instrs_from141 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b141 place_forward :: instrs_from142

theorem blocks_from141 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 141 instrs_from141 :=
  .cons (by kernel_rfl) (block_b141 cm hcode) (blocks_from142 cm hcode)

noncomputable def instrs_from140 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b140 place_forward :: instrs_from141

theorem blocks_from140 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 140 instrs_from140 :=
  .cons (by kernel_rfl) (block_b140 cm hcode) (blocks_from141 cm hcode)

noncomputable def instrs_from139 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b139 place_forward :: instrs_from140

theorem blocks_from139 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 139 instrs_from139 :=
  .cons (by kernel_rfl) (block_b139 cm hcode) (blocks_from140 cm hcode)

noncomputable def instrs_from138 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b138 place_forward :: instrs_from139

theorem blocks_from138 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 138 instrs_from138 :=
  .cons (by kernel_rfl) (block_b138 cm hcode) (blocks_from139 cm hcode)

noncomputable def instrs_from137 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b137 place_forward :: instrs_from138

theorem blocks_from137 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 137 instrs_from137 :=
  .cons (by kernel_rfl) (block_b137 cm hcode) (blocks_from138 cm hcode)

noncomputable def instrs_from136 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b136 place_forward :: instrs_from137

theorem blocks_from136 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 136 instrs_from136 :=
  .cons (by kernel_rfl) (block_b136 cm hcode) (blocks_from137 cm hcode)

noncomputable def instrs_from135 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b135 place_forward :: instrs_from136

theorem blocks_from135 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 135 instrs_from135 :=
  .cons (by kernel_rfl) (block_b135 cm hcode) (blocks_from136 cm hcode)

noncomputable def instrs_from134 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b134 place_forward :: instrs_from135

theorem blocks_from134 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 134 instrs_from134 :=
  .cons (by kernel_rfl) (block_b134 cm hcode) (blocks_from135 cm hcode)

noncomputable def instrs_from133 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b133 place_forward :: instrs_from134

theorem blocks_from133 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 133 instrs_from133 :=
  .cons (by kernel_rfl) (block_b133 cm hcode) (blocks_from134 cm hcode)

noncomputable def instrs_from132 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b132 place_forward :: instrs_from133

theorem blocks_from132 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 132 instrs_from132 :=
  .cons (by kernel_rfl) (block_b132 cm hcode) (blocks_from133 cm hcode)

noncomputable def instrs_from131 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b131 place_forward :: instrs_from132

theorem blocks_from131 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 131 instrs_from131 :=
  .cons (by kernel_rfl) (block_b131 cm hcode) (blocks_from132 cm hcode)

noncomputable def instrs_from130 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b130 place_forward :: instrs_from131

theorem blocks_from130 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 130 instrs_from130 :=
  .cons (by kernel_rfl) (block_b130 cm hcode) (blocks_from131 cm hcode)

noncomputable def instrs_from129 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b129 place_forward :: instrs_from130

theorem blocks_from129 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 129 instrs_from129 :=
  .cons (by kernel_rfl) (block_b129 cm hcode) (blocks_from130 cm hcode)

noncomputable def instrs_from128 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b128 place_forward :: instrs_from129

theorem blocks_from128 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 128 instrs_from128 :=
  .cons (by kernel_rfl) (block_b128 cm hcode) (blocks_from129 cm hcode)

noncomputable def instrs_from127 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b127 place_forward :: instrs_from128

theorem blocks_from127 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 127 instrs_from127 :=
  .cons (by kernel_rfl) (block_b127 cm hcode) (blocks_from128 cm hcode)

noncomputable def instrs_from126 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b126 place_forward :: instrs_from127

theorem blocks_from126 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 126 instrs_from126 :=
  .cons (by kernel_rfl) (block_b126 cm hcode) (blocks_from127 cm hcode)

noncomputable def instrs_from125 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b125 place_forward :: instrs_from126

theorem blocks_from125 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 125 instrs_from125 :=
  .cons (by kernel_rfl) (block_b125 cm hcode) (blocks_from126 cm hcode)

noncomputable def instrs_from124 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b124 place_forward :: instrs_from125

theorem blocks_from124 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 124 instrs_from124 :=
  .cons (by kernel_rfl) (block_b124 cm hcode) (blocks_from125 cm hcode)

noncomputable def instrs_from123 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b123 place_forward :: instrs_from124

theorem blocks_from123 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 123 instrs_from123 :=
  .cons (by kernel_rfl) (block_b123 cm hcode) (blocks_from124 cm hcode)

noncomputable def instrs_from122 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b122 place_forward :: instrs_from123

theorem blocks_from122 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 122 instrs_from122 :=
  .cons (by kernel_rfl) (block_b122 cm hcode) (blocks_from123 cm hcode)

noncomputable def instrs_from121 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b121 place_forward :: instrs_from122

theorem blocks_from121 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 121 instrs_from121 :=
  .cons (by kernel_rfl) (block_b121 cm hcode) (blocks_from122 cm hcode)

noncomputable def instrs_from120 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b120 place_forward :: instrs_from121

theorem blocks_from120 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 120 instrs_from120 :=
  .cons (by kernel_rfl) (block_b120 cm hcode) (blocks_from121 cm hcode)

noncomputable def instrs_from119 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b119 place_forward :: instrs_from120

theorem blocks_from119 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 119 instrs_from119 :=
  .cons (by kernel_rfl) (block_b119 cm hcode) (blocks_from120 cm hcode)

noncomputable def instrs_from118 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b118 place_forward :: instrs_from119

theorem blocks_from118 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 118 instrs_from118 :=
  .cons (by kernel_rfl) (block_b118 cm hcode) (blocks_from119 cm hcode)

noncomputable def instrs_from117 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b117 place_forward :: instrs_from118

theorem blocks_from117 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 117 instrs_from117 :=
  .cons (by kernel_rfl) (block_b117 cm hcode) (blocks_from118 cm hcode)

noncomputable def instrs_from116 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b116 place_forward :: instrs_from117

theorem blocks_from116 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 116 instrs_from116 :=
  .cons (by kernel_rfl) (block_b116 cm hcode) (blocks_from117 cm hcode)

noncomputable def instrs_from115 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b115 place_forward :: instrs_from116

theorem blocks_from115 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 115 instrs_from115 :=
  .cons (by kernel_rfl) (block_b115 cm hcode) (blocks_from116 cm hcode)

noncomputable def instrs_from114 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b114 place_forward :: instrs_from115

theorem blocks_from114 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 114 instrs_from114 :=
  .cons (by kernel_rfl) (block_b114 cm hcode) (blocks_from115 cm hcode)

noncomputable def instrs_from113 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b113 place_forward :: instrs_from114

theorem blocks_from113 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 113 instrs_from113 :=
  .cons (by kernel_rfl) (block_b113 cm hcode) (blocks_from114 cm hcode)

noncomputable def instrs_from112 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b112 place_forward :: instrs_from113

theorem blocks_from112 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 112 instrs_from112 :=
  .cons (by kernel_rfl) (block_b112 cm hcode) (blocks_from113 cm hcode)

noncomputable def instrs_from111 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b111 place_forward :: instrs_from112

theorem blocks_from111 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 111 instrs_from111 :=
  .cons (by kernel_rfl) (block_b111 cm hcode) (blocks_from112 cm hcode)

noncomputable def instrs_from110 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b110 place_forward :: instrs_from111

theorem blocks_from110 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 110 instrs_from110 :=
  .cons (by kernel_rfl) (block_b110 cm hcode) (blocks_from111 cm hcode)

noncomputable def instrs_from109 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b109 place_forward :: instrs_from110

theorem blocks_from109 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 109 instrs_from109 :=
  .cons (by kernel_rfl) (block_b109 cm hcode) (blocks_from110 cm hcode)

noncomputable def instrs_from108 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b108 place_forward :: instrs_from109

theorem blocks_from108 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 108 instrs_from108 :=
  .cons (by kernel_rfl) (block_b108 cm hcode) (blocks_from109 cm hcode)

noncomputable def instrs_from107 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b107 place_forward :: instrs_from108

theorem blocks_from107 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 107 instrs_from107 :=
  .cons (by kernel_rfl) (block_b107 cm hcode) (blocks_from108 cm hcode)

noncomputable def instrs_from106 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b106 place_forward :: instrs_from107

theorem blocks_from106 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 106 instrs_from106 :=
  .cons (by kernel_rfl) (block_b106 cm hcode) (blocks_from107 cm hcode)

noncomputable def instrs_from105 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b105 place_forward :: instrs_from106

theorem blocks_from105 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 105 instrs_from105 :=
  .cons (by kernel_rfl) (block_b105 cm hcode) (blocks_from106 cm hcode)

noncomputable def instrs_from104 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b104 place_forward :: instrs_from105

theorem blocks_from104 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 104 instrs_from104 :=
  .cons (by kernel_rfl) (block_b104 cm hcode) (blocks_from105 cm hcode)

noncomputable def instrs_from103 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b103 place_forward :: instrs_from104

theorem blocks_from103 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 103 instrs_from103 :=
  .cons (by kernel_rfl) (block_b103 cm hcode) (blocks_from104 cm hcode)

noncomputable def instrs_from102 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b102 place_forward :: instrs_from103

theorem blocks_from102 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 102 instrs_from102 :=
  .cons (by kernel_rfl) (block_b102 cm hcode) (blocks_from103 cm hcode)

noncomputable def instrs_from101 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b101 place_forward :: instrs_from102

theorem blocks_from101 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 101 instrs_from101 :=
  .cons (by kernel_rfl) (block_b101 cm hcode) (blocks_from102 cm hcode)

noncomputable def instrs_from100 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b100 place_forward :: instrs_from101

theorem blocks_from100 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 100 instrs_from100 :=
  .cons (by kernel_rfl) (block_b100 cm hcode) (blocks_from101 cm hcode)

noncomputable def instrs_from99 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b99 place_forward :: instrs_from100

theorem blocks_from99 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 99 instrs_from99 :=
  .cons (by kernel_rfl) (block_b99 cm hcode) (blocks_from100 cm hcode)

noncomputable def instrs_from98 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b98 place_forward :: instrs_from99

theorem blocks_from98 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 98 instrs_from98 :=
  .cons (by kernel_rfl) (block_b98 cm hcode) (blocks_from99 cm hcode)

noncomputable def instrs_from97 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b97 place_forward :: instrs_from98

theorem blocks_from97 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 97 instrs_from97 :=
  .cons (by kernel_rfl) (block_b97 cm hcode) (blocks_from98 cm hcode)

noncomputable def instrs_from96 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b96 place_forward :: instrs_from97

theorem blocks_from96 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 96 instrs_from96 :=
  .cons (by kernel_rfl) (block_b96 cm hcode) (blocks_from97 cm hcode)

noncomputable def instrs_from95 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b95 place_forward :: instrs_from96

theorem blocks_from95 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 95 instrs_from95 :=
  .cons (by kernel_rfl) (block_b95 cm hcode) (blocks_from96 cm hcode)

noncomputable def instrs_from94 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b94 place_forward :: instrs_from95

theorem blocks_from94 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 94 instrs_from94 :=
  .cons (by kernel_rfl) (block_b94 cm hcode) (blocks_from95 cm hcode)

noncomputable def instrs_from93 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b93 place_forward :: instrs_from94

theorem blocks_from93 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 93 instrs_from93 :=
  .cons (by kernel_rfl) (block_b93 cm hcode) (blocks_from94 cm hcode)

noncomputable def instrs_from92 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b92 place_forward :: instrs_from93

theorem blocks_from92 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 92 instrs_from92 :=
  .cons (by kernel_rfl) (block_b92 cm hcode) (blocks_from93 cm hcode)

noncomputable def instrs_from91 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b91 place_forward :: instrs_from92

theorem blocks_from91 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 91 instrs_from91 :=
  .cons (by kernel_rfl) (block_b91 cm hcode) (blocks_from92 cm hcode)

noncomputable def instrs_from90 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b90 place_forward :: instrs_from91

theorem blocks_from90 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 90 instrs_from90 :=
  .cons (by kernel_rfl) (block_b90 cm hcode) (blocks_from91 cm hcode)

noncomputable def instrs_from89 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b89 place_forward :: instrs_from90

theorem blocks_from89 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 89 instrs_from89 :=
  .cons (by kernel_rfl) (block_b89 cm hcode) (blocks_from90 cm hcode)

noncomputable def instrs_from88 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b88 place_forward :: instrs_from89

theorem blocks_from88 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 88 instrs_from88 :=
  .cons (by kernel_rfl) (block_b88 cm hcode) (blocks_from89 cm hcode)

noncomputable def instrs_from87 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b87 place_forward :: instrs_from88

theorem blocks_from87 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 87 instrs_from87 :=
  .cons (by kernel_rfl) (block_b87 cm hcode) (blocks_from88 cm hcode)

noncomputable def instrs_from86 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b86 place_forward :: instrs_from87

theorem blocks_from86 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 86 instrs_from86 :=
  .cons (by kernel_rfl) (block_b86 cm hcode) (blocks_from87 cm hcode)

noncomputable def instrs_from85 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b85 place_forward :: instrs_from86

theorem blocks_from85 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 85 instrs_from85 :=
  .cons (by kernel_rfl) (block_b85 cm hcode) (blocks_from86 cm hcode)

noncomputable def instrs_from84 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b84 place_forward :: instrs_from85

theorem blocks_from84 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 84 instrs_from84 :=
  .cons (by kernel_rfl) (block_b84 cm hcode) (blocks_from85 cm hcode)

noncomputable def instrs_from83 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b83 place_forward :: instrs_from84

theorem blocks_from83 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 83 instrs_from83 :=
  .cons (by kernel_rfl) (block_b83 cm hcode) (blocks_from84 cm hcode)

noncomputable def instrs_from82 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b82 place_forward :: instrs_from83

theorem blocks_from82 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 82 instrs_from82 :=
  .cons (by kernel_rfl) (block_b82 cm hcode) (blocks_from83 cm hcode)

noncomputable def instrs_from81 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b81 place_forward :: instrs_from82

theorem blocks_from81 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 81 instrs_from81 :=
  .cons (by kernel_rfl) (block_b81 cm hcode) (blocks_from82 cm hcode)

noncomputable def instrs_from80 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b80 place_forward :: instrs_from81

theorem blocks_from80 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 80 instrs_from80 :=
  .cons (by kernel_rfl) (block_b80 cm hcode) (blocks_from81 cm hcode)

noncomputable def instrs_from79 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b79 place_forward :: instrs_from80

theorem blocks_from79 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 79 instrs_from79 :=
  .cons (by kernel_rfl) (block_b79 cm hcode) (blocks_from80 cm hcode)

noncomputable def instrs_from78 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b78 place_forward :: instrs_from79

theorem blocks_from78 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 78 instrs_from78 :=
  .cons (by kernel_rfl) (block_b78 cm hcode) (blocks_from79 cm hcode)

noncomputable def instrs_from77 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b77 place_forward :: instrs_from78

theorem blocks_from77 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 77 instrs_from77 :=
  .cons (by kernel_rfl) (block_b77 cm hcode) (blocks_from78 cm hcode)

noncomputable def instrs_from76 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b76 place_forward :: instrs_from77

theorem blocks_from76 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 76 instrs_from76 :=
  .cons (by kernel_rfl) (block_b76 cm hcode) (blocks_from77 cm hcode)

noncomputable def instrs_from75 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b75 place_forward :: instrs_from76

theorem blocks_from75 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 75 instrs_from75 :=
  .cons (by kernel_rfl) (block_b75 cm hcode) (blocks_from76 cm hcode)

noncomputable def instrs_from74 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b74 place_forward :: instrs_from75

theorem blocks_from74 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 74 instrs_from74 :=
  .cons (by kernel_rfl) (block_b74 cm hcode) (blocks_from75 cm hcode)

noncomputable def instrs_from73 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b73 place_forward :: instrs_from74

theorem blocks_from73 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 73 instrs_from73 :=
  .cons (by kernel_rfl) (block_b73 cm hcode) (blocks_from74 cm hcode)

noncomputable def instrs_from72 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b72 place_forward :: instrs_from73

theorem blocks_from72 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 72 instrs_from72 :=
  .cons (by kernel_rfl) (block_b72 cm hcode) (blocks_from73 cm hcode)

noncomputable def instrs_from71 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b71 place_forward :: instrs_from72

theorem blocks_from71 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 71 instrs_from71 :=
  .cons (by kernel_rfl) (block_b71 cm hcode) (blocks_from72 cm hcode)

noncomputable def instrs_from70 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b70 place_forward :: instrs_from71

theorem blocks_from70 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 70 instrs_from70 :=
  .cons (by kernel_rfl) (block_b70 cm hcode) (blocks_from71 cm hcode)

noncomputable def instrs_from69 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b69 place_forward :: instrs_from70

theorem blocks_from69 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 69 instrs_from69 :=
  .cons (by kernel_rfl) (block_b69 cm hcode) (blocks_from70 cm hcode)

noncomputable def instrs_from68 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b68 place_forward :: instrs_from69

theorem blocks_from68 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 68 instrs_from68 :=
  .cons (by kernel_rfl) (block_b68 cm hcode) (blocks_from69 cm hcode)

noncomputable def instrs_from67 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b67 place_forward :: instrs_from68

theorem blocks_from67 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 67 instrs_from67 :=
  .cons (by kernel_rfl) (block_b67 cm hcode) (blocks_from68 cm hcode)

noncomputable def instrs_from66 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b66 place_forward :: instrs_from67

theorem blocks_from66 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 66 instrs_from66 :=
  .cons (by kernel_rfl) (block_b66 cm hcode) (blocks_from67 cm hcode)

noncomputable def instrs_from65 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b65 place_forward :: instrs_from66

theorem blocks_from65 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 65 instrs_from65 :=
  .cons (by kernel_rfl) (block_b65 cm hcode) (blocks_from66 cm hcode)

noncomputable def instrs_from64 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b64 place_forward :: instrs_from65

theorem blocks_from64 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 64 instrs_from64 :=
  .cons (by kernel_rfl) (block_b64 cm hcode) (blocks_from65 cm hcode)

noncomputable def instrs_from63 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b63 place_forward :: instrs_from64

theorem blocks_from63 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 63 instrs_from63 :=
  .cons (by kernel_rfl) (block_b63 cm hcode) (blocks_from64 cm hcode)

noncomputable def instrs_from62 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b62 place_forward :: instrs_from63

theorem blocks_from62 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 62 instrs_from62 :=
  .cons (by kernel_rfl) (block_b62 cm hcode) (blocks_from63 cm hcode)

noncomputable def instrs_from61 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b61 place_forward :: instrs_from62

theorem blocks_from61 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 61 instrs_from61 :=
  .cons (by kernel_rfl) (block_b61 cm hcode) (blocks_from62 cm hcode)

noncomputable def instrs_from60 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b60 place_forward :: instrs_from61

theorem blocks_from60 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 60 instrs_from60 :=
  .cons (by kernel_rfl) (block_b60 cm hcode) (blocks_from61 cm hcode)

noncomputable def instrs_from59 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b59 place_forward :: instrs_from60

theorem blocks_from59 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 59 instrs_from59 :=
  .cons (by kernel_rfl) (block_b59 cm hcode) (blocks_from60 cm hcode)

noncomputable def instrs_from58 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b58 place_forward :: instrs_from59

theorem blocks_from58 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 58 instrs_from58 :=
  .cons (by kernel_rfl) (block_b58 cm hcode) (blocks_from59 cm hcode)

noncomputable def instrs_from57 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b57 place_forward :: instrs_from58

theorem blocks_from57 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 57 instrs_from57 :=
  .cons (by kernel_rfl) (block_b57 cm hcode) (blocks_from58 cm hcode)

noncomputable def instrs_from56 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b56 place_forward :: instrs_from57

theorem blocks_from56 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 56 instrs_from56 :=
  .cons (by kernel_rfl) (block_b56 cm hcode) (blocks_from57 cm hcode)

noncomputable def instrs_from55 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b55 place_forward :: instrs_from56

theorem blocks_from55 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 55 instrs_from55 :=
  .cons (by kernel_rfl) (block_b55 cm hcode) (blocks_from56 cm hcode)

noncomputable def instrs_from54 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b54 place_forward :: instrs_from55

theorem blocks_from54 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 54 instrs_from54 :=
  .cons (by kernel_rfl) (block_b54 cm hcode) (blocks_from55 cm hcode)

noncomputable def instrs_from53 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b53 place_forward :: instrs_from54

theorem blocks_from53 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 53 instrs_from53 :=
  .cons (by kernel_rfl) (block_b53 cm hcode) (blocks_from54 cm hcode)

noncomputable def instrs_from52 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b52 place_forward :: instrs_from53

theorem blocks_from52 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 52 instrs_from52 :=
  .cons (by kernel_rfl) (block_b52 cm hcode) (blocks_from53 cm hcode)

noncomputable def instrs_from51 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b51 place_forward :: instrs_from52

theorem blocks_from51 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 51 instrs_from51 :=
  .cons (by kernel_rfl) (block_b51 cm hcode) (blocks_from52 cm hcode)

noncomputable def instrs_from50 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b50 place_forward :: instrs_from51

theorem blocks_from50 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 50 instrs_from50 :=
  .cons (by kernel_rfl) (block_b50 cm hcode) (blocks_from51 cm hcode)

noncomputable def instrs_from49 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b49 place_forward :: instrs_from50

theorem blocks_from49 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 49 instrs_from49 :=
  .cons (by kernel_rfl) (block_b49 cm hcode) (blocks_from50 cm hcode)

noncomputable def instrs_from48 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b48 place_forward :: instrs_from49

theorem blocks_from48 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 48 instrs_from48 :=
  .cons (by kernel_rfl) (block_b48 cm hcode) (blocks_from49 cm hcode)

noncomputable def instrs_from47 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b47 place_forward :: instrs_from48

theorem blocks_from47 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 47 instrs_from47 :=
  .cons (by kernel_rfl) (block_b47 cm hcode) (blocks_from48 cm hcode)

noncomputable def instrs_from46 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b46 place_forward :: instrs_from47

theorem blocks_from46 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 46 instrs_from46 :=
  .cons (by kernel_rfl) (block_b46 cm hcode) (blocks_from47 cm hcode)

noncomputable def instrs_from45 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b45 place_forward :: instrs_from46

theorem blocks_from45 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 45 instrs_from45 :=
  .cons (by kernel_rfl) (block_b45 cm hcode) (blocks_from46 cm hcode)

noncomputable def instrs_from44 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b44 place_forward :: instrs_from45

theorem blocks_from44 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 44 instrs_from44 :=
  .cons (by kernel_rfl) (block_b44 cm hcode) (blocks_from45 cm hcode)

noncomputable def instrs_from43 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b43 place_forward :: instrs_from44

theorem blocks_from43 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 43 instrs_from43 :=
  .cons (by kernel_rfl) (block_b43 cm hcode) (blocks_from44 cm hcode)

noncomputable def instrs_from42 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b42 place_forward :: instrs_from43

theorem blocks_from42 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 42 instrs_from42 :=
  .cons (by kernel_rfl) (block_b42 cm hcode) (blocks_from43 cm hcode)

noncomputable def instrs_from41 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b41 place_forward :: instrs_from42

theorem blocks_from41 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 41 instrs_from41 :=
  .cons (by kernel_rfl) (block_b41 cm hcode) (blocks_from42 cm hcode)

noncomputable def instrs_from40 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b40 place_forward :: instrs_from41

theorem blocks_from40 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 40 instrs_from40 :=
  .cons (by kernel_rfl) (block_b40 cm hcode) (blocks_from41 cm hcode)

noncomputable def instrs_from39 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b39 place_forward :: instrs_from40

theorem blocks_from39 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 39 instrs_from39 :=
  .cons (by kernel_rfl) (block_b39 cm hcode) (blocks_from40 cm hcode)

noncomputable def instrs_from38 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b38 place_forward :: instrs_from39

theorem blocks_from38 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 38 instrs_from38 :=
  .cons (by kernel_rfl) (block_b38 cm hcode) (blocks_from39 cm hcode)

noncomputable def instrs_from37 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b37 place_forward :: instrs_from38

theorem blocks_from37 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 37 instrs_from37 :=
  .cons (by kernel_rfl) (block_b37 cm hcode) (blocks_from38 cm hcode)

noncomputable def instrs_from36 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b36 place_forward :: instrs_from37

theorem blocks_from36 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 36 instrs_from36 :=
  .cons (by kernel_rfl) (block_b36 cm hcode) (blocks_from37 cm hcode)

noncomputable def instrs_from35 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b35 place_forward :: instrs_from36

theorem blocks_from35 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 35 instrs_from35 :=
  .cons (by kernel_rfl) (block_b35 cm hcode) (blocks_from36 cm hcode)

noncomputable def instrs_from34 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b34 place_forward :: instrs_from35

theorem blocks_from34 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 34 instrs_from34 :=
  .cons (by kernel_rfl) (block_b34 cm hcode) (blocks_from35 cm hcode)

noncomputable def instrs_from33 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b33 place_forward :: instrs_from34

theorem blocks_from33 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 33 instrs_from33 :=
  .cons (by kernel_rfl) (block_b33 cm hcode) (blocks_from34 cm hcode)

noncomputable def instrs_from32 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b32 place_forward :: instrs_from33

theorem blocks_from32 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 32 instrs_from32 :=
  .cons (by kernel_rfl) (block_b32 cm hcode) (blocks_from33 cm hcode)

noncomputable def instrs_from31 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b31 place_forward :: instrs_from32

theorem blocks_from31 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 31 instrs_from31 :=
  .cons (by kernel_rfl) (block_b31 cm hcode) (blocks_from32 cm hcode)

noncomputable def instrs_from30 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b30 place_forward :: instrs_from31

theorem blocks_from30 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 30 instrs_from30 :=
  .cons (by kernel_rfl) (block_b30 cm hcode) (blocks_from31 cm hcode)

noncomputable def instrs_from29 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b29 place_forward :: instrs_from30

theorem blocks_from29 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 29 instrs_from29 :=
  .cons (by kernel_rfl) (block_b29 cm hcode) (blocks_from30 cm hcode)

noncomputable def instrs_from28 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b28 place_forward :: instrs_from29

theorem blocks_from28 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 28 instrs_from28 :=
  .cons (by kernel_rfl) (block_b28 cm hcode) (blocks_from29 cm hcode)

noncomputable def instrs_from27 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b27 place_forward :: instrs_from28

theorem blocks_from27 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 27 instrs_from27 :=
  .cons (by kernel_rfl) (block_b27 cm hcode) (blocks_from28 cm hcode)

noncomputable def instrs_from26 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b26 place_forward :: instrs_from27

theorem blocks_from26 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 26 instrs_from26 :=
  .cons (by kernel_rfl) (block_b26 cm hcode) (blocks_from27 cm hcode)

noncomputable def instrs_from25 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b25 place_forward :: instrs_from26

theorem blocks_from25 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 25 instrs_from25 :=
  .cons (by kernel_rfl) (block_b25 cm hcode) (blocks_from26 cm hcode)

noncomputable def instrs_from24 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b24 place_forward :: instrs_from25

theorem blocks_from24 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 24 instrs_from24 :=
  .cons (by kernel_rfl) (block_b24 cm hcode) (blocks_from25 cm hcode)

noncomputable def instrs_from23 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b23 place_forward :: instrs_from24

theorem blocks_from23 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 23 instrs_from23 :=
  .cons (by kernel_rfl) (block_b23 cm hcode) (blocks_from24 cm hcode)

noncomputable def instrs_from22 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b22 place_forward :: instrs_from23

theorem blocks_from22 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 22 instrs_from22 :=
  .cons (by kernel_rfl) (block_b22 cm hcode) (blocks_from23 cm hcode)

noncomputable def instrs_from21 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b21 place_forward :: instrs_from22

theorem blocks_from21 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 21 instrs_from21 :=
  .cons (by kernel_rfl) (block_b21 cm hcode) (blocks_from22 cm hcode)

noncomputable def instrs_from20 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b20 place_forward :: instrs_from21

theorem blocks_from20 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 20 instrs_from20 :=
  .cons (by kernel_rfl) (block_b20 cm hcode) (blocks_from21 cm hcode)

noncomputable def instrs_from19 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b19 place_forward :: instrs_from20

theorem blocks_from19 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 19 instrs_from19 :=
  .cons (by kernel_rfl) (block_b19 cm hcode) (blocks_from20 cm hcode)

noncomputable def instrs_from18 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b18 place_forward :: instrs_from19

theorem blocks_from18 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 18 instrs_from18 :=
  .cons (by kernel_rfl) (block_b18 cm hcode) (blocks_from19 cm hcode)

noncomputable def instrs_from17 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b17 place_forward :: instrs_from18

theorem blocks_from17 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 17 instrs_from17 :=
  .cons (by kernel_rfl) (block_b17 cm hcode) (blocks_from18 cm hcode)

noncomputable def instrs_from16 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b16 place_forward :: instrs_from17

theorem blocks_from16 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 16 instrs_from16 :=
  .cons (by kernel_rfl) (block_b16 cm hcode) (blocks_from17 cm hcode)

noncomputable def instrs_from15 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b15 place_forward :: instrs_from16

theorem blocks_from15 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 15 instrs_from15 :=
  .cons (by kernel_rfl) (block_b15 cm hcode) (blocks_from16 cm hcode)

noncomputable def instrs_from14 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b14 place_forward :: instrs_from15

theorem blocks_from14 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 14 instrs_from14 :=
  .cons (by kernel_rfl) (block_b14 cm hcode) (blocks_from15 cm hcode)

noncomputable def instrs_from13 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b13 place_forward :: instrs_from14

theorem blocks_from13 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 13 instrs_from13 :=
  .cons (by kernel_rfl) (block_b13 cm hcode) (blocks_from14 cm hcode)

noncomputable def instrs_from12 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b12 place_forward :: instrs_from13

theorem blocks_from12 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 12 instrs_from12 :=
  .cons (by kernel_rfl) (block_b12 cm hcode) (blocks_from13 cm hcode)

noncomputable def instrs_from11 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b11 place_forward :: instrs_from12

theorem blocks_from11 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 11 instrs_from11 :=
  .cons (by kernel_rfl) (block_b11 cm hcode) (blocks_from12 cm hcode)

noncomputable def instrs_from10 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b10 place_forward :: instrs_from11

theorem blocks_from10 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 10 instrs_from10 :=
  .cons (by kernel_rfl) (block_b10 cm hcode) (blocks_from11 cm hcode)

noncomputable def instrs_from9 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b9 place_forward :: instrs_from10

theorem blocks_from9 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 9 instrs_from9 :=
  .cons (by kernel_rfl) (block_b9 cm hcode) (blocks_from10 cm hcode)

noncomputable def instrs_from8 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b8 place_forward :: instrs_from9

theorem blocks_from8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 8 instrs_from8 :=
  .cons (by kernel_rfl) (block_b8 cm hcode) (blocks_from9 cm hcode)

noncomputable def instrs_from7 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b7 place_forward :: instrs_from8

theorem blocks_from7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 7 instrs_from7 :=
  .cons (by kernel_rfl) (block_b7 cm hcode) (blocks_from8 cm hcode)

noncomputable def instrs_from6 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b6 place_forward :: instrs_from7

theorem blocks_from6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 6 instrs_from6 :=
  .cons (by kernel_rfl) (block_b6 cm hcode) (blocks_from7 cm hcode)

noncomputable def instrs_from5 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b5 place_forward :: instrs_from6

theorem blocks_from5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 5 instrs_from5 :=
  .cons (by kernel_rfl) (block_b5 cm hcode) (blocks_from6 cm hcode)

noncomputable def instrs_from4 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b4 place_forward :: instrs_from5

theorem blocks_from4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 4 instrs_from4 :=
  .cons (by kernel_rfl) (block_b4 cm hcode) (blocks_from5 cm hcode)

noncomputable def instrs_from3 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b3 place_forward :: instrs_from4

theorem blocks_from3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 3 instrs_from3 :=
  .cons (by kernel_rfl) (block_b3 cm hcode) (blocks_from4 cm hcode)

noncomputable def instrs_from2 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b2 place_forward :: instrs_from3

theorem blocks_from2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 2 instrs_from2 :=
  .cons (by kernel_rfl) (block_b2 cm hcode) (blocks_from3 cm hcode)

noncomputable def instrs_from1 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b1 place_forward :: instrs_from2

theorem blocks_from1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 1 instrs_from1 :=
  .cons (by kernel_rfl) (block_b1 cm hcode) (blocks_from2 cm hcode)

noncomputable def instrs_from0 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b0 place_forward :: instrs_from1

theorem blocks_from0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_forward ctx (ir place_forward) 0 instrs_from0 :=
  .cons (by kernel_rfl) (block_b0 cm hcode) (blocks_from1 cm hcode)

noncomputable def funcInstrs (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs engineMachine cm code place_forward ctx (ir place_forward) :=
  .ofBlocks (blocks_from0 cm hcode) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.forward
