/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large.Instrs.Part1
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large.Instrs.Part2
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large.Instrs.Part3
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large.Instrs.Part4
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large.Instrs.Part5
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large.Instrs.Part6
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large.Instrs.Part7
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Addsd
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Comisd
import X86Proofs.Lift.Generated.Footprints.Cvtsi2sd
import X86Proofs.Lift.Generated.Footprints.Cvttpd2dq
import X86Proofs.Lift.Generated.Footprints.Cvttsd2si
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movapd
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movsd
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Mulsd
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Sar
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Subsd
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Ucomisd
import X86Proofs.Lift.Generated.Footprints.Unpcklpd
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Generated.Footprints.Xorpd
import X86Proofs.Lift.Sections
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def instrs_b0 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x41, 0x57] (o_b0_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) [0x48, 0x8D, 0x05, 0xE7, 0x45, 0x00, 0x00] (o_b0_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) [0x41, 0x89, 0xC9] (o_b0_2 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 3) [0x41, 0x56] (o_b0_3 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 4) [0x41, 0x55] (o_b0_4 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 5) [0x41, 0x54] (o_b0_5 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 65), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 6) [0x55] (o_b0_6 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 7) [0x48, 0x89, 0xFD] (o_b0_7 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 67), (5, 69), (6, 6), (7, 7), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 8) [0x53] 1 (t_b0 π)))))))))

theorem instrs_b0_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b0 place___rem_pio2_large) :=
  .cons (instr_b0_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b0 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b0 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 0) (instrs_b0 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xffc0 23 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 0 (b0 place___rem_pio2_large) (instrs_b0 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep cm _, fun x hx => hcode x (code_b0 x hx)⟩

noncomputable def instrs_b1 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 1)) (π.pc code 9) [0x8D, 0x59, 0xFF] (o_b1_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 10) [0x48, 0x81, 0xEC, 0x88, 0x02, 0x00, 0x00] (o_b1_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 57), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 11) [0x48, 0x89, 0x74, 0x24, 0x38] (o_b1_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 57), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 12) [0x89, 0xD6] (o_b1_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 57), (5, 5), (6, 60), (8, 8), (9, 9), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 13) [0x49, 0x63, 0xD0] (o_b1_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 62), (3, 55), (4, 57), (5, 5), (6, 60), (8, 8), (9, 9), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 14) [0x89, 0x54, 0x24, 0x40] (o_b1_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 62), (3, 55), (4, 57), (5, 5), (6, 60), (8, 8), (9, 9), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 15) [0x44, 0x8B, 0x34, 0x90] (o_b1_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 62), (3, 55), (4, 57), (5, 5), (6, 60), (8, 8), (9, 9), (11, 11), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 16) [0x83, 0xFE, 0xEC] (o_b1_7 π)
    (.last rmap%[(0, 0), (1, 1), (2, 62), (3, 55), (4, 57), (5, 5), (6, 60), (8, 8), (9, 9), (11, 11), (14, 65), (20, 67), (21, 68), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 17) [0x7C, 0x54] 1 (t_b1 π)))))))))

theorem instrs_b1_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b1 place___rem_pio2_large) :=
  .cons (instr_b1_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b1 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b1 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 1) (instrs_b1 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xffd7 33 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 1 (b1 place___rem_pio2_large) (instrs_b1 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b1_lockstep cm _, fun x hx => hcode x (code_b1 x hx)⟩

noncomputable def instrs_b2 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 2)) (π.pc code 18) [0x8D, 0x56, 0xFD] (o_b2_0 π)
    (.cons rmap%[(2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 19) [0x48, 0x63, 0xC2] (o_b2_1 π)
    (.cons rmap%[(0, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 20) [0xC1, 0xFA, 0x1F] (o_b2_2 π)
    (.cons rmap%[(0, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 21) [0x48, 0x69, 0xC0, 0xAB, 0xAA, 0xAA, 0x2A] (o_b2_3 π)
    (.cons rmap%[(0, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 22) [0x48, 0xC1, 0xF8, 0x22] (o_b2_4 π)
    (.cons rmap%[(0, 63), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 23) [0x29, 0xD0] (o_b2_5 π)
    (.cons rmap%[(0, 65), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 24) [0x89, 0x44, 0x24, 0x1C] (o_b2_6 π)
    (.cons rmap%[(0, 65), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 25) [0x83, 0xC0, 0x01] (o_b2_7 π)
    (.cons rmap%[(0, 68), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 26) [0x8D, 0x14, 0x85, 0x00, 0x00, 0x00, 0x00] (o_b2_8 π)
    (.cons rmap%[(0, 68), (2, 70), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 27) [0x29, 0xD0] (o_b2_9 π)
    (.last rmap%[(0, 72), (2, 70), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 28) [0xC1, 0xE0, 0x03] 1 (t_b2 π)))))))))))

theorem instrs_b2_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b2 place___rem_pio2_large) :=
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
    (.last (last_b2 cm blockCode) (List.cons_ne_nil _ _)))))))))))

theorem code_b2 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 2) (instrs_b2 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xfff8 41 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 2 (b2 place___rem_pio2_large) (instrs_b2 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b2_lockstep cm _, fun x hx => hcode x (code_b2 x hx)⟩

noncomputable def instrs_b3 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 3)) (π.pc code 29) [0x8B, 0x4C, 0x24, 0x1C] (o_b3_0 π)
    (.cons rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 30) [0x48, 0x8D, 0x3D, 0xB4, 0x3A, 0x00, 0x00] (o_b3_1 π)
    (.cons rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 31) [0x01, 0xC6] (o_b3_2 π)
    (.cons rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 32) [0x41, 0x8D, 0x14, 0x1E] (o_b3_3 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 61), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 33) [0x29, 0xD9] (o_b3_4 π)
    (.cons rmap%[(0, 0), (1, 63), (2, 61), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 34) [0x48, 0x63, 0xC1] (o_b3_5 π)
    (.cons rmap%[(0, 65), (1, 63), (2, 61), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 35) [0x4C, 0x8D, 0x04, 0x87] (o_b3_6 π)
    (.cons rmap%[(0, 65), (1, 63), (2, 61), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (8, 67), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 36) [0x48, 0x8D, 0xBC, 0x24, 0xA0, 0x00, 0x00, 0x00] (o_b3_7 π)
    (.cons rmap%[(0, 65), (1, 63), (2, 61), (3, 3), (4, 4), (5, 5), (6, 59), (7, 69), (8, 67), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 37) [0x31, 0xC0] (o_b3_8 π)
    (.cons rmap%[(0, 71), (1, 63), (2, 61), (3, 3), (4, 4), (5, 5), (6, 59), (7, 69), (8, 67), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 38) [0x48, 0x89, 0x7C, 0x24, 0x10] (o_b3_9 π)
    (.last rmap%[(0, 71), (1, 63), (2, 61), (3, 3), (4, 4), (5, 5), (6, 59), (7, 69), (8, 67), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 39) [0xEB, 0x22] 1 (t_b3 π)))))))))))

theorem instrs_b3_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b3 place___rem_pio2_large) :=
  .cons (instr_b3_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_9 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b3 cm blockCode) (List.cons_ne_nil _ _)))))))))))

theorem code_b3 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 3) (instrs_b3 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10021 43 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 3 (b3 place___rem_pio2_large) (instrs_b3 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b3_lockstep cm _, fun x hx => hcode x (code_b3 x hx)⟩

noncomputable def instrs_b4 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 4)) (π.pc code 40) [0xC7, 0x44, 0x24, 0x1C, 0x00, 0x00, 0x00, 0x00] (o_b4_0 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 41) [0xB8, 0xE8, 0xFF, 0xFF, 0xFF] (o_b4_1 π)
    (.last rmap%[(0, 56), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 42) [0xEB, 0xC6] 1 (t_b4 π)))

theorem instrs_b4_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b4 place___rem_pio2_large) :=
  .cons (instr_b4_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b4 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b4 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 4) (instrs_b4 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1004c 15 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 4 (b4 place___rem_pio2_large) (instrs_b4 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b4_lockstep cm _, fun x hx => hcode x (code_b4 x hx)⟩

noncomputable def instrs_b5 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 5)) (π.pc code 43) [0x48, 0x8B, 0x7C, 0x24, 0x10] (o_b5_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 44) [0xF2, 0x0F, 0x11, 0x04, 0xC7] (o_b5_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 45) [0x48, 0x83, 0xC0, 0x01] 1 (t_b5 π)))

theorem instrs_b5_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b5 place___rem_pio2_large) :=
  .cons (instr_b5_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b5 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b5 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 5) (instrs_b5 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10060 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 5 (b5 place___rem_pio2_large) (instrs_b5 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b5_lockstep cm _, fun x hx => hcode x (code_b5 x hx)⟩

noncomputable def instrs_b6 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 6)) (π.pc code 46) [0x39, 0xC2] (o_b6_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (14, 14), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 47) [0x7C, 0x16] 1 (t_b6 π))

theorem instrs_b6_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b6 place___rem_pio2_large) :=
  .cons (instr_b6_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b6 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b6 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 6) (instrs_b6 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1006e 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 6 (b6 place___rem_pio2_large) (instrs_b6 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b6_lockstep cm _, fun x hx => hcode x (code_b6 x hx)⟩

noncomputable def instrs_b7 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 7)) (π.pc code 48) [0x89, 0xCF] (o_b7_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 49) [0x66, 0x0F, 0xEF, 0xC0] (o_b7_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (14, 14), (22, 22), (23, 57), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 50) [0x01, 0xC7] (o_b7_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (14, 14), (20, 59), (22, 22), (23, 57), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 51) [0x78, 0xE4] 1 (t_b7 π))))

theorem instrs_b7_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b7 place___rem_pio2_large) :=
  .cons (instr_b7_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b7 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b7 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 7) (instrs_b7 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10072 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 7 (b7 place___rem_pio2_large) (instrs_b7 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b7_lockstep cm _, fun x hx => hcode x (code_b7 x hx)⟩

noncomputable def instrs_b8 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 8)) (π.pc code 52) [0x66, 0x0F, 0xEF, 0xC0] (o_b8_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 53) [0xF2, 0x41, 0x0F, 0x2A, 0x04, 0x80] (o_b8_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (14, 14), (22, 22), (23, 58), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 54) [0xEB, 0xD8] 1 (t_b8 π)))

theorem instrs_b8_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b8 place___rem_pio2_large) :=
  .cons (instr_b8_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b8 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b8 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 8) (instrs_b8 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1007c 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 8 (b8 place___rem_pio2_large) (instrs_b8 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b8_lockstep cm _, fun x hx => hcode x (code_b8 x hx)⟩

noncomputable def instrs_b9 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 9)) (π.pc code 55) [0x48, 0x8B, 0x4C, 0x24, 0x10] (o_b9_0 π)
    (.cons rmap%[(1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (14, 14), (22, 22), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 56) [0x49, 0x63, 0xC1] (o_b9_1 π)
    (.cons rmap%[(0, 57), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (14, 14), (22, 22), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 57) [0x4C, 0x8D, 0xA4, 0x24, 0xE0, 0x01, 0x00, 0x00] (o_b9_2 π)
    (.cons rmap%[(0, 57), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 59), (14, 14), (22, 22), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 58) [0x48, 0x89, 0x44, 0x24, 0x28] (o_b9_3 π)
    (.cons rmap%[(0, 57), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 59), (14, 14), (22, 22), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 59) [0x48, 0x83, 0xE8, 0x01] (o_b9_4 π)
    (.cons rmap%[(0, 62), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 59), (14, 14), (22, 22), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 60) [0x48, 0x8D, 0x3C, 0xC1] (o_b9_5 π)
    (.cons rmap%[(0, 62), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 64), (8, 8), (9, 9), (11, 11), (12, 59), (14, 14), (22, 22), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 61) [0x48, 0x89, 0x44, 0x24, 0x30] (o_b9_6 π)
    (.cons rmap%[(0, 62), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 64), (8, 8), (9, 9), (11, 11), (12, 59), (14, 14), (22, 22), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 62) [0x31, 0xC9] (o_b9_7 π)
    (.last rmap%[(0, 62), (1, 67), (3, 3), (4, 4), (5, 5), (6, 6), (7, 64), (8, 8), (9, 9), (11, 11), (12, 59), (14, 14), (22, 22), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 63) [0xEB, 0x3A] 1 (t_b9 π)))))))))

theorem instrs_b9_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b9 place___rem_pio2_large) :=
  .cons (instr_b9_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b9 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b9 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 9) (instrs_b9 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10088 38 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b9 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 9 (b9 place___rem_pio2_large) (instrs_b9 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b9_lockstep cm _, fun x hx => hcode x (code_b9 x hx)⟩

noncomputable def instrs_b10 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 10)) (π.pc code 64) [0xF2, 0x0F, 0x10, 0x44, 0xC5, 0x00] (o_b10_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 65) [0xF2, 0x0F, 0x59, 0x02] (o_b10_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (14, 14), (22, 22), (23, 58), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 66) [0x48, 0x83, 0xC0, 0x01] (o_b10_2 π)
    (.cons rmap%[(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (14, 14), (22, 22), (23, 58), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 67) [0x48, 0x83, 0xEA, 0x08] (o_b10_3 π)
    (.last rmap%[(0, 60), (1, 1), (2, 62), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (14, 14), (22, 22), (23, 58), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 68) [0xF2, 0x0F, 0x58, 0xC8] 1 (t_b10 π)))))

theorem instrs_b10_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b10 place___rem_pio2_large) :=
  .cons (instr_b10_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b10 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b10 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 10) (instrs_b10 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x100c0 22 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b10 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 10 (b10 place___rem_pio2_large) (instrs_b10 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b10_lockstep cm _, fun x hx => hcode x (code_b10 x hx)⟩

noncomputable def instrs_b11 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 11)) (π.pc code 69) [0x39, 0xC3] (o_b11_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (14, 14), (20, 55), (21, 56), (22, 22), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 70) [0x7D, 0xE6] 1 (t_b11 π))

theorem instrs_b11_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b11 place___rem_pio2_large) :=
  .cons (instr_b11_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b11 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b11 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 11) (instrs_b11 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x100d6 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b11 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 11 (b11 place___rem_pio2_large) (instrs_b11 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b11_lockstep cm _, fun x hx => hcode x (code_b11 x hx)⟩

noncomputable def instrs_b12 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 12)) (π.pc code 71) [0xF2, 0x41, 0x0F, 0x11, 0x0C, 0xCC] (o_b12_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (14, 14), (22, 22), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 72) [0x48, 0x83, 0xC7, 0x08] (o_b12_1 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 56), (8, 8), (9, 9), (11, 11), (12, 12), (14, 14), (22, 22), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 73) [0x48, 0x83, 0xC1, 0x01] 1 (t_b12 π)))

theorem instrs_b12_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b12 place___rem_pio2_large) :=
  .cons (instr_b12_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b12_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b12 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b12 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 12) (instrs_b12 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x100da 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b12 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 12 (b12 place___rem_pio2_large) (instrs_b12 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b12_lockstep cm _, fun x hx => hcode x (code_b12 x hx)⟩

noncomputable def instrs_b13 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 13)) (π.pc code 74) [0x41, 0x39, 0xCE] (o_b13_0 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (14, 14), (20, 55), (21, 56), (22, 22), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 75) [0x7C, 0x0B] 1 (t_b13 π))

theorem instrs_b13_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b13 place___rem_pio2_large) :=
  .cons (instr_b13_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b13 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b13 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 13) (instrs_b13 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x100e8 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b13 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 13 (b13 place___rem_pio2_large) (instrs_b13 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b13_lockstep cm _, fun x hx => hcode x (code_b13 x hx)⟩

noncomputable def instrs_b14 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 14)) (π.pc code 76) [0x48, 0x89, 0xFA] (o_b14_0 π)
    (.cons rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (14, 14), (22, 22), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 77) [0x31, 0xC0] (o_b14_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (14, 14), (22, 22), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 78) [0x66, 0x0F, 0xEF, 0xC9] (o_b14_2 π)
    (.last rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (14, 14), (22, 22), (24, 59), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 79) [0xEB, 0xDE] 1 (t_b14 π))))

theorem instrs_b14_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b14 place___rem_pio2_large) :=
  .cons (instr_b14_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b14_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b14_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b14 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b14 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 14) (instrs_b14 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x100ed 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b14 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 14 (b14 place___rem_pio2_large) (instrs_b14 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b14_lockstep cm _, fun x hx => hcode x (code_b14 x hx)⟩

noncomputable def instrs_b15 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 15)) (π.pc code 80) [0x4C, 0x8D, 0x7C, 0x24, 0x50] (o_b15_0 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (14, 14), (15, 55), (22, 22), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 81) [0x49, 0x63, 0xC6] (o_b15_1 π)
    (.cons rmap%[(0, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (14, 14), (15, 55), (22, 22), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 82) [0xF2, 0x0F, 0x10, 0x25, 0x88, 0x27, 0x00, 0x00] (o_b15_2 π)
    (.cons rmap%[(0, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (14, 14), (15, 55), (22, 22), (24, 24), (25, 25), (27, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 83) [0x45, 0x89, 0xF5] (o_b15_3 π)
    (.cons rmap%[(0, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 61), (14, 14), (15, 55), (22, 22), (24, 24), (25, 25), (27, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 84) [0x49, 0x8D, 0x04, 0x87] (o_b15_4 π)
    (.cons rmap%[(0, 63), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 61), (14, 14), (15, 55), (22, 22), (24, 24), (25, 25), (27, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 85) [0x48, 0x89, 0x44, 0x24, 0x20] (o_b15_5 π)
    (.last rmap%[(0, 63), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 61), (14, 14), (15, 55), (22, 22), (24, 24), (25, 25), (27, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 86) [0xE9, 0x73, 0x03, 0x00, 0x00] 1 (t_b15 π)))))))

theorem instrs_b15_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b15 place___rem_pio2_large) :=
  .cons (instr_b15_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b15 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b15 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 15) (instrs_b15 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x100f8 33 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b15 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 15 (b15 place___rem_pio2_large) (instrs_b15 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b15_lockstep cm _, fun x hx => hcode x (code_b15 x hx)⟩

noncomputable def instrs_b16 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 16)) (π.pc code 87) [0x66, 0x0F, 0x28, 0xC8] (o_b16_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 88) [0x83, 0xE9, 0x01] (o_b16_1 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 89) [0x48, 0x83, 0xC7, 0x04] (o_b16_2 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 90) [0xF2, 0x0F, 0x59, 0xCC] (o_b16_3 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 91) [0xF2, 0x44, 0x0F, 0x2C, 0xC1] (o_b16_4 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 92) [0x66, 0x0F, 0xEF, 0xC9] (o_b16_5 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 67), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 93) [0xF2, 0x41, 0x0F, 0x2A, 0xC8] (o_b16_6 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 70), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 94) [0x66, 0x0F, 0x28, 0xD1] (o_b16_7 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 70), (25, 72), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 95) [0xF2, 0x0F, 0x58, 0x08] (o_b16_8 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 75), (25, 72), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 74), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 96) [0xF2, 0x0F, 0x59, 0xD3] (o_b16_9 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 75), (25, 78), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 77), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 97) [0xF2, 0x0F, 0x5C, 0xC2] (o_b16_10 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 81), (24, 75), (25, 78), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 98) [0xF2, 0x44, 0x0F, 0x2C, 0xC0] (o_b16_11 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 84), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 81), (24, 75), (25, 78), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 83), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 99) [0x66, 0x0F, 0x28, 0xC1] (o_b16_12 π)
    (.last rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 84), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 86), (24, 75), (25, 78), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 83), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 100) [0x44, 0x89, 0x47, 0xFC] 1 (t_b16 π))))))))))))))

theorem instrs_b16_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b16 place___rem_pio2_large) :=
  .cons (instr_b16_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b16_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b16_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b16_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b16_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b16_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b16_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b16_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b16_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b16_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b16_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b16_11 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b16_12 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b16 cm blockCode) (List.cons_ne_nil _ _))))))))))))))

theorem code_b16 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 16) (instrs_b16 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10119 58 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b16 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 16 (b16 place___rem_pio2_large) (instrs_b16 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b16_lockstep cm _, fun x hx => hcode x (code_b16 x hx)⟩

noncomputable def instrs_b17 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 17)) (π.pc code 101) [0x48, 0x83, 0xE8, 0x08] (o_b17_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 102) [0x85, 0xC9] (o_b17_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 103) [0x7F, 0xBE] 1 (t_b17 π)))

theorem instrs_b17_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b17 place___rem_pio2_large) :=
  .cons (instr_b17_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b17 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b17 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 17) (instrs_b17 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10153 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b17 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 17 (b17 place___rem_pio2_large) (instrs_b17 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b17_lockstep cm _, fun x hx => hcode x (code_b17 x hx)⟩

noncomputable def instrs_b18 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 18)) (π.pc code 104) [0x89, 0xF7] (o_b18_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 105) [0x48, 0x89, 0x54, 0x24, 0x08] (o_b18_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 106) [0x89, 0x74, 0x24, 0x18] (o_b18_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 107) [0xE8, 0xF5, 0xD8, 0xFF, 0xFF] 1 (t_b18 π))))

theorem instrs_b18_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b18 place___rem_pio2_large) :=
  .cons (instr_b18_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b18_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b18_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b18 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b18 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 18) (instrs_b18 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1015b 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b18 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 18 (b18 place___rem_pio2_large) (instrs_b18 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b18_lockstep cm _, fun x hx => hcode x (code_b18 x hx)⟩

noncomputable def instrs_b19 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 19)) (π.pc code 108) [0x66, 0x0F, 0x28, 0xC8] (o_b19_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 109) [0xF2, 0x0F, 0x10, 0x05, 0x29, 0x27, 0x00, 0x00] (o_b19_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 110) [0xF2, 0x0F, 0x11, 0x0C, 0x24] (o_b19_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 111) [0xF2, 0x0F, 0x59, 0xC1] (o_b19_3 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 112) [0xE8, 0x61, 0x06, 0x00, 0x00] 1 (t_b19 π)))))

theorem instrs_b19_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b19 place___rem_pio2_large) :=
  .cons (instr_b19_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b19_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b19_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b19_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b19 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b19 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 19) (instrs_b19 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1016b 26 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b19 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 19 (b19 place___rem_pio2_large) (instrs_b19 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b19_lockstep cm _, fun x hx => hcode x (code_b19 x hx)⟩

noncomputable def instrs_b20 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 20)) (π.pc code 113) [0xF2, 0x0F, 0x10, 0x0C, 0x24] (o_b20_0 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 114) [0x8B, 0x74, 0x24, 0x18] (o_b20_1 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 115) [0xF2, 0x0F, 0x59, 0x05, 0x12, 0x27, 0x00, 0x00] (o_b20_2 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 55), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 116) [0x48, 0x8B, 0x54, 0x24, 0x08] (o_b20_3 π)
    (.cons rmap%[(0, 0), (2, 62), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 55), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 117) [0x85, 0xF6] (o_b20_4 π)
    (.cons rmap%[(0, 0), (2, 62), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (20, 65), (21, 66), (22, 22), (23, 60), (24, 55), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 118) [0xF2, 0x0F, 0x10, 0x25, 0xEB, 0x26, 0x00, 0x00] (o_b20_5 π)
    (.cons rmap%[(0, 0), (2, 62), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (20, 65), (21, 66), (22, 22), (23, 60), (24, 55), (25, 25), (26, 26), (27, 68), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 119) [0xF2, 0x0F, 0x5C, 0xC8] (o_b20_6 π)
    (.cons rmap%[(0, 0), (2, 62), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (20, 65), (21, 66), (22, 22), (23, 60), (24, 71), (25, 25), (26, 26), (27, 68), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 120) [0x66, 0x0F, 0xEF, 0xC0] (o_b20_7 π)
    (.cons rmap%[(0, 0), (2, 62), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (20, 65), (21, 66), (22, 22), (23, 73), (24, 71), (25, 25), (26, 26), (27, 68), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 121) [0xF2, 0x44, 0x0F, 0x2C, 0xC9] (o_b20_8 π)
    (.cons rmap%[(0, 0), (2, 62), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 76), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (20, 65), (21, 66), (22, 22), (23, 73), (24, 71), (25, 25), (26, 26), (27, 68), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 122) [0xF2, 0x41, 0x0F, 0x2A, 0xC1] (o_b20_9 π)
    (.cons rmap%[(0, 0), (2, 62), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 76), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (20, 65), (21, 66), (22, 22), (23, 79), (24, 71), (25, 25), (26, 26), (27, 68), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 123) [0xF2, 0x0F, 0x5C, 0xC8] (o_b20_10 π)
    (.last rmap%[(0, 0), (2, 62), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 76), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (20, 65), (21, 66), (22, 22), (23, 79), (24, 82), (25, 25), (26, 26), (27, 68), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 124) [0x7E, 0x7B] 1 (t_b20 π))))))))))))

theorem instrs_b20_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b20 place___rem_pio2_large) :=
  .cons (instr_b20_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_10 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b20 cm blockCode) (List.cons_ne_nil _ _))))))))))))

theorem code_b20 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 20) (instrs_b20 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10185 56 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b20 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 20 (b20 place___rem_pio2_large) (instrs_b20 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b20_lockstep cm _, fun x hx => hcode x (code_b20 x hx)⟩

noncomputable def instrs_b21 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 21)) (π.pc code 125) [0x41, 0x8D, 0x7D, 0xFF] (o_b21_0 π)
    (.cons rmap%[(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 126) [0xB9, 0x18, 0x00, 0x00, 0x00] (o_b21_1 π)
    (.cons rmap%[(1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 127) [0x48, 0x63, 0xFF] (o_b21_2 π)
    (.cons rmap%[(1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 128) [0x29, 0xF1] (o_b21_3 π)
    (.cons rmap%[(1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 129) [0x8B, 0x44, 0xBC, 0x50] (o_b21_4 π)
    (.cons rmap%[(0, 63), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 130) [0x41, 0x89, 0xC0] (o_b21_5 π)
    (.cons rmap%[(0, 63), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 131) [0x41, 0xD3, 0xF8] (o_b21_6 π)
    (.cons rmap%[(0, 63), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 67), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 132) [0x45, 0x01, 0xC1] (o_b21_7 π)
    (.last rmap%[(0, 63), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 67), (9, 69), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 133) [0x41, 0xD3, 0xE0] 1 (t_b21 π)))))))))

theorem instrs_b21_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b21 place___rem_pio2_large) :=
  .cons (instr_b21_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b21_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b21_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b21_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b21_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b21_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b21_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b21_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b21 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b21 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 21) (instrs_b21 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x101bd 30 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b21 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 21 (b21 place___rem_pio2_large) (instrs_b21 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b21_lockstep cm _, fun x hx => hcode x (code_b21 x hx)⟩

noncomputable def instrs_b22 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 22)) (π.pc code 134) [0xB9, 0x17, 0x00, 0x00, 0x00] (o_b22_0 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 135) [0x44, 0x29, 0xC0] (o_b22_1 π)
    (.cons rmap%[(0, 57), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 136) [0x29, 0xF1] (o_b22_2 π)
    (.cons rmap%[(0, 57), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 137) [0x89, 0x44, 0xBC, 0x50] (o_b22_3 π)
    (.cons rmap%[(0, 57), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 138) [0xD3, 0xF8] (o_b22_4 π)
    (.cons rmap%[(0, 62), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 139) [0x89, 0xC1] (o_b22_5 π)
    (.cons rmap%[(0, 62), (1, 64), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 140) [0x85, 0xC0] (o_b22_6 π)
    (.last rmap%[(0, 62), (1, 64), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 66), (20, 67), (21, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 141) [0x0F, 0x8F, 0xA9, 0x00, 0x00, 0x00] 1 (t_b22 π))))))))

theorem instrs_b22_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b22 place___rem_pio2_large) :=
  .cons (instr_b22_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b22_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b22_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b22_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b22_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b22_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b22_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b22 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b22 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 22) (instrs_b22 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x101db 26 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b22 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 22 (b22 place___rem_pio2_large) (instrs_b22 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b22_lockstep cm _, fun x hx => hcode x (code_b22 x hx)⟩

noncomputable def instrs_b23 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 23)) (π.pc code 142) [0x66, 0x0F, 0xEF, 0xC0] (o_b23_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 143) [0x66, 0x0F, 0x2E, 0xC8] (o_b23_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (17, 58), (19, 59), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 144) [0x0F, 0x8A, 0x00, 0x03, 0x00, 0x00] 1 (t_b23 π)))

theorem instrs_b23_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b23 place___rem_pio2_large) :=
  .cons (instr_b23_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b23 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b23 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 23) (instrs_b23 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x101f5 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b23 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 23 (b23 place___rem_pio2_large) (instrs_b23 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b23_lockstep cm _, fun x hx => hcode x (code_b23 x hx)⟩

noncomputable def instrs_b24 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 24)) (π.pc code 145) [0x0F, 0x85, 0xFA, 0x02, 0x00, 0x00] 1 (t_b24 π)

theorem instrs_b24_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b24 place___rem_pio2_large) :=
  .last (last_b24 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b24 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 24) (instrs_b24 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10203 6 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b24 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 24 (b24 place___rem_pio2_large) (instrs_b24 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b24_lockstep cm _, fun x hx => hcode x (code_b24 x hx)⟩

noncomputable def instrs_b25 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 25)) (π.pc code 146) [0x45, 0x8D, 0x45, 0xFF] (o_b25_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 55), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 147) [0x31, 0xFF] (o_b25_1 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 55), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 148) [0x45, 0x89, 0xC2] (o_b25_2 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 55), (9, 9), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 149) [0x49, 0x63, 0xC0] (o_b25_3 π)
    (.cons rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 55), (9, 9), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 150) [0x45, 0x29, 0xF2] (o_b25_4 π)
    (.cons rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 55), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 151) [0x41, 0x83, 0xE2, 0x01] (o_b25_5 π)
    (.last rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 55), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 152) [0x0F, 0x85, 0xAB, 0x01, 0x00, 0x00] 1 (t_b25 π)))))))

theorem instrs_b25_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b25 place___rem_pio2_large) :=
  .cons (instr_b25_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b25 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b25 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 25) (instrs_b25 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10209 25 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b25 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 25 (b25 place___rem_pio2_large) (instrs_b25 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b25_lockstep cm _, fun x hx => hcode x (code_b25 x hx)⟩

noncomputable def instrs_b26 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 26)) (π.pc code 153) [0x41, 0x39, 0xC6] (o_b26_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 154) [0x0F, 0x8F, 0xAF, 0x01, 0x00, 0x00] 1 (t_b26 π))

theorem instrs_b26_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b26 place___rem_pio2_large) :=
  .cons (instr_b26_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b26 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b26 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 26) (instrs_b26 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10222 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b26 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 26 (b26 place___rem_pio2_large) (instrs_b26 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b26_lockstep cm _, fun x hx => hcode x (code_b26 x hx)⟩

noncomputable def instrs_b27 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 27)) (π.pc code 155) [0x41, 0x8B, 0x3C, 0x87] (o_b27_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 156) [0x48, 0x83, 0xE8, 0x01] (o_b27_1 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 157) [0xE9, 0x95, 0x01, 0x00, 0x00] 1 (t_b27 π)))

theorem instrs_b27_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b27 place___rem_pio2_large) :=
  .cons (instr_b27_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b27_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b27 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b27 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 27) (instrs_b27 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1022b 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b27 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 27 (b27 place___rem_pio2_large) (instrs_b27 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b27_lockstep cm _, fun x hx => hcode x (code_b27 x hx)⟩

noncomputable def instrs_b28 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 28)) (π.pc code 158) [0x75, 0x31] 1 (t_b28 π)

theorem instrs_b28_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b28 place___rem_pio2_large) :=
  .last (last_b28 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b28 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 28) (instrs_b28 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10238 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b28 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 28 (b28 place___rem_pio2_large) (instrs_b28 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b28_lockstep cm _, fun x hx => hcode x (code_b28 x hx)⟩

noncomputable def instrs_b29 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 29)) (π.pc code 159) [0x41, 0x8D, 0x45, 0xFF] (o_b29_0 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 160) [0x48, 0x98] (o_b29_1 π)
    (.cons rmap%[(0, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 161) [0x8B, 0x4C, 0x84, 0x50] (o_b29_2 π)
    (.cons rmap%[(0, 57), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 162) [0xC1, 0xF9, 0x17] (o_b29_3 π)
    (.cons rmap%[(0, 57), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 163) [0x85, 0xC9] (o_b29_4 π)
    (.last rmap%[(0, 57), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 164) [0x7E, 0xAA] 1 (t_b29 π))))))

theorem instrs_b29_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b29 place___rem_pio2_large) :=
  .cons (instr_b29_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b29_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b29_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b29_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b29_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b29 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b29 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 29) (instrs_b29 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1023a 17 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b29 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 29 (b29 place___rem_pio2_large) (instrs_b29 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b29_lockstep cm _, fun x hx => hcode x (code_b29 x hx)⟩

noncomputable def instrs_b30 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 30)) (π.pc code 165) [0x41, 0x83, 0xC1, 0x01] (o_b30_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 166) [0x45, 0x85, 0xED] (o_b30_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 167) [0x7F, 0x56] 1 (t_b30 π)))

theorem instrs_b30_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b30 place___rem_pio2_large) :=
  .cons (instr_b30_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b30_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b30 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b30 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 30) (instrs_b30 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1024b 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b30 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 30 (b30 place___rem_pio2_large) (instrs_b30 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b30_lockstep cm _, fun x hx => hcode x (code_b30 x hx)⟩

noncomputable def instrs_b31 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 31)) (π.pc code 168) [0x83, 0xF9, 0x02] (o_b31_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 169) [0x75, 0x9C] 1 (t_b31 π))

theorem instrs_b31_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b31 place___rem_pio2_large) :=
  .cons (instr_b31_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b31 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b31 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 31) (instrs_b31 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10254 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b31 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 31 (b31 place___rem_pio2_large) (instrs_b31 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b31_lockstep cm _, fun x hx => hcode x (code_b31 x hx)⟩

noncomputable def instrs_b32 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 32)) (π.pc code 170) [0xF2, 0x0F, 0x10, 0x2D, 0x57, 0x25, 0x00, 0x00] (o_b32_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 55), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 171) [0xF2, 0x0F, 0x5C, 0xE9] (o_b32_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 58), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 172) [0x66, 0x0F, 0x28, 0xCD] (o_b32_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 27), (28, 58), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 173) [0xEB, 0x8A] 1 (t_b32 π))))

theorem instrs_b32_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b32 place___rem_pio2_large) :=
  .cons (instr_b32_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b32_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b32_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b32 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b32 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 32) (instrs_b32 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10259 18 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b32 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 32 (b32 place___rem_pio2_large) (instrs_b32 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b32_lockstep cm _, fun x hx => hcode x (code_b32 x hx)⟩

noncomputable def instrs_b33 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 33)) (π.pc code 174) [0x31, 0xC9] (o_b33_0 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 175) [0x66, 0x0F, 0x2F, 0x0D, 0x8B, 0x25, 0x00, 0x00] (o_b33_1 π)
    (.last rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 176) [0x0F, 0x82, 0x7A, 0xFF, 0xFF, 0xFF] 1 (t_b33 π)))

theorem instrs_b33_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b33 place___rem_pio2_large) :=
  .cons (instr_b33_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b33_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b33 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b33 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 33) (instrs_b33 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1026b 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b33 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 33 (b33 place___rem_pio2_large) (instrs_b33 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b33_lockstep cm _, fun x hx => hcode x (code_b33 x hx)⟩

noncomputable def instrs_b34 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 34)) (π.pc code 177) [0x41, 0x83, 0xC1, 0x01] (o_b34_0 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 178) [0xB9, 0x02, 0x00, 0x00, 0x00] (o_b34_1 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 179) [0x45, 0x85, 0xED] (o_b34_2 π)
    (.last rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 180) [0x7F, 0x21] 1 (t_b34 π))))

theorem instrs_b34_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b34 place___rem_pio2_large) :=
  .cons (instr_b34_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b34_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b34_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b34 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b34 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 34) (instrs_b34 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1027b 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b34 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 34 (b34 place___rem_pio2_large) (instrs_b34 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b34_lockstep cm _, fun x hx => hcode x (code_b34 x hx)⟩

noncomputable def instrs_b35 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 35)) (π.pc code 181) [0xF2, 0x0F, 0x10, 0x3D, 0x27, 0x25, 0x00, 0x00] (o_b35_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 182) [0xF2, 0x0F, 0x5C, 0xF9] (o_b35_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 58), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 183) [0x66, 0x0F, 0x28, 0xCF] (o_b35_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 58), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 184) [0xE9, 0x57, 0xFF, 0xFF, 0xFF] 1 (t_b35 π))))

theorem instrs_b35_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b35 place___rem_pio2_large) :=
  .cons (instr_b35_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b35_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b35_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b35 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b35 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 35) (instrs_b35 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10289 21 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b35 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 35 (b35 place___rem_pio2_large) (instrs_b35 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b35_lockstep cm _, fun x hx => hcode x (code_b35 x hx)⟩

noncomputable def instrs_b36 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 36)) (π.pc code 185) [0x41, 0x83, 0xC1, 0x01] (o_b36_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (9, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 186) [0x45, 0x31, 0xC0] (o_b36_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 57), (9, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 187) [0x45, 0x85, 0xED] (o_b36_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 57), (9, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 188) [0x7E, 0x47] 1 (t_b36 π))))

theorem instrs_b36_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b36 place___rem_pio2_large) :=
  .cons (instr_b36_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b36_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b36_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b36 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b36 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 36) (instrs_b36 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1029e 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b36 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 36 (b36 place___rem_pio2_large) (instrs_b36 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b36_lockstep cm _, fun x hx => hcode x (code_b36 x hx)⟩

noncomputable def instrs_b37 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 37)) (π.pc code 189) [0x45, 0x8B, 0x07] (o_b37_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 55), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 190) [0x4C, 0x89, 0xF8] (o_b37_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 55), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 191) [0x4D, 0x89, 0xFA] (o_b37_2 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 55), (9, 9), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 192) [0x31, 0xFF] 1 (t_b37 π))))

theorem instrs_b37_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b37 place___rem_pio2_large) :=
  .cons (instr_b37_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b37_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b37_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b37 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b37 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 37) (instrs_b37 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x102aa 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b37 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 37 (b37 place___rem_pio2_large) (instrs_b37 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b37_lockstep cm _, fun x hx => hcode x (code_b37 x hx)⟩

noncomputable def instrs_b38 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 38)) (π.pc code 193) [0x45, 0x85, 0xC0] (o_b38_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 194) [0x0F, 0x84, 0xB5, 0x00, 0x00, 0x00] 1 (t_b38 π))

theorem instrs_b38_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b38 place___rem_pio2_large) :=
  .cons (instr_b38_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b38 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b38 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 38) (instrs_b38 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x102b5 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b38 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 38 (b38 place___rem_pio2_large) (instrs_b38 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b38_lockstep cm _, fun x hx => hcode x (code_b38 x hx)⟩

noncomputable def instrs_b39 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 39)) (π.pc code 195) [0x41, 0xBB, 0x00, 0x00, 0x00, 0x01] (o_b39_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 196) [0x45, 0x29, 0xC3] (o_b39_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 197) [0x45, 0x89, 0x1A] (o_b39_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 198) [0x41, 0xBA, 0xFF, 0xFF, 0xFF, 0x00] (o_b39_3 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 60), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 199) [0xEB, 0x09] 1 (t_b39 π)))))

theorem instrs_b39_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b39 place___rem_pio2_large) :=
  .cons (instr_b39_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b39_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b39_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b39_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b39 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b39 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 39) (instrs_b39 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x102be 20 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b39 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 39 (b39 place___rem_pio2_large) (instrs_b39 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b39_lockstep cm _, fun x hx => hcode x (code_b39 x hx)⟩

noncomputable def instrs_b40 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 40)) (π.pc code 200) [0x45, 0x89, 0xD0] (o_b40_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 201) [0x44, 0x2B, 0x00] (o_b40_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 202) [0x44, 0x89, 0x00] 1 (t_b40 π)))

theorem instrs_b40_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b40 place___rem_pio2_large) :=
  .cons (instr_b40_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b40_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b40 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b40 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 40) (instrs_b40 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x102d2 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b40 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 40 (b40 place___rem_pio2_large) (instrs_b40 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b40_lockstep cm _, fun x hx => hcode x (code_b40 x hx)⟩

noncomputable def instrs_b41 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 41)) (π.pc code 203) [0x83, 0xC7, 0x01] (o_b41_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 204) [0x48, 0x83, 0xC0, 0x04] (o_b41_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 205) [0x41, 0x39, 0xFD] (o_b41_2 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 206) [0x7F, 0xEB] 1 (t_b41 π))))

theorem instrs_b41_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b41 place___rem_pio2_large) :=
  .cons (instr_b41_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b41 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b41 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 41) (instrs_b41 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x102db 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b41 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 41 (b41 place___rem_pio2_large) (instrs_b41 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b41_lockstep cm _, fun x hx => hcode x (code_b41 x hx)⟩

noncomputable def instrs_b42 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 42)) (π.pc code 207) [0x41, 0xB8, 0x01, 0x00, 0x00, 0x00] 1 (t_b42 π)

theorem instrs_b42_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b42 place___rem_pio2_large) :=
  .last (last_b42 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b42 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 42) (instrs_b42 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x102e7 6 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b42 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 42 (b42 place___rem_pio2_large) (instrs_b42 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b42_lockstep cm _, fun x hx => hcode x (code_b42 x hx)⟩

noncomputable def instrs_b43 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 43)) (π.pc code 208) [0x85, 0xF6] (o_b43_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 209) [0x7E, 0x12] 1 (t_b43 π))

theorem instrs_b43_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b43 place___rem_pio2_large) :=
  .cons (instr_b43_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b43 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b43 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 43) (instrs_b43 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x102ed 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b43 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 43 (b43 place___rem_pio2_large) (instrs_b43 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b43_lockstep cm _, fun x hx => hcode x (code_b43 x hx)⟩

noncomputable def instrs_b44 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 44)) (π.pc code 210) [0x83, 0xFE, 0x01] (o_b44_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 211) [0x0F, 0x84, 0x94, 0x00, 0x00, 0x00] 1 (t_b44 π))

theorem instrs_b44_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b44 place___rem_pio2_large) :=
  .cons (instr_b44_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b44 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b44 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 44) (instrs_b44 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x102f1 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b44 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 44 (b44 place___rem_pio2_large) (instrs_b44 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b44_lockstep cm _, fun x hx => hcode x (code_b44 x hx)⟩

noncomputable def instrs_b45 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 45)) (π.pc code 212) [0x83, 0xFE, 0x02] (o_b45_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 213) [0x0F, 0x84, 0x9E, 0x00, 0x00, 0x00] 1 (t_b45 π))

theorem instrs_b45_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b45 place___rem_pio2_large) :=
  .cons (instr_b45_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b45 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b45 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 45) (instrs_b45 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x102fa 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b45 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 45 (b45 place___rem_pio2_large) (instrs_b45 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b45_lockstep cm _, fun x hx => hcode x (code_b45 x hx)⟩

noncomputable def instrs_b46 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 46)) (π.pc code 214) [0x83, 0xF9, 0x02] (o_b46_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 215) [0x0F, 0x85, 0xE9, 0xFE, 0xFF, 0xFF] 1 (t_b46 π))

theorem instrs_b46_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b46 place___rem_pio2_large) :=
  .cons (instr_b46_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b46 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b46 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 46) (instrs_b46 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10303 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b46 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 46 (b46 place___rem_pio2_large) (instrs_b46 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b46_lockstep cm _, fun x hx => hcode x (code_b46 x hx)⟩

noncomputable def instrs_b47 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 47)) (π.pc code 216) [0xF2, 0x0F, 0x10, 0x35, 0xA4, 0x24, 0x00, 0x00] (o_b47_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 217) [0xF2, 0x0F, 0x5C, 0xF1] (o_b47_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 58), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 218) [0x66, 0x0F, 0x28, 0xCE] (o_b47_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 58), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 219) [0x45, 0x85, 0xC0] (o_b47_3 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 58), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 220) [0x0F, 0x84, 0xD0, 0xFE, 0xFF, 0xFF] 1 (t_b47 π)))))

theorem instrs_b47_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b47 place___rem_pio2_large) :=
  .cons (instr_b47_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b47_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b47_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b47_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b47 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b47 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 47) (instrs_b47 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1030c 25 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b47 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 47 (b47 place___rem_pio2_large) (instrs_b47 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b47_lockstep cm _, fun x hx => hcode x (code_b47 x hx)⟩

noncomputable def instrs_b48 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 48)) (π.pc code 221) [0xF2, 0x0F, 0x10, 0x05, 0x8B, 0x24, 0x00, 0x00] (o_b48_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 222) [0x89, 0xF7] (o_b48_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 223) [0x48, 0x89, 0x54, 0x24, 0x48] (o_b48_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 224) [0x89, 0x4C, 0x24, 0x44] (o_b48_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 225) [0x44, 0x89, 0x4C, 0x24, 0x18] (o_b48_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 226) [0x89, 0x34, 0x24] (o_b48_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 227) [0xF2, 0x0F, 0x11, 0x74, 0x24, 0x08] (o_b48_6 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 228) [0xE8, 0x15, 0xD7, 0xFF, 0xFF] 1 (t_b48 π))))))))

theorem instrs_b48_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b48 place___rem_pio2_large) :=
  .cons (instr_b48_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b48_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b48_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b48_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b48_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b48_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b48_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b48 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b48 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 48) (instrs_b48 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10325 38 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b48 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 48 (b48 place___rem_pio2_large) (instrs_b48 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b48_lockstep cm _, fun x hx => hcode x (code_b48 x hx)⟩

noncomputable def instrs_b49 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 49)) (π.pc code 229) [0xF2, 0x0F, 0x10, 0x4C, 0x24, 0x08] (o_b49_0 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 230) [0x48, 0x8B, 0x54, 0x24, 0x48] (o_b49_1 π)
    (.cons rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 231) [0xF2, 0x0F, 0x10, 0x25, 0x32, 0x25, 0x00, 0x00] (o_b49_2 π)
    (.cons rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 232) [0x8B, 0x4C, 0x24, 0x44] (o_b49_3 π)
    (.cons rmap%[(0, 0), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 233) [0xF2, 0x0F, 0x5C, 0xC8] (o_b49_4 π)
    (.cons rmap%[(0, 0), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 64), (25, 25), (26, 26), (27, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 234) [0x44, 0x8B, 0x4C, 0x24, 0x18] (o_b49_5 π)
    (.cons rmap%[(0, 0), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 66), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 64), (25, 25), (26, 26), (27, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 235) [0x8B, 0x34, 0x24] (o_b49_6 π)
    (.last rmap%[(0, 0), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (6, 68), (8, 8), (9, 66), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 64), (25, 25), (26, 26), (27, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 236) [0xE9, 0x82, 0xFE, 0xFF, 0xFF] 1 (t_b49 π))))))))

theorem instrs_b49_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b49 place___rem_pio2_large) :=
  .cons (instr_b49_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b49_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b49_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b49_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b49_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b49_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b49_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b49 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b49 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 49) (instrs_b49 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1034b 40 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b49 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 49 (b49 place___rem_pio2_large) (instrs_b49 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b49_lockstep cm _, fun x hx => hcode x (code_b49 x hx)⟩

noncomputable def instrs_b50 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 50)) (π.pc code 237) [0x83, 0xC7, 0x01] (o_b50_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 238) [0x48, 0x83, 0xC0, 0x04] (o_b50_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 239) [0x41, 0x39, 0xFD] (o_b50_2 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 240) [0x0F, 0x8E, 0x6A, 0xFF, 0xFF, 0xFF] 1 (t_b50 π))))

theorem instrs_b50_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b50 place___rem_pio2_large) :=
  .cons (instr_b50_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b50_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b50_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b50 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b50 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 50) (instrs_b50 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10373 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b50 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 50 (b50 place___rem_pio2_large) (instrs_b50 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b50_lockstep cm _, fun x hx => hcode x (code_b50 x hx)⟩

noncomputable def instrs_b51 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 51)) (π.pc code 241) [0x44, 0x8B, 0x00] (o_b51_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 242) [0x49, 0x89, 0xC2] (o_b51_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 243) [0xE9, 0x27, 0xFF, 0xFF, 0xFF] 1 (t_b51 π)))

theorem instrs_b51_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b51 place___rem_pio2_large) :=
  .cons (instr_b51_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b51_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b51 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b51 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 51) (instrs_b51 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10383 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b51 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 51 (b51 place___rem_pio2_large) (instrs_b51 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b51_lockstep cm _, fun x hx => hcode x (code_b51 x hx)⟩

noncomputable def instrs_b52 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 52)) (π.pc code 244) [0x41, 0x8D, 0x45, 0xFF] (o_b52_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 245) [0x48, 0x98] (o_b52_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 246) [0x81, 0x64, 0x84, 0x50, 0xFF, 0xFF, 0x7F, 0x00] (o_b52_2 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 247) [0xE9, 0x62, 0xFF, 0xFF, 0xFF] 1 (t_b52 π))))

theorem instrs_b52_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b52 place___rem_pio2_large) :=
  .cons (instr_b52_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b52_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b52_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b52 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b52 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 52) (instrs_b52 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1038e 19 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b52 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 52 (b52 place___rem_pio2_large) (instrs_b52 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b52_lockstep cm _, fun x hx => hcode x (code_b52 x hx)⟩

noncomputable def instrs_b53 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 53)) (π.pc code 248) [0x41, 0x8D, 0x45, 0xFF] (o_b53_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 249) [0x48, 0x98] (o_b53_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 250) [0x81, 0x64, 0x84, 0x50, 0xFF, 0xFF, 0x3F, 0x00] (o_b53_2 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 251) [0xE9, 0x4F, 0xFF, 0xFF, 0xFF] 1 (t_b53 π))))

theorem instrs_b53_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b53 place___rem_pio2_large) :=
  .cons (instr_b53_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b53_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b53_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b53 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b53 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 53) (instrs_b53 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x103a1 19 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b53 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 53 (b53 place___rem_pio2_large) (instrs_b53 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b53_lockstep cm _, fun x hx => hcode x (code_b53 x hx)⟩

noncomputable def instrs_b54 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 54)) (π.pc code 252) [0x41, 0x0B, 0x3C, 0x87] (o_b54_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 253) [0x41, 0x0B, 0x7C, 0x87, 0xFC] (o_b54_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 254) [0x48, 0x83, 0xE8, 0x02] 1 (t_b54 π)))

theorem instrs_b54_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b54 place___rem_pio2_large) :=
  .cons (instr_b54_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b54_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b54 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b54 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 54) (instrs_b54 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x103c0 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b54 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 54 (b54 place___rem_pio2_large) (instrs_b54 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b54_lockstep cm _, fun x hx => hcode x (code_b54 x hx)⟩

noncomputable def instrs_b55 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 55)) (π.pc code 255) [0x41, 0x39, 0xC6] (o_b55_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 256) [0x7E, 0xEE] 1 (t_b55 π))

theorem instrs_b55_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b55 place___rem_pio2_large) :=
  .cons (instr_b55_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b55 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b55 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 55) (instrs_b55 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x103cd 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b55 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 55 (b55 place___rem_pio2_large) (instrs_b55 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b55_lockstep cm _, fun x hx => hcode x (code_b55 x hx)⟩

noncomputable def instrs_b56 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 56)) (π.pc code 257) [0x85, 0xFF] (o_b56_0 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 258) [0x0F, 0x85, 0xD5, 0x00, 0x00, 0x00] 1 (t_b56 π))

theorem instrs_b56_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b56 place___rem_pio2_large) :=
  .cons (instr_b56_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b56 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b56 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 56) (instrs_b56 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x103d2 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b56 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 56 (b56 place___rem_pio2_large) (instrs_b56 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b56_lockstep cm _, fun x hx => hcode x (code_b56 x hx)⟩

noncomputable def instrs_b57 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 57)) (π.pc code 259) [0x48, 0x8B, 0x44, 0x24, 0x20] (o_b57_0 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 260) [0x41, 0xB8, 0x01, 0x00, 0x00, 0x00] (o_b57_1 π)
    (.last rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 261) [0xEB, 0x0D] 1 (t_b57 π)))

theorem instrs_b57_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b57 place___rem_pio2_large) :=
  .cons (instr_b57_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b57_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b57 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b57 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 57) (instrs_b57 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x103da 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b57 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 57 (b57 place___rem_pio2_large) (instrs_b57 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b57_lockstep cm _, fun x hx => hcode x (code_b57 x hx)⟩

noncomputable def instrs_b58 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 58)) (π.pc code 262) [0x41, 0x83, 0xC0, 0x01] 1 (t_b58 π)

theorem instrs_b58_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b58 place___rem_pio2_large) :=
  .last (last_b58 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b58 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 58) (instrs_b58 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x103f0 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b58 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 58 (b58 place___rem_pio2_large) (instrs_b58 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b58_lockstep cm _, fun x hx => hcode x (code_b58 x hx)⟩

noncomputable def instrs_b59 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 59)) (π.pc code 263) [0x8B, 0x48, 0xFC] (o_b59_0 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 264) [0x48, 0x83, 0xE8, 0x04] (o_b59_1 π)
    (.cons rmap%[(0, 57), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 265) [0x85, 0xC9] (o_b59_2 π)
    (.last rmap%[(0, 57), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 266) [0x74, 0xF1] 1 (t_b59 π))))

theorem instrs_b59_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b59 place___rem_pio2_large) :=
  .cons (instr_b59_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b59_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b59_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b59 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b59 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 59) (instrs_b59 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x103f4 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b59 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 59 (b59 place___rem_pio2_large) (instrs_b59 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b59_lockstep cm _, fun x hx => hcode x (code_b59 x hx)⟩

noncomputable def instrs_b60 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 60)) (π.pc code 267) [0x48, 0x8B, 0x44, 0x24, 0x30] (o_b60_0 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 268) [0x45, 0x01, 0xE8] (o_b60_1 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 269) [0x41, 0x83, 0xC5, 0x01] (o_b60_2 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 57), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 270) [0x4C, 0x8D, 0x1D, 0xCE, 0x36, 0x00, 0x00] (o_b60_3 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 57), (11, 61), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 271) [0x49, 0x63, 0xCD] (o_b60_4 π)
    (.cons rmap%[(0, 55), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 57), (11, 61), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 272) [0x4C, 0x8D, 0x14, 0x01] (o_b60_5 π)
    (.cons rmap%[(0, 55), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 57), (10, 65), (11, 61), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 273) [0x48, 0x8B, 0x44, 0x24, 0x10] (o_b60_6 π)
    (.cons rmap%[(0, 67), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 57), (10, 65), (11, 61), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 274) [0x4A, 0x8D, 0x3C, 0xD0] (o_b60_7 π)
    (.last rmap%[(0, 67), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 69), (8, 57), (10, 65), (11, 61), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 275) [0x8B, 0x44, 0x24, 0x1C] 1 (t_b60 π)))))))))

theorem instrs_b60_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b60 place___rem_pio2_large) :=
  .cons (instr_b60_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b60_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b60_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b60_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b60_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b60_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b60_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b60_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b60 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b60 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 60) (instrs_b60 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x103ff 39 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b60 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 60 (b60 place___rem_pio2_large) (instrs_b60 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b60_lockstep cm _, fun x hx => hcode x (code_b60 x hx)⟩

noncomputable def instrs_b61 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 61)) (π.pc code 276) [0x44, 0x01, 0xE8] (o_b61_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 277) [0x48, 0x98] (o_b61_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 278) [0x48, 0x29, 0xD0] (o_b61_2 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 279) [0x4D, 0x8D, 0x0C, 0x83] (o_b61_3 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 280) [0x48, 0x8B, 0x44, 0x24, 0x28] (o_b61_4 π)
    (.cons rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 281) [0x48, 0x01, 0xC2] (o_b61_5 π)
    (.cons rmap%[(0, 63), (1, 1), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 282) [0x49, 0x29, 0xD2] (o_b61_6 π)
    (.last rmap%[(0, 63), (1, 1), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 61), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 283) [0xEB, 0x29] 1 (t_b61 π))))))))

theorem instrs_b61_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b61 place___rem_pio2_large) :=
  .cons (instr_b61_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b61_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b61_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b61_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b61_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b61_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b61_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b61 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b61 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 61) (instrs_b61 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10426 25 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b61 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 61 (b61 place___rem_pio2_large) (instrs_b61 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b61_lockstep cm _, fun x hx => hcode x (code_b61 x hx)⟩

noncomputable def instrs_b62 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 62)) (π.pc code 284) [0xF2, 0x0F, 0x10, 0x44, 0xC5, 0x00] (o_b62_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 285) [0xF2, 0x0F, 0x59, 0x02] (o_b62_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 286) [0x48, 0x83, 0xC0, 0x01] (o_b62_2 π)
    (.cons rmap%[(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 287) [0x48, 0x83, 0xEA, 0x08] (o_b62_3 π)
    (.last rmap%[(0, 60), (1, 1), (2, 62), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 288) [0xF2, 0x0F, 0x58, 0xC8] 1 (t_b62 π)))))

theorem instrs_b62_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b62 place___rem_pio2_large) :=
  .cons (instr_b62_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b62_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b62_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b62_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b62 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b62 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 62) (instrs_b62 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10440 22 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b62 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 62 (b62 place___rem_pio2_large) (instrs_b62 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b62_lockstep cm _, fun x hx => hcode x (code_b62 x hx)⟩

noncomputable def instrs_b63 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 63)) (π.pc code 289) [0x39, 0xC3] (o_b63_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 290) [0x7D, 0xE6] 1 (t_b63 π))

theorem instrs_b63_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b63 place___rem_pio2_large) :=
  .cons (instr_b63_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b63 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b63 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 63) (instrs_b63 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10456 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b63 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 63 (b63 place___rem_pio2_large) (instrs_b63 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b63_lockstep cm _, fun x hx => hcode x (code_b63 x hx)⟩

noncomputable def instrs_b64 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 64)) (π.pc code 291) [0xF2, 0x41, 0x0F, 0x11, 0x0C, 0xCC] (o_b64_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 292) [0x48, 0x83, 0xC7, 0x08] (o_b64_1 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 293) [0x48, 0x83, 0xC1, 0x01] 1 (t_b64 π)))

theorem instrs_b64_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b64 place___rem_pio2_large) :=
  .cons (instr_b64_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b64_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b64 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b64 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 64) (instrs_b64 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1045a 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b64 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 64 (b64 place___rem_pio2_large) (instrs_b64 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b64_lockstep cm _, fun x hx => hcode x (code_b64 x hx)⟩

noncomputable def instrs_b65 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 65)) (π.pc code 294) [0x41, 0x39, 0xC8] (o_b65_0 π)
    (.last rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 295) [0x7C, 0x1C] 1 (t_b65 π))

theorem instrs_b65_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b65 place___rem_pio2_large) :=
  .cons (instr_b65_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b65 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b65 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 65) (instrs_b65 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10468 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b65 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 65 (b65 place___rem_pio2_large) (instrs_b65 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b65_lockstep cm _, fun x hx => hcode x (code_b65 x hx)⟩

noncomputable def instrs_b66 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 66)) (π.pc code 296) [0x66, 0x0F, 0xEF, 0xC0] (o_b66_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 297) [0x48, 0x89, 0xFA] (o_b66_1 π)
    (.cons rmap%[(1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 298) [0x66, 0x0F, 0xEF, 0xC9] (o_b66_2 π)
    (.cons rmap%[(1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 55), (24, 59), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 299) [0x31, 0xC0] (o_b66_3 π)
    (.cons rmap%[(0, 61), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 55), (24, 59), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 300) [0xF2, 0x41, 0x0F, 0x2A, 0x44, 0x89, 0xFC] (o_b66_4 π)
    (.cons rmap%[(0, 61), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 64), (24, 59), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 301) [0xF2, 0x42, 0x0F, 0x11, 0x04, 0xD7] (o_b66_5 π)
    (.last rmap%[(0, 61), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 64), (24, 59), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 302) [0xEB, 0xCD] 1 (t_b66 π)))))))

theorem instrs_b66_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b66 place___rem_pio2_large) :=
  .cons (instr_b66_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b66_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b66_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b66_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b66_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b66_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b66 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b66 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 66) (instrs_b66 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1046d 28 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b66 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 66 (b66 place___rem_pio2_large) (instrs_b66 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b66_lockstep cm _, fun x hx => hcode x (code_b66 x hx)⟩

noncomputable def instrs_b67 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 67)) (π.pc code 303) [0x45, 0x89, 0xC5] 1 (t_b67 π)

theorem instrs_b67_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b67 place___rem_pio2_large) :=
  .last (last_b67 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b67 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 67) (instrs_b67 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10489 3 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b67 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 67 (b67 place___rem_pio2_large) (instrs_b67 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b67_lockstep cm _, fun x hx => hcode x (code_b67 x hx)⟩

noncomputable def instrs_b68 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 68)) (π.pc code 304) [0x49, 0x63, 0xD5] (o_b68_0 π)
    (.cons rmap%[(2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 305) [0xF2, 0x0F, 0x10, 0x1D, 0x01, 0x24, 0x00, 0x00] (o_b68_1 π)
    (.cons rmap%[(2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 57), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 306) [0x4C, 0x89, 0xFF] (o_b68_2 π)
    (.cons rmap%[(2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 57), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 307) [0x44, 0x89, 0xE9] (o_b68_3 π)
    (.cons rmap%[(1, 61), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 57), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 308) [0xF2, 0x0F, 0x10, 0x84, 0xD4, 0xE0, 0x01, 0x00, 0x00] (o_b68_4 π)
    (.cons rmap%[(1, 61), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 24), (25, 25), (26, 57), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 309) [0x49, 0x8D, 0x04, 0xD4] (o_b68_5 π)
    (.last rmap%[(0, 65), (1, 61), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 24), (25, 25), (26, 57), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 310) [0xE9, 0xA4, 0xFC, 0xFF, 0xFF] 1 (t_b68 π)))))))

theorem instrs_b68_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b68 place___rem_pio2_large) :=
  .cons (instr_b68_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b68_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b68_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b68_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b68_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b68_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b68 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b68 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 68) (instrs_b68 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1048c 35 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b68 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 68 (b68 place___rem_pio2_large) (instrs_b68 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b68_lockstep cm _, fun x hx => hcode x (code_b68 x hx)⟩

noncomputable def instrs_b69 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 69)) (π.pc code 311) [0x45, 0x89, 0xC5] (o_b69_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 312) [0x83, 0xEE, 0x18] (o_b69_1 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 313) [0x49, 0x8D, 0x04, 0x97] (o_b69_2 π)
    (.last rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 314) [0xEB, 0x07] 1 (t_b69 π))))

theorem instrs_b69_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b69 place___rem_pio2_large) :=
  .cons (instr_b69_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b69_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b69_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b69 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b69 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 69) (instrs_b69 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x104af 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b69 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 69 (b69 place___rem_pio2_large) (instrs_b69 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b69_lockstep cm _, fun x hx => hcode x (code_b69 x hx)⟩

noncomputable def instrs_b70 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 70)) (π.pc code 315) [0x41, 0x83, 0xED, 0x01] (o_b70_0 π)
    (.last rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 316) [0x83, 0xEE, 0x18] 1 (t_b70 π))

theorem instrs_b70_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b70 place___rem_pio2_large) :=
  .cons (instr_b70_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b70 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b70 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 70) (instrs_b70 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x104bb 7 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b70 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 70 (b70 place___rem_pio2_large) (instrs_b70 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b70_lockstep cm _, fun x hx => hcode x (code_b70 x hx)⟩

noncomputable def instrs_b71 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 71)) (π.pc code 317) [0x8B, 0x50, 0xFC] (o_b71_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 318) [0x48, 0x83, 0xE8, 0x04] (o_b71_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 319) [0x85, 0xD2] (o_b71_2 π)
    (.last rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 320) [0x74, 0xEE] 1 (t_b71 π))))

theorem instrs_b71_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b71 place___rem_pio2_large) :=
  .cons (instr_b71_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b71_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b71_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b71 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b71 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 71) (instrs_b71 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x104c2 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b71 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 71 (b71 place___rem_pio2_large) (instrs_b71 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b71_lockstep cm _, fun x hx => hcode x (code_b71 x hx)⟩

noncomputable def instrs_b72 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 72)) (π.pc code 321) [0xF2, 0x0F, 0x10, 0x05, 0xE3, 0x22, 0x00, 0x00] (o_b72_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 322) [0x89, 0xF7] (o_b72_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 323) [0x89, 0x4C, 0x24, 0x18] (o_b72_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 324) [0x44, 0x89, 0x0C, 0x24] (o_b72_3 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 325) [0xE8, 0x7C, 0xD5, 0xFF, 0xFF] 1 (t_b72 π)))))

theorem instrs_b72_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b72 place___rem_pio2_large) :=
  .cons (instr_b72_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b72_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b72_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b72_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b72 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b72 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 72) (instrs_b72 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x104cd 23 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b72 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 72 (b72 place___rem_pio2_large) (instrs_b72 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b72_lockstep cm _, fun x hx => hcode x (code_b72 x hx)⟩

noncomputable def instrs_b73 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 73)) (π.pc code 326) [0x49, 0x63, 0xFD] (o_b73_0 π)
    (.cons rmap%[(4, 4), (7, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 327) [0x44, 0x8B, 0x0C, 0x24] (o_b73_1 π)
    (.cons rmap%[(4, 4), (7, 55), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 328) [0x8B, 0x4C, 0x24, 0x18] (o_b73_2 π)
    (.cons rmap%[(1, 59), (4, 4), (7, 55), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 329) [0xF2, 0x0F, 0x10, 0x15, 0x99, 0x23, 0x00, 0x00] (o_b73_3 π)
    (.cons rmap%[(1, 59), (4, 4), (7, 55), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 330) [0x66, 0x0F, 0x28, 0xC8] (o_b73_4 π)
    (.cons rmap%[(1, 59), (4, 4), (7, 55), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 331) [0x48, 0x89, 0xF8] (o_b73_5 π)
    (.last rmap%[(0, 65), (1, 59), (4, 4), (7, 55), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 332) [0xE9, 0xB9, 0x00, 0x00, 0x00] 1 (t_b73 π)))))))

theorem instrs_b73_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b73 place___rem_pio2_large) :=
  .cons (instr_b73_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b73_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b73_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b73_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b73_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b73_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b73 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b73 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 73) (instrs_b73 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x104e4 31 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b73 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 73 (b73 place___rem_pio2_large) (instrs_b73 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b73_lockstep cm _, fun x hx => hcode x (code_b73 x hx)⟩

noncomputable def instrs_b74 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 74)) (π.pc code 333) [0x89, 0xF7] (o_b74_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 334) [0x66, 0x0F, 0x28, 0xC1] (o_b74_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 335) [0x48, 0x89, 0x54, 0x24, 0x10] (o_b74_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 336) [0xF7, 0xDF] (o_b74_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 337) [0x89, 0x4C, 0x24, 0x08] (o_b74_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 338) [0x44, 0x89, 0x4C, 0x24, 0x18] (o_b74_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 339) [0x89, 0x34, 0x24] (o_b74_6 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 340) [0xE8, 0x3F, 0xD5, 0xFF, 0xFF] 1 (t_b74 π))))))))

theorem instrs_b74_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b74 place___rem_pio2_large) :=
  .cons (instr_b74_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b74_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b74_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b74_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b74_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b74_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b74_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b74 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b74 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 74) (instrs_b74 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10503 30 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b74 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 74 (b74 place___rem_pio2_large) (instrs_b74 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b74_lockstep cm _, fun x hx => hcode x (code_b74 x hx)⟩

noncomputable def instrs_b75 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 75)) (π.pc code 341) [0xF2, 0x0F, 0x10, 0x1D, 0x6F, 0x23, 0x00, 0x00] (o_b75_0 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 342) [0x8B, 0x34, 0x24] (o_b75_1 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 343) [0x44, 0x8B, 0x4C, 0x24, 0x18] (o_b75_2 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 344) [0x8B, 0x4C, 0x24, 0x08] (o_b75_3 π)
    (.cons rmap%[(1, 61), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 345) [0x66, 0x0F, 0x2F, 0xC3] (o_b75_4 π)
    (.cons rmap%[(1, 61), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 346) [0x48, 0x8B, 0x54, 0x24, 0x10] (o_b75_5 π)
    (.last rmap%[(1, 61), (2, 66), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 347) [0x72, 0x3A] 1 (t_b75 π)))))))

theorem instrs_b75_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b75 place___rem_pio2_large) :=
  .cons (instr_b75_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b75_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b75_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b75_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b75_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b75_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b75 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b75 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 75) (instrs_b75 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10521 31 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b75 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 75 (b75 place___rem_pio2_large) (instrs_b75 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b75_lockstep cm _, fun x hx => hcode x (code_b75 x hx)⟩

noncomputable def instrs_b76 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 76)) (π.pc code 348) [0xF2, 0x0F, 0x10, 0x15, 0x48, 0x23, 0x00, 0x00] (o_b76_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 349) [0x66, 0x0F, 0xEF, 0xC9] (o_b76_1 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 57), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 350) [0x41, 0x83, 0xC5, 0x01] (o_b76_2 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 57), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 351) [0x83, 0xC6, 0x18] (o_b76_3 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 57), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 352) [0xF2, 0x0F, 0x59, 0xD0] (o_b76_4 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 57), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 353) [0xF2, 0x0F, 0x2C, 0xC2] (o_b76_5 π)
    (.cons rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 57), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 354) [0xF2, 0x0F, 0x2A, 0xC8] (o_b76_6 π)
    (.cons rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 70), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 355) [0xF2, 0x0F, 0x59, 0xCB] (o_b76_7 π)
    (.cons rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 73), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 356) [0xF2, 0x0F, 0x5C, 0xC1] (o_b76_8 π)
    (.cons rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 76), (24, 73), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 357) [0x66, 0x0F, 0x14, 0xC2] (o_b76_9 π)
    (.cons rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 78), (24, 73), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 358) [0x66, 0x0F, 0xE6, 0xC0] (o_b76_10 π)
    (.cons rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 81), (24, 73), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 359) [0x66, 0x0F, 0xD6, 0x44, 0x94, 0x50] (o_b76_11 π)
    (.last rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 81), (24, 73), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 360) [0xE9, 0x53, 0xFF, 0xFF, 0xFF] 1 (t_b76 π)))))))))))))

theorem instrs_b76_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b76 place___rem_pio2_large) :=
  .cons (instr_b76_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b76_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b76_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b76_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b76_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b76_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b76_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b76_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b76_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b76_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b76_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b76_11 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b76 cm blockCode) (List.cons_ne_nil _ _)))))))))))))

theorem code_b76 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 76) (instrs_b76 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10540 58 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b76 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 76 (b76 place___rem_pio2_large) (instrs_b76 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b76_lockstep cm _, fun x hx => hcode x (code_b76 x hx)⟩

noncomputable def instrs_b77 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 77)) (π.pc code 361) [0xF2, 0x0F, 0x2C, 0xC0] (o_b77_0 π)
    (.cons rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 362) [0x89, 0x44, 0x94, 0x50] (o_b77_1 π)
    (.last rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 363) [0xE9, 0x46, 0xFF, 0xFF, 0xFF] 1 (t_b77 π)))

theorem instrs_b77_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b77 place___rem_pio2_large) :=
  .cons (instr_b77_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b77_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b77 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b77 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 77) (instrs_b77 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1057a 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b77 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 77 (b77 place___rem_pio2_large) (instrs_b77 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b77_lockstep cm _, fun x hx => hcode x (code_b77 x hx)⟩

noncomputable def instrs_b78 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 78)) (π.pc code 364) [0x66, 0x0F, 0xEF, 0xC0] (o_b78_0 π)
    (.cons rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 365) [0xF2, 0x41, 0x0F, 0x2A, 0x04, 0x87] (o_b78_1 π)
    (.cons rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 366) [0xF2, 0x0F, 0x59, 0xC1] (o_b78_2 π)
    (.cons rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 367) [0xF2, 0x0F, 0x59, 0xCA] (o_b78_3 π)
    (.cons rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 64), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 368) [0xF2, 0x41, 0x0F, 0x11, 0x04, 0xC4] (o_b78_4 π)
    (.last rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 64), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 369) [0x48, 0x83, 0xE8, 0x01] 1 (t_b78 π))))))

theorem instrs_b78_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b78 place___rem_pio2_large) :=
  .cons (instr_b78_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b78_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b78_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b78_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b78_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b78 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b78 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 78) (instrs_b78 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x105a0 28 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b78 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 78 (b78 place___rem_pio2_large) (instrs_b78 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b78_lockstep cm _, fun x hx => hcode x (code_b78 x hx)⟩

noncomputable def instrs_b79 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 79)) (π.pc code 370) [0x85, 0xC0] (o_b79_0 π)
    (.last rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 371) [0x79, 0xE0] 1 (t_b79 π))

theorem instrs_b79_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b79 place___rem_pio2_large) :=
  .cons (instr_b79_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b79 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b79 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 79) (instrs_b79 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x105bc 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b79 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 79 (b79 place___rem_pio2_large) (instrs_b79 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b79_lockstep cm _, fun x hx => hcode x (code_b79 x hx)⟩

noncomputable def instrs_b80 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 80)) (π.pc code 372) [0x4C, 0x8D, 0x14, 0xFD, 0x00, 0x00, 0x00, 0x00] (o_b80_0 π)
    (.cons rmap%[(1, 1), (4, 4), (7, 7), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 373) [0x45, 0x89, 0xE8] (o_b80_1 π)
    (.cons rmap%[(1, 1), (4, 4), (7, 7), (8, 57), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 374) [0x31, 0xD2] (o_b80_2 π)
    (.cons rmap%[(1, 1), (2, 59), (4, 4), (7, 7), (8, 57), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 375) [0x4D, 0x01, 0xD4] (o_b80_3 π)
    (.cons rmap%[(1, 1), (2, 59), (4, 4), (7, 7), (8, 57), (9, 9), (10, 55), (11, 11), (12, 61), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 376) [0x48, 0x8D, 0x35, 0xC9, 0x34, 0x00, 0x00] (o_b80_4 π)
    (.last rmap%[(1, 1), (2, 59), (4, 4), (6, 63), (7, 7), (8, 57), (9, 9), (10, 55), (11, 11), (12, 61), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 377) [0xEB, 0x38] 1 (t_b80 π))))))

theorem instrs_b80_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b80 place___rem_pio2_large) :=
  .cons (instr_b80_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b80_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b80_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b80_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b80_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b80 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b80 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 80) (instrs_b80 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x105c0 25 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b80 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 80 (b80 place___rem_pio2_large) (instrs_b80 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b80_lockstep cm _, fun x hx => hcode x (code_b80 x hx)⟩

noncomputable def instrs_b81 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 81)) (π.pc code 378) [0xF2, 0x0F, 0x10, 0x04, 0xC6] (o_b81_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 379) [0xF2, 0x41, 0x0F, 0x59, 0x04, 0xC4] (o_b81_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 380) [0x48, 0x83, 0xC0, 0x01] (o_b81_2 π)
    (.last rmap%[(0, 60), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 381) [0xF2, 0x0F, 0x58, 0xC8] 1 (t_b81 π))))

theorem instrs_b81_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b81 place___rem_pio2_large) :=
  .cons (instr_b81_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b81_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b81_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b81 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b81 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 81) (instrs_b81 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x105e0 19 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b81 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 81 (b81 place___rem_pio2_large) (instrs_b81 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b81_lockstep cm _, fun x hx => hcode x (code_b81 x hx)⟩

noncomputable def instrs_b82 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 82)) (π.pc code 382) [0x41, 0x39, 0xC6] (o_b82_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 383) [0x7C, 0x04] 1 (t_b82 π))

theorem instrs_b82_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b82 place___rem_pio2_large) :=
  .cons (instr_b82_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b82 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b82 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 82) (instrs_b82 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x105f3 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b82 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 82 (b82 place___rem_pio2_large) (instrs_b82 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b82_lockstep cm _, fun x hx => hcode x (code_b82 x hx)⟩

noncomputable def instrs_b83 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 83)) (π.pc code 384) [0x39, 0xD0] (o_b83_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 385) [0x7E, 0xE4] 1 (t_b83 π))

theorem instrs_b83_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b83 place___rem_pio2_large) :=
  .cons (instr_b83_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b83 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b83 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 83) (instrs_b83 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x105f8 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b83 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 83 (b83 place___rem_pio2_large) (instrs_b83 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b83_lockstep cm _, fun x hx => hcode x (code_b83 x hx)⟩

noncomputable def instrs_b84 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 84)) (π.pc code 386) [0xF2, 0x0F, 0x11, 0x8C, 0xD4, 0x40, 0x01, 0x00, 0x00] (o_b84_0 π)
    (.cons rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 387) [0x41, 0x83, 0xE8, 0x01] (o_b84_1 π)
    (.cons rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 56), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 388) [0x48, 0x83, 0xC2, 0x01] (o_b84_2 π)
    (.last rmap%[(1, 1), (2, 58), (4, 4), (6, 6), (7, 7), (8, 56), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 389) [0x49, 0x83, 0xEC, 0x08] 1 (t_b84 π))))

theorem instrs_b84_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b84 place___rem_pio2_large) :=
  .cons (instr_b84_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b84_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b84_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b84 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b84 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 84) (instrs_b84 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x105fc 21 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b84 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 84 (b84 place___rem_pio2_large) (instrs_b84 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b84_lockstep cm _, fun x hx => hcode x (code_b84 x hx)⟩

noncomputable def instrs_b85 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 85)) (π.pc code 390) [0x45, 0x85, 0xC0] (o_b85_0 π)
    (.last rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 391) [0x78, 0x08] 1 (t_b85 π))

theorem instrs_b85_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b85 place___rem_pio2_large) :=
  .cons (instr_b85_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b85 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b85 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 85) (instrs_b85 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10611 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b85 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 85 (b85 place___rem_pio2_large) (instrs_b85 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b85_lockstep cm _, fun x hx => hcode x (code_b85 x hx)⟩

noncomputable def instrs_b86 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 86)) (π.pc code 392) [0x31, 0xC0] (o_b86_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 393) [0x66, 0x0F, 0xEF, 0xC9] (o_b86_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 394) [0xEB, 0xD5] 1 (t_b86 π)))

theorem instrs_b86_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b86 place___rem_pio2_large) :=
  .cons (instr_b86_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b86_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b86 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b86 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 86) (instrs_b86 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10616 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b86 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 86 (b86 place___rem_pio2_large) (instrs_b86 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b86_lockstep cm _, fun x hx => hcode x (code_b86 x hx)⟩

noncomputable def instrs_b87 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 87)) (π.pc code 395) [0x8B, 0x44, 0x24, 0x40] (o_b87_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 396) [0x83, 0xF8, 0x02] (o_b87_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 397) [0x7F, 0x18] 1 (t_b87 π)))

theorem instrs_b87_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b87 place___rem_pio2_large) :=
  .cons (instr_b87_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b87_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b87 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b87 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 87) (instrs_b87 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1061e 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b87 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 87 (b87 place___rem_pio2_large) (instrs_b87 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b87_lockstep cm _, fun x hx => hcode x (code_b87 x hx)⟩

noncomputable def instrs_b88 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 88)) (π.pc code 398) [0x85, 0xC0] (o_b88_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 399) [0x0F, 0x8F, 0xA7, 0x00, 0x00, 0x00] 1 (t_b88 π))

theorem instrs_b88_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b88 place___rem_pio2_large) :=
  .cons (instr_b88_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b88 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b88 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 88) (instrs_b88 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10627 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b88 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 88 (b88 place___rem_pio2_large) (instrs_b88 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b88_lockstep cm _, fun x hx => hcode x (code_b88 x hx)⟩

noncomputable def instrs_b89 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 89)) (π.pc code 400) [0x66, 0x0F, 0xEF, 0xC0] (o_b89_0 π)
    (.cons rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 19), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 401) [0x48, 0x8D, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00] (o_b89_1 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 19), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 402) [0x74, 0x29] 1 (t_b89 π)))

theorem instrs_b89_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b89 place___rem_pio2_large) :=
  .cons (instr_b89_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b89_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b89 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b89 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 89) (instrs_b89 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1062f 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b89 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 89 (b89 place___rem_pio2_large) (instrs_b89 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b89_lockstep cm _, fun x hx => hcode x (code_b89 x hx)⟩

noncomputable def instrs_b90 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 90)) (π.pc code 403) [0xEB, 0x40] 1 (t_b90 π)

theorem instrs_b90_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b90 place___rem_pio2_large) :=
  .last (last_b90 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b90 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 90) (instrs_b90 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1063d 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b90 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 90 (b90 place___rem_pio2_large) (instrs_b90 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b90_lockstep cm _, fun x hx => hcode x (code_b90 x hx)⟩

noncomputable def instrs_b91 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 91)) (π.pc code 404) [0x83, 0x7C, 0x24, 0x40, 0x03] (o_b91_0 π)
    (.last rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 405) [0x75, 0x39] 1 (t_b91 π))

theorem instrs_b91_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b91 place___rem_pio2_large) :=
  .cons (instr_b91_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b91 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b91 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 91) (instrs_b91 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1063f 7 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b91 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 91 (b91 place___rem_pio2_large) (instrs_b91 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b91_lockstep cm _, fun x hx => hcode x (code_b91 x hx)⟩

noncomputable def instrs_b92 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 92)) (π.pc code 406) [0x4C, 0x8D, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00] (o_b92_0 π)
    (.cons rmap%[(1, 1), (4, 4), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 407) [0x44, 0x89, 0xEE] (o_b92_1 π)
    (.cons rmap%[(1, 1), (4, 4), (6, 57), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 408) [0x4B, 0x8D, 0x04, 0x10] (o_b92_2 π)
    (.cons rmap%[(0, 59), (1, 1), (4, 4), (6, 57), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 409) [0x48, 0x89, 0xC2] (o_b92_3 π)
    (.last rmap%[(0, 59), (1, 1), (2, 61), (4, 4), (6, 57), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 410) [0xE9, 0xD5, 0x00, 0x00, 0x00] 1 (t_b92 π)))))

theorem instrs_b92_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b92 place___rem_pio2_large) :=
  .cons (instr_b92_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b92_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b92_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b92_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b92 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b92 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 92) (instrs_b92 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10646 23 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b92 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 92 (b92 place___rem_pio2_large) (instrs_b92 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b92_lockstep cm _, fun x hx => hcode x (code_b92 x hx)⟩

noncomputable def instrs_b93 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 93)) (π.pc code 411) [0xF2, 0x0F, 0x58, 0x04, 0xF8] (o_b93_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 412) [0x48, 0x83, 0xEF, 0x01] 1 (t_b93 π))

theorem instrs_b93_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b93 place___rem_pio2_large) :=
  .cons (instr_b93_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b93 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b93 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 93) (instrs_b93 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1065d 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b93 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 93 (b93 place___rem_pio2_large) (instrs_b93 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b93_lockstep cm _, fun x hx => hcode x (code_b93 x hx)⟩

noncomputable def instrs_b94 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 94)) (π.pc code 413) [0x85, 0xFF] (o_b94_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 414) [0x79, 0xF3] 1 (t_b94 π))

theorem instrs_b94_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b94 place___rem_pio2_large) :=
  .cons (instr_b94_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b94 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b94 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 94) (instrs_b94 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10666 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b94 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 94 (b94 place___rem_pio2_large) (instrs_b94 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b94_lockstep cm _, fun x hx => hcode x (code_b94 x hx)⟩

noncomputable def instrs_b95 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 95)) (π.pc code 415) [0x85, 0xC9] (o_b95_0 π)
    (.last rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 416) [0x74, 0x08] 1 (t_b95 π))

theorem instrs_b95_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b95 place___rem_pio2_large) :=
  .cons (instr_b95_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b95 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b95 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 95) (instrs_b95 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1066a 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b95 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 95 (b95 place___rem_pio2_large) (instrs_b95 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b95_lockstep cm _, fun x hx => hcode x (code_b95 x hx)⟩

noncomputable def instrs_b96 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 96)) (π.pc code 417) [0x66, 0x0F, 0x57, 0x05, 0x9A, 0x20, 0x00, 0x00] 1 (t_b96 π)

theorem instrs_b96_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b96 place___rem_pio2_large) :=
  .last (last_b96 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b96 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 96) (instrs_b96 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1066e 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b96 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 96 (b96 place___rem_pio2_large) (instrs_b96 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b96_lockstep cm _, fun x hx => hcode x (code_b96 x hx)⟩

noncomputable def instrs_b97 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 97)) (π.pc code 418) [0x48, 0x8B, 0x44, 0x24, 0x38] (o_b97_0 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 419) [0xF2, 0x0F, 0x11, 0x00] 1 (t_b97 π))

theorem instrs_b97_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b97 place___rem_pio2_large) :=
  .cons (instr_b97_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b97 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b97 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 97) (instrs_b97 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10676 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b97 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 97 (b97 place___rem_pio2_large) (instrs_b97 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b97_lockstep cm _, fun x hx => hcode x (code_b97 x hx)⟩

noncomputable def instrs_b98 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 98)) (π.pc code 420) [0x48, 0x81, 0xC4, 0x88, 0x02, 0x00, 0x00] (o_b98_0 π)
    (.cons rmap%[(1, 1), (2, 2), (4, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 421) [0x44, 0x89, 0xC8] (o_b98_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (4, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 422) [0x5B] (o_b98_2 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 423) [0x83, 0xE0, 0x07] (o_b98_3 π)
    (.cons rmap%[(0, 62), (1, 1), (2, 2), (3, 59), (4, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 424) [0x5D] (o_b98_4 π)
    (.cons rmap%[(0, 62), (1, 1), (2, 2), (3, 59), (4, 65), (5, 64), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 425) [0x41, 0x5C] (o_b98_5 π)
    (.cons rmap%[(0, 62), (1, 1), (2, 2), (3, 59), (4, 68), (5, 64), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 426) [0x41, 0x5D] (o_b98_6 π)
    (.cons rmap%[(0, 62), (1, 1), (2, 2), (3, 59), (4, 71), (5, 64), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 67), (13, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 427) [0x41, 0x5E] (o_b98_7 π)
    (.cons rmap%[(0, 62), (1, 1), (2, 2), (3, 59), (4, 74), (5, 64), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 67), (13, 70), (14, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 428) [0x41, 0x5F] (o_b98_8 π)
    (.last rmap%[(0, 62), (1, 1), (2, 2), (3, 59), (4, 77), (5, 64), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 67), (13, 70), (14, 73), (15, 76), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 429) [0xC3] 1 (t_b98 π))))))))))

theorem instrs_b98_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b98 place___rem_pio2_large) :=
  .cons (instr_b98_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b98_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b98_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b98_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b98_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b98_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b98_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b98_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b98_8 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b98 cm blockCode) (List.cons_ne_nil _ _))))))))))

theorem code_b98 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 98) (instrs_b98 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1067f 24 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b98 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 98 (b98 place___rem_pio2_large) (instrs_b98 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b98_lockstep cm _, fun x hx => hcode x (code_b98 x hx)⟩

noncomputable def instrs_b99 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 99)) (π.pc code 430) [0xF2, 0x0F, 0x58, 0x0C, 0xF8] (o_b99_0 π)
    (.last rmap%[(0, 0), (1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 431) [0x48, 0x83, 0xEF, 0x01] 1 (t_b99 π))

theorem instrs_b99_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b99 place___rem_pio2_large) :=
  .cons (instr_b99_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b99 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b99 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 99) (instrs_b99 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10697 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b99 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 99 (b99 place___rem_pio2_large) (instrs_b99 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b99_lockstep cm _, fun x hx => hcode x (code_b99 x hx)⟩

noncomputable def instrs_b100 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 100)) (π.pc code 432) [0x85, 0xFF] (o_b100_0 π)
    (.last rmap%[(0, 0), (1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (20, 55), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 433) [0x79, 0xF3] 1 (t_b100 π))

theorem instrs_b100_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b100 place___rem_pio2_large) :=
  .cons (instr_b100_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b100 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b100 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 100) (instrs_b100 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x106a0 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b100 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 100 (b100 place___rem_pio2_large) (instrs_b100 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b100_lockstep cm _, fun x hx => hcode x (code_b100 x hx)⟩

noncomputable def instrs_b101 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 101)) (π.pc code 434) [0x66, 0x0F, 0x28, 0xC1] (o_b101_0 π)
    (.cons rmap%[(1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 435) [0x85, 0xC9] (o_b101_1 π)
    (.last rmap%[(1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 57), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 436) [0x74, 0x08] 1 (t_b101 π)))

theorem instrs_b101_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b101 place___rem_pio2_large) :=
  .cons (instr_b101_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b101_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b101 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b101 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 101) (instrs_b101 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x106a4 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b101 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 101 (b101 place___rem_pio2_large) (instrs_b101 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b101_lockstep cm _, fun x hx => hcode x (code_b101 x hx)⟩

noncomputable def instrs_b102 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 102)) (π.pc code 437) [0x66, 0x0F, 0x57, 0x05, 0x5C, 0x20, 0x00, 0x00] 1 (t_b102 π)

theorem instrs_b102_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b102 place___rem_pio2_large) :=
  .last (last_b102 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b102 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 102) (instrs_b102 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x106ac 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b102 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 102 (b102 place___rem_pio2_large) (instrs_b102 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b102_lockstep cm _, fun x hx => hcode x (code_b102 x hx)⟩

noncomputable def instrs_b103 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 103)) (π.pc code 438) [0x48, 0x8B, 0x44, 0x24, 0x38] (o_b103_0 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 439) [0x48, 0x8D, 0x94, 0x24, 0x40, 0x01, 0x00, 0x00] (o_b103_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 57), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 440) [0xF2, 0x0F, 0x11, 0x00] (o_b103_2 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 57), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 441) [0x31, 0xC0] (o_b103_3 π)
    (.cons rmap%[(0, 60), (1, 1), (2, 57), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 442) [0xF2, 0x0F, 0x10, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00] (o_b103_4 π)
    (.cons rmap%[(0, 60), (1, 1), (2, 57), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 443) [0xF2, 0x0F, 0x5C, 0xC1] (o_b103_5 π)
    (.last rmap%[(0, 60), (1, 1), (2, 57), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 65), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 444) [0xEB, 0x13] 1 (t_b103 π)))))))

theorem instrs_b103_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b103 place___rem_pio2_large) :=
  .cons (instr_b103_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b103_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b103_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b103_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b103_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b103_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b103 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b103 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 103) (instrs_b103 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x106b4 34 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b103 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 103 (b103 place___rem_pio2_large) (instrs_b103 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b103_lockstep cm _, fun x hx => hcode x (code_b103 x hx)⟩

noncomputable def instrs_b104 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 104)) (π.pc code 445) [0x66, 0x0F, 0xEF, 0xC9] (o_b104_0 π)
    (.cons rmap%[(1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 446) [0x48, 0x8D, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00] (o_b104_1 π)
    (.last rmap%[(0, 57), (1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 447) [0xEB, 0xBC] 1 (t_b104 π)))

theorem instrs_b104_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b104 place___rem_pio2_large) :=
  .cons (instr_b104_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b104_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b104 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b104 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 104) (instrs_b104 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x106d6 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b104 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 104 (b104 place___rem_pio2_large) (instrs_b104 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b104_lockstep cm _, fun x hx => hcode x (code_b104 x hx)⟩

noncomputable def instrs_b105 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 105)) (π.pc code 448) [0xF2, 0x0F, 0x58, 0x04, 0xC2] 1 (t_b105 π)

theorem instrs_b105_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b105 place___rem_pio2_large) :=
  .last (last_b105 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b105 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 105) (instrs_b105 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x106e4 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b105 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 105 (b105 place___rem_pio2_large) (instrs_b105 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b105_lockstep cm _, fun x hx => hcode x (code_b105 x hx)⟩

noncomputable def instrs_b106 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 106)) (π.pc code 449) [0x48, 0x83, 0xC0, 0x01] (o_b106_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 450) [0x41, 0x39, 0xC5] (o_b106_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (20, 57), (21, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 451) [0x7D, 0xF2] 1 (t_b106 π)))

theorem instrs_b106_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b106 place___rem_pio2_large) :=
  .cons (instr_b106_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b106_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b106 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b106 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 106) (instrs_b106 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x106e9 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b106 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 106 (b106 place___rem_pio2_large) (instrs_b106 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b106_lockstep cm _, fun x hx => hcode x (code_b106 x hx)⟩

noncomputable def instrs_b107 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 107)) (π.pc code 452) [0x85, 0xC9] (o_b107_0 π)
    (.last rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 453) [0x74, 0x08] 1 (t_b107 π))

theorem instrs_b107_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b107 place___rem_pio2_large) :=
  .cons (instr_b107_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b107 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b107 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 107) (instrs_b107 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x106f2 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b107 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 107 (b107 place___rem_pio2_large) (instrs_b107 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b107_lockstep cm _, fun x hx => hcode x (code_b107 x hx)⟩

noncomputable def instrs_b108 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 108)) (π.pc code 454) [0x66, 0x0F, 0x57, 0x05, 0x12, 0x20, 0x00, 0x00] 1 (t_b108 π)

theorem instrs_b108_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b108 place___rem_pio2_large) :=
  .last (last_b108 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b108 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 108) (instrs_b108 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x106f6 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b108 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 108 (b108 place___rem_pio2_large) (instrs_b108 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b108_lockstep cm _, fun x hx => hcode x (code_b108 x hx)⟩

noncomputable def instrs_b109 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 109)) (π.pc code 455) [0x48, 0x8B, 0x44, 0x24, 0x38] (o_b109_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 456) [0xF2, 0x0F, 0x11, 0x40, 0x08] (o_b109_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 457) [0xE9, 0x72, 0xFF, 0xFF, 0xFF] 1 (t_b109 π)))

theorem instrs_b109_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b109 place___rem_pio2_large) :=
  .cons (instr_b109_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b109_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b109 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b109 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 109) (instrs_b109 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x106fe 15 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b109 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 109 (b109 place___rem_pio2_large) (instrs_b109 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b109_lockstep cm _, fun x hx => hcode x (code_b109 x hx)⟩

noncomputable def instrs_b110 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 110)) (π.pc code 458) [0xF2, 0x0F, 0x10, 0x02] (o_b110_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 459) [0xF2, 0x0F, 0x10, 0x52, 0x08] (o_b110_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 55), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 460) [0x83, 0xEE, 0x01] (o_b110_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 55), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 461) [0x66, 0x0F, 0x28, 0xC8] (o_b110_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 55), (24, 61), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 462) [0xF2, 0x0F, 0x58, 0xCA] (o_b110_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 55), (24, 64), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 463) [0xF2, 0x0F, 0x5C, 0xC1] (o_b110_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 67), (24, 64), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 464) [0xF2, 0x0F, 0x11, 0x0A] (o_b110_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 67), (24, 64), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 465) [0xF2, 0x0F, 0x58, 0xC2] (o_b110_7 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 71), (24, 64), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 466) [0xF2, 0x0F, 0x11, 0x42, 0x08] 1 (t_b110 π)))))))))

theorem instrs_b110_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b110 place___rem_pio2_large) :=
  .cons (instr_b110_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b110_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b110_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b110_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b110_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b110_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b110_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b110_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b110 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b110 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 110) (instrs_b110 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1070d 37 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b110 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 110 (b110 place___rem_pio2_large) (instrs_b110 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b110_lockstep cm _, fun x hx => hcode x (code_b110 x hx)⟩

noncomputable def instrs_b111 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 111)) (π.pc code 467) [0x48, 0x83, 0xEA, 0x08] (o_b111_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 468) [0x85, 0xF6] (o_b111_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 55), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 469) [0x7F, 0xD3] 1 (t_b111 π)))

theorem instrs_b111_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b111 place___rem_pio2_large) :=
  .cons (instr_b111_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b111_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b111 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b111 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 111) (instrs_b111 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10732 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b111 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 111 (b111 place___rem_pio2_large) (instrs_b111 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b111_lockstep cm _, fun x hx => hcode x (code_b111 x hx)⟩

noncomputable def instrs_b112 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 112)) (π.pc code 470) [0xEB, 0x26] 1 (t_b112 π)

theorem instrs_b112_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b112 place___rem_pio2_large) :=
  .last (last_b112 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b112 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 112) (instrs_b112 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1073a 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b112 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 112 (b112 place___rem_pio2_large) (instrs_b112 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b112_lockstep cm _, fun x hx => hcode x (code_b112 x hx)⟩

noncomputable def instrs_b113 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 113)) (π.pc code 471) [0xF2, 0x0F, 0x10, 0x00] (o_b113_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 472) [0xF2, 0x0F, 0x10, 0x50, 0x08] (o_b113_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 55), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 473) [0x41, 0x83, 0xED, 0x01] (o_b113_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 59), (22, 22), (23, 55), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 474) [0x66, 0x0F, 0x28, 0xC8] (o_b113_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 59), (22, 22), (23, 55), (24, 61), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 475) [0xF2, 0x0F, 0x58, 0xCA] (o_b113_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 59), (22, 22), (23, 55), (24, 64), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 476) [0xF2, 0x0F, 0x5C, 0xC1] (o_b113_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 59), (22, 22), (23, 67), (24, 64), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 477) [0xF2, 0x0F, 0x11, 0x08] (o_b113_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 59), (22, 22), (23, 67), (24, 64), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 478) [0xF2, 0x0F, 0x58, 0xC2] (o_b113_7 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 59), (22, 22), (23, 71), (24, 64), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 479) [0xF2, 0x0F, 0x11, 0x40, 0x08] 1 (t_b113 π)))))))))

theorem instrs_b113_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b113 place___rem_pio2_large) :=
  .cons (instr_b113_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b113_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b113_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b113_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b113_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b113_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b113_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b113_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b113 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b113 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 113) (instrs_b113 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1073c 38 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b113 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 113 (b113 place___rem_pio2_large) (instrs_b113 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b113_lockstep cm _, fun x hx => hcode x (code_b113 x hx)⟩

noncomputable def instrs_b114 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 114)) (π.pc code 480) [0x48, 0x83, 0xE8, 0x08] (o_b114_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 481) [0x41, 0x83, 0xFD, 0x01] (o_b114_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 482) [0x7F, 0xD0] 1 (t_b114 π)))

theorem instrs_b114_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b114 place___rem_pio2_large) :=
  .cons (instr_b114_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b114_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b114 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b114 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 114) (instrs_b114 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10762 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b114 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 114 (b114 place___rem_pio2_large) (instrs_b114 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b114_lockstep cm _, fun x hx => hcode x (code_b114 x hx)⟩

noncomputable def instrs_b115 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 115)) (π.pc code 483) [0x66, 0x0F, 0xEF, 0xC0] (o_b115_0 π)
    (.cons rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 484) [0x40, 0xF6, 0xC7, 0x01] (o_b115_1 π)
    (.last rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 57), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 485) [0x75, 0x0F] 1 (t_b115 π)))

theorem instrs_b115_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b115 place___rem_pio2_large) :=
  .cons (instr_b115_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b115_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b115 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b115 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 115) (instrs_b115 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1076c 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b115 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 115 (b115 place___rem_pio2_large) (instrs_b115 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b115_lockstep cm _, fun x hx => hcode x (code_b115 x hx)⟩

noncomputable def instrs_b116 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 116)) (π.pc code 486) [0x83, 0xFF, 0x01] (o_b116_0 π)
    (.last rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 487) [0x7E, 0x22] 1 (t_b116 π))

theorem instrs_b116_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b116 place___rem_pio2_large) :=
  .cons (instr_b116_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b116 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b116 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 116) (instrs_b116 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10776 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b116 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 116 (b116 place___rem_pio2_large) (instrs_b116 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b116_lockstep cm _, fun x hx => hcode x (code_b116 x hx)⟩

noncomputable def instrs_b117 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 117)) (π.pc code 488) [0xF2, 0x41, 0x0F, 0x58, 0x04, 0xF8] (o_b117_0 π)
    (.last rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 489) [0x48, 0x83, 0xEF, 0x01] 1 (t_b117 π))

theorem instrs_b117_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b117 place___rem_pio2_large) :=
  .cons (instr_b117_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b117 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b117 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 117) (instrs_b117 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1077b 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b117 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 117 (b117 place___rem_pio2_large) (instrs_b117 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b117_lockstep cm _, fun x hx => hcode x (code_b117 x hx)⟩

noncomputable def instrs_b118 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 118)) (π.pc code 490) [0x83, 0xFF, 0x01] (o_b118_0 π)
    (.last rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 491) [0x7E, 0x13] 1 (t_b118 π))

theorem instrs_b118_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b118 place___rem_pio2_large) :=
  .cons (instr_b118_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b118 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b118 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 118) (instrs_b118 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10785 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b118 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 118 (b118 place___rem_pio2_large) (instrs_b118 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b118_lockstep cm _, fun x hx => hcode x (code_b118 x hx)⟩

noncomputable def instrs_b119 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 119)) (π.pc code 492) [0xF2, 0x41, 0x0F, 0x58, 0x04, 0xF8] (o_b119_0 π)
    (.cons rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 493) [0xF2, 0x41, 0x0F, 0x58, 0x44, 0xF8, 0xF8] (o_b119_1 π)
    (.cons rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 494) [0x48, 0x83, 0xEF, 0x02] (o_b119_2 π)
    (.last rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 495) [0xEB, 0xE8] 1 (t_b119 π))))

theorem instrs_b119_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b119 place___rem_pio2_large) :=
  .cons (instr_b119_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b119_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b119_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b119 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b119 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 119) (instrs_b119 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1078a 19 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b119 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 119 (b119 place___rem_pio2_large) (instrs_b119 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b119_lockstep cm _, fun x hx => hcode x (code_b119 x hx)⟩

noncomputable def instrs_b120 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 120)) (π.pc code 496) [0x66, 0x0F, 0x28, 0x8C, 0x24, 0x40, 0x01, 0x00, 0x00] (o_b120_0 π)
    (.cons rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 497) [0x85, 0xC9] (o_b120_1 π)
    (.last rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 57), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 498) [0x75, 0x12] 1 (t_b120 π)))

theorem instrs_b120_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b120 place___rem_pio2_large) :=
  .cons (instr_b120_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b120_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b120 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b120 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 120) (instrs_b120 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1079d 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b120 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 120 (b120 place___rem_pio2_large) (instrs_b120 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b120_lockstep cm _, fun x hx => hcode x (code_b120 x hx)⟩

noncomputable def instrs_b121 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 121)) (π.pc code 499) [0x48, 0x8B, 0x44, 0x24, 0x38] (o_b121_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 500) [0x0F, 0x11, 0x08] (o_b121_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 501) [0xF2, 0x0F, 0x11, 0x40, 0x10] (o_b121_2 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 502) [0xE9, 0xC3, 0xFE, 0xFF, 0xFF] 1 (t_b121 π))))

theorem instrs_b121_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b121 place___rem_pio2_large) :=
  .cons (instr_b121_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b121_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b121_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b121 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b121 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 121) (instrs_b121 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x107aa 18 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b121 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 121 (b121 place___rem_pio2_large) (instrs_b121 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b121_lockstep cm _, fun x hx => hcode x (code_b121 x hx)⟩

noncomputable def instrs_b122 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 122)) (π.pc code 503) [0xF2, 0x0F, 0x10, 0x15, 0x4C, 0x1F, 0x00, 0x00] (o_b122_0 π)
    (.cons rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 504) [0x48, 0x8B, 0x44, 0x24, 0x38] (o_b122_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 505) [0x66, 0x0F, 0x57, 0x05, 0x3F, 0x1F, 0x00, 0x00] (o_b122_2 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 506) [0x66, 0x0F, 0x14, 0xD2] (o_b122_3 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (24, 24), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 507) [0x66, 0x0F, 0x57, 0xCA] (o_b122_4 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 508) [0xF2, 0x0F, 0x11, 0x40, 0x10] (o_b122_5 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 509) [0x0F, 0x11, 0x08] (o_b122_6 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 510) [0xE9, 0x99, 0xFE, 0xFF, 0xFF] 1 (t_b122 π))))))))

theorem instrs_b122_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) blockCode (instrs_b122 place___rem_pio2_large) :=
  .cons (instr_b122_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b122_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b122_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b122_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b122_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b122_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b122_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b122 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b122 : ∀ x ∈ codeRange (place___rem_pio2_large.blockAddr code 122) (instrs_b122 place___rem_pio2_large).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x107bc 42 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b122 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 122 (b122 place___rem_pio2_large) (instrs_b122 place___rem_pio2_large) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b122_lockstep cm _, fun x hx => hcode x (code_b122 x hx)⟩

noncomputable def instrs_from122 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  [instrs_b122 place___rem_pio2_large]

theorem blocks_from122 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 122 instrs_from122 :=
  .cons (by kernel_rfl) (block_b122 cm hcode) (.nil (blocks_past place___rem_pio2_large))

noncomputable def instrs_from121 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b121 place___rem_pio2_large :: instrs_from122

theorem blocks_from121 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 121 instrs_from121 :=
  .cons (by kernel_rfl) (block_b121 cm hcode) (blocks_from122 cm hcode)

noncomputable def instrs_from120 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b120 place___rem_pio2_large :: instrs_from121

theorem blocks_from120 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 120 instrs_from120 :=
  .cons (by kernel_rfl) (block_b120 cm hcode) (blocks_from121 cm hcode)

noncomputable def instrs_from119 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b119 place___rem_pio2_large :: instrs_from120

theorem blocks_from119 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 119 instrs_from119 :=
  .cons (by kernel_rfl) (block_b119 cm hcode) (blocks_from120 cm hcode)

noncomputable def instrs_from118 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b118 place___rem_pio2_large :: instrs_from119

theorem blocks_from118 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 118 instrs_from118 :=
  .cons (by kernel_rfl) (block_b118 cm hcode) (blocks_from119 cm hcode)

noncomputable def instrs_from117 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b117 place___rem_pio2_large :: instrs_from118

theorem blocks_from117 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 117 instrs_from117 :=
  .cons (by kernel_rfl) (block_b117 cm hcode) (blocks_from118 cm hcode)

noncomputable def instrs_from116 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b116 place___rem_pio2_large :: instrs_from117

theorem blocks_from116 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 116 instrs_from116 :=
  .cons (by kernel_rfl) (block_b116 cm hcode) (blocks_from117 cm hcode)

noncomputable def instrs_from115 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b115 place___rem_pio2_large :: instrs_from116

theorem blocks_from115 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 115 instrs_from115 :=
  .cons (by kernel_rfl) (block_b115 cm hcode) (blocks_from116 cm hcode)

noncomputable def instrs_from114 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b114 place___rem_pio2_large :: instrs_from115

theorem blocks_from114 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 114 instrs_from114 :=
  .cons (by kernel_rfl) (block_b114 cm hcode) (blocks_from115 cm hcode)

noncomputable def instrs_from113 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b113 place___rem_pio2_large :: instrs_from114

theorem blocks_from113 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 113 instrs_from113 :=
  .cons (by kernel_rfl) (block_b113 cm hcode) (blocks_from114 cm hcode)

noncomputable def instrs_from112 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b112 place___rem_pio2_large :: instrs_from113

theorem blocks_from112 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 112 instrs_from112 :=
  .cons (by kernel_rfl) (block_b112 cm hcode) (blocks_from113 cm hcode)

noncomputable def instrs_from111 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b111 place___rem_pio2_large :: instrs_from112

theorem blocks_from111 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 111 instrs_from111 :=
  .cons (by kernel_rfl) (block_b111 cm hcode) (blocks_from112 cm hcode)

noncomputable def instrs_from110 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b110 place___rem_pio2_large :: instrs_from111

theorem blocks_from110 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 110 instrs_from110 :=
  .cons (by kernel_rfl) (block_b110 cm hcode) (blocks_from111 cm hcode)

noncomputable def instrs_from109 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b109 place___rem_pio2_large :: instrs_from110

theorem blocks_from109 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 109 instrs_from109 :=
  .cons (by kernel_rfl) (block_b109 cm hcode) (blocks_from110 cm hcode)

noncomputable def instrs_from108 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b108 place___rem_pio2_large :: instrs_from109

theorem blocks_from108 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 108 instrs_from108 :=
  .cons (by kernel_rfl) (block_b108 cm hcode) (blocks_from109 cm hcode)

noncomputable def instrs_from107 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b107 place___rem_pio2_large :: instrs_from108

theorem blocks_from107 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 107 instrs_from107 :=
  .cons (by kernel_rfl) (block_b107 cm hcode) (blocks_from108 cm hcode)

noncomputable def instrs_from106 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b106 place___rem_pio2_large :: instrs_from107

theorem blocks_from106 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 106 instrs_from106 :=
  .cons (by kernel_rfl) (block_b106 cm hcode) (blocks_from107 cm hcode)

noncomputable def instrs_from105 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b105 place___rem_pio2_large :: instrs_from106

theorem blocks_from105 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 105 instrs_from105 :=
  .cons (by kernel_rfl) (block_b105 cm hcode) (blocks_from106 cm hcode)

noncomputable def instrs_from104 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b104 place___rem_pio2_large :: instrs_from105

theorem blocks_from104 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 104 instrs_from104 :=
  .cons (by kernel_rfl) (block_b104 cm hcode) (blocks_from105 cm hcode)

noncomputable def instrs_from103 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b103 place___rem_pio2_large :: instrs_from104

theorem blocks_from103 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 103 instrs_from103 :=
  .cons (by kernel_rfl) (block_b103 cm hcode) (blocks_from104 cm hcode)

noncomputable def instrs_from102 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b102 place___rem_pio2_large :: instrs_from103

theorem blocks_from102 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 102 instrs_from102 :=
  .cons (by kernel_rfl) (block_b102 cm hcode) (blocks_from103 cm hcode)

noncomputable def instrs_from101 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b101 place___rem_pio2_large :: instrs_from102

theorem blocks_from101 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 101 instrs_from101 :=
  .cons (by kernel_rfl) (block_b101 cm hcode) (blocks_from102 cm hcode)

noncomputable def instrs_from100 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b100 place___rem_pio2_large :: instrs_from101

theorem blocks_from100 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 100 instrs_from100 :=
  .cons (by kernel_rfl) (block_b100 cm hcode) (blocks_from101 cm hcode)

noncomputable def instrs_from99 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b99 place___rem_pio2_large :: instrs_from100

theorem blocks_from99 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 99 instrs_from99 :=
  .cons (by kernel_rfl) (block_b99 cm hcode) (blocks_from100 cm hcode)

noncomputable def instrs_from98 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b98 place___rem_pio2_large :: instrs_from99

theorem blocks_from98 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 98 instrs_from98 :=
  .cons (by kernel_rfl) (block_b98 cm hcode) (blocks_from99 cm hcode)

noncomputable def instrs_from97 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b97 place___rem_pio2_large :: instrs_from98

theorem blocks_from97 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 97 instrs_from97 :=
  .cons (by kernel_rfl) (block_b97 cm hcode) (blocks_from98 cm hcode)

noncomputable def instrs_from96 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b96 place___rem_pio2_large :: instrs_from97

theorem blocks_from96 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 96 instrs_from96 :=
  .cons (by kernel_rfl) (block_b96 cm hcode) (blocks_from97 cm hcode)

noncomputable def instrs_from95 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b95 place___rem_pio2_large :: instrs_from96

theorem blocks_from95 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 95 instrs_from95 :=
  .cons (by kernel_rfl) (block_b95 cm hcode) (blocks_from96 cm hcode)

noncomputable def instrs_from94 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b94 place___rem_pio2_large :: instrs_from95

theorem blocks_from94 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 94 instrs_from94 :=
  .cons (by kernel_rfl) (block_b94 cm hcode) (blocks_from95 cm hcode)

noncomputable def instrs_from93 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b93 place___rem_pio2_large :: instrs_from94

theorem blocks_from93 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 93 instrs_from93 :=
  .cons (by kernel_rfl) (block_b93 cm hcode) (blocks_from94 cm hcode)

noncomputable def instrs_from92 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b92 place___rem_pio2_large :: instrs_from93

theorem blocks_from92 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 92 instrs_from92 :=
  .cons (by kernel_rfl) (block_b92 cm hcode) (blocks_from93 cm hcode)

noncomputable def instrs_from91 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b91 place___rem_pio2_large :: instrs_from92

theorem blocks_from91 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 91 instrs_from91 :=
  .cons (by kernel_rfl) (block_b91 cm hcode) (blocks_from92 cm hcode)

noncomputable def instrs_from90 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b90 place___rem_pio2_large :: instrs_from91

theorem blocks_from90 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 90 instrs_from90 :=
  .cons (by kernel_rfl) (block_b90 cm hcode) (blocks_from91 cm hcode)

noncomputable def instrs_from89 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b89 place___rem_pio2_large :: instrs_from90

theorem blocks_from89 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 89 instrs_from89 :=
  .cons (by kernel_rfl) (block_b89 cm hcode) (blocks_from90 cm hcode)

noncomputable def instrs_from88 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b88 place___rem_pio2_large :: instrs_from89

theorem blocks_from88 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 88 instrs_from88 :=
  .cons (by kernel_rfl) (block_b88 cm hcode) (blocks_from89 cm hcode)

noncomputable def instrs_from87 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b87 place___rem_pio2_large :: instrs_from88

theorem blocks_from87 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 87 instrs_from87 :=
  .cons (by kernel_rfl) (block_b87 cm hcode) (blocks_from88 cm hcode)

noncomputable def instrs_from86 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b86 place___rem_pio2_large :: instrs_from87

theorem blocks_from86 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 86 instrs_from86 :=
  .cons (by kernel_rfl) (block_b86 cm hcode) (blocks_from87 cm hcode)

noncomputable def instrs_from85 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b85 place___rem_pio2_large :: instrs_from86

theorem blocks_from85 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 85 instrs_from85 :=
  .cons (by kernel_rfl) (block_b85 cm hcode) (blocks_from86 cm hcode)

noncomputable def instrs_from84 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b84 place___rem_pio2_large :: instrs_from85

theorem blocks_from84 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 84 instrs_from84 :=
  .cons (by kernel_rfl) (block_b84 cm hcode) (blocks_from85 cm hcode)

noncomputable def instrs_from83 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b83 place___rem_pio2_large :: instrs_from84

theorem blocks_from83 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 83 instrs_from83 :=
  .cons (by kernel_rfl) (block_b83 cm hcode) (blocks_from84 cm hcode)

noncomputable def instrs_from82 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b82 place___rem_pio2_large :: instrs_from83

theorem blocks_from82 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 82 instrs_from82 :=
  .cons (by kernel_rfl) (block_b82 cm hcode) (blocks_from83 cm hcode)

noncomputable def instrs_from81 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b81 place___rem_pio2_large :: instrs_from82

theorem blocks_from81 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 81 instrs_from81 :=
  .cons (by kernel_rfl) (block_b81 cm hcode) (blocks_from82 cm hcode)

noncomputable def instrs_from80 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b80 place___rem_pio2_large :: instrs_from81

theorem blocks_from80 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 80 instrs_from80 :=
  .cons (by kernel_rfl) (block_b80 cm hcode) (blocks_from81 cm hcode)

noncomputable def instrs_from79 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b79 place___rem_pio2_large :: instrs_from80

theorem blocks_from79 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 79 instrs_from79 :=
  .cons (by kernel_rfl) (block_b79 cm hcode) (blocks_from80 cm hcode)

noncomputable def instrs_from78 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b78 place___rem_pio2_large :: instrs_from79

theorem blocks_from78 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 78 instrs_from78 :=
  .cons (by kernel_rfl) (block_b78 cm hcode) (blocks_from79 cm hcode)

noncomputable def instrs_from77 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b77 place___rem_pio2_large :: instrs_from78

theorem blocks_from77 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 77 instrs_from77 :=
  .cons (by kernel_rfl) (block_b77 cm hcode) (blocks_from78 cm hcode)

noncomputable def instrs_from76 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b76 place___rem_pio2_large :: instrs_from77

theorem blocks_from76 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 76 instrs_from76 :=
  .cons (by kernel_rfl) (block_b76 cm hcode) (blocks_from77 cm hcode)

noncomputable def instrs_from75 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b75 place___rem_pio2_large :: instrs_from76

theorem blocks_from75 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 75 instrs_from75 :=
  .cons (by kernel_rfl) (block_b75 cm hcode) (blocks_from76 cm hcode)

noncomputable def instrs_from74 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b74 place___rem_pio2_large :: instrs_from75

theorem blocks_from74 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 74 instrs_from74 :=
  .cons (by kernel_rfl) (block_b74 cm hcode) (blocks_from75 cm hcode)

noncomputable def instrs_from73 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b73 place___rem_pio2_large :: instrs_from74

theorem blocks_from73 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 73 instrs_from73 :=
  .cons (by kernel_rfl) (block_b73 cm hcode) (blocks_from74 cm hcode)

noncomputable def instrs_from72 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b72 place___rem_pio2_large :: instrs_from73

theorem blocks_from72 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 72 instrs_from72 :=
  .cons (by kernel_rfl) (block_b72 cm hcode) (blocks_from73 cm hcode)

noncomputable def instrs_from71 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b71 place___rem_pio2_large :: instrs_from72

theorem blocks_from71 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 71 instrs_from71 :=
  .cons (by kernel_rfl) (block_b71 cm hcode) (blocks_from72 cm hcode)

noncomputable def instrs_from70 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b70 place___rem_pio2_large :: instrs_from71

theorem blocks_from70 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 70 instrs_from70 :=
  .cons (by kernel_rfl) (block_b70 cm hcode) (blocks_from71 cm hcode)

noncomputable def instrs_from69 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b69 place___rem_pio2_large :: instrs_from70

theorem blocks_from69 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 69 instrs_from69 :=
  .cons (by kernel_rfl) (block_b69 cm hcode) (blocks_from70 cm hcode)

noncomputable def instrs_from68 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b68 place___rem_pio2_large :: instrs_from69

theorem blocks_from68 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 68 instrs_from68 :=
  .cons (by kernel_rfl) (block_b68 cm hcode) (blocks_from69 cm hcode)

noncomputable def instrs_from67 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b67 place___rem_pio2_large :: instrs_from68

theorem blocks_from67 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 67 instrs_from67 :=
  .cons (by kernel_rfl) (block_b67 cm hcode) (blocks_from68 cm hcode)

noncomputable def instrs_from66 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b66 place___rem_pio2_large :: instrs_from67

theorem blocks_from66 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 66 instrs_from66 :=
  .cons (by kernel_rfl) (block_b66 cm hcode) (blocks_from67 cm hcode)

noncomputable def instrs_from65 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b65 place___rem_pio2_large :: instrs_from66

theorem blocks_from65 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 65 instrs_from65 :=
  .cons (by kernel_rfl) (block_b65 cm hcode) (blocks_from66 cm hcode)

noncomputable def instrs_from64 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b64 place___rem_pio2_large :: instrs_from65

theorem blocks_from64 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 64 instrs_from64 :=
  .cons (by kernel_rfl) (block_b64 cm hcode) (blocks_from65 cm hcode)

noncomputable def instrs_from63 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b63 place___rem_pio2_large :: instrs_from64

theorem blocks_from63 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 63 instrs_from63 :=
  .cons (by kernel_rfl) (block_b63 cm hcode) (blocks_from64 cm hcode)

noncomputable def instrs_from62 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b62 place___rem_pio2_large :: instrs_from63

theorem blocks_from62 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 62 instrs_from62 :=
  .cons (by kernel_rfl) (block_b62 cm hcode) (blocks_from63 cm hcode)

noncomputable def instrs_from61 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b61 place___rem_pio2_large :: instrs_from62

theorem blocks_from61 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 61 instrs_from61 :=
  .cons (by kernel_rfl) (block_b61 cm hcode) (blocks_from62 cm hcode)

noncomputable def instrs_from60 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b60 place___rem_pio2_large :: instrs_from61

theorem blocks_from60 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 60 instrs_from60 :=
  .cons (by kernel_rfl) (block_b60 cm hcode) (blocks_from61 cm hcode)

noncomputable def instrs_from59 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b59 place___rem_pio2_large :: instrs_from60

theorem blocks_from59 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 59 instrs_from59 :=
  .cons (by kernel_rfl) (block_b59 cm hcode) (blocks_from60 cm hcode)

noncomputable def instrs_from58 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b58 place___rem_pio2_large :: instrs_from59

theorem blocks_from58 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 58 instrs_from58 :=
  .cons (by kernel_rfl) (block_b58 cm hcode) (blocks_from59 cm hcode)

noncomputable def instrs_from57 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b57 place___rem_pio2_large :: instrs_from58

theorem blocks_from57 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 57 instrs_from57 :=
  .cons (by kernel_rfl) (block_b57 cm hcode) (blocks_from58 cm hcode)

noncomputable def instrs_from56 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b56 place___rem_pio2_large :: instrs_from57

theorem blocks_from56 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 56 instrs_from56 :=
  .cons (by kernel_rfl) (block_b56 cm hcode) (blocks_from57 cm hcode)

noncomputable def instrs_from55 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b55 place___rem_pio2_large :: instrs_from56

theorem blocks_from55 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 55 instrs_from55 :=
  .cons (by kernel_rfl) (block_b55 cm hcode) (blocks_from56 cm hcode)

noncomputable def instrs_from54 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b54 place___rem_pio2_large :: instrs_from55

theorem blocks_from54 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 54 instrs_from54 :=
  .cons (by kernel_rfl) (block_b54 cm hcode) (blocks_from55 cm hcode)

noncomputable def instrs_from53 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b53 place___rem_pio2_large :: instrs_from54

theorem blocks_from53 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 53 instrs_from53 :=
  .cons (by kernel_rfl) (block_b53 cm hcode) (blocks_from54 cm hcode)

noncomputable def instrs_from52 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b52 place___rem_pio2_large :: instrs_from53

theorem blocks_from52 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 52 instrs_from52 :=
  .cons (by kernel_rfl) (block_b52 cm hcode) (blocks_from53 cm hcode)

noncomputable def instrs_from51 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b51 place___rem_pio2_large :: instrs_from52

theorem blocks_from51 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 51 instrs_from51 :=
  .cons (by kernel_rfl) (block_b51 cm hcode) (blocks_from52 cm hcode)

noncomputable def instrs_from50 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b50 place___rem_pio2_large :: instrs_from51

theorem blocks_from50 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 50 instrs_from50 :=
  .cons (by kernel_rfl) (block_b50 cm hcode) (blocks_from51 cm hcode)

noncomputable def instrs_from49 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b49 place___rem_pio2_large :: instrs_from50

theorem blocks_from49 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 49 instrs_from49 :=
  .cons (by kernel_rfl) (block_b49 cm hcode) (blocks_from50 cm hcode)

noncomputable def instrs_from48 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b48 place___rem_pio2_large :: instrs_from49

theorem blocks_from48 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 48 instrs_from48 :=
  .cons (by kernel_rfl) (block_b48 cm hcode) (blocks_from49 cm hcode)

noncomputable def instrs_from47 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b47 place___rem_pio2_large :: instrs_from48

theorem blocks_from47 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 47 instrs_from47 :=
  .cons (by kernel_rfl) (block_b47 cm hcode) (blocks_from48 cm hcode)

noncomputable def instrs_from46 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b46 place___rem_pio2_large :: instrs_from47

theorem blocks_from46 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 46 instrs_from46 :=
  .cons (by kernel_rfl) (block_b46 cm hcode) (blocks_from47 cm hcode)

noncomputable def instrs_from45 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b45 place___rem_pio2_large :: instrs_from46

theorem blocks_from45 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 45 instrs_from45 :=
  .cons (by kernel_rfl) (block_b45 cm hcode) (blocks_from46 cm hcode)

noncomputable def instrs_from44 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b44 place___rem_pio2_large :: instrs_from45

theorem blocks_from44 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 44 instrs_from44 :=
  .cons (by kernel_rfl) (block_b44 cm hcode) (blocks_from45 cm hcode)

noncomputable def instrs_from43 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b43 place___rem_pio2_large :: instrs_from44

theorem blocks_from43 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 43 instrs_from43 :=
  .cons (by kernel_rfl) (block_b43 cm hcode) (blocks_from44 cm hcode)

noncomputable def instrs_from42 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b42 place___rem_pio2_large :: instrs_from43

theorem blocks_from42 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 42 instrs_from42 :=
  .cons (by kernel_rfl) (block_b42 cm hcode) (blocks_from43 cm hcode)

noncomputable def instrs_from41 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b41 place___rem_pio2_large :: instrs_from42

theorem blocks_from41 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 41 instrs_from41 :=
  .cons (by kernel_rfl) (block_b41 cm hcode) (blocks_from42 cm hcode)

noncomputable def instrs_from40 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b40 place___rem_pio2_large :: instrs_from41

theorem blocks_from40 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 40 instrs_from40 :=
  .cons (by kernel_rfl) (block_b40 cm hcode) (blocks_from41 cm hcode)

noncomputable def instrs_from39 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b39 place___rem_pio2_large :: instrs_from40

theorem blocks_from39 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 39 instrs_from39 :=
  .cons (by kernel_rfl) (block_b39 cm hcode) (blocks_from40 cm hcode)

noncomputable def instrs_from38 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b38 place___rem_pio2_large :: instrs_from39

theorem blocks_from38 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 38 instrs_from38 :=
  .cons (by kernel_rfl) (block_b38 cm hcode) (blocks_from39 cm hcode)

noncomputable def instrs_from37 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b37 place___rem_pio2_large :: instrs_from38

theorem blocks_from37 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 37 instrs_from37 :=
  .cons (by kernel_rfl) (block_b37 cm hcode) (blocks_from38 cm hcode)

noncomputable def instrs_from36 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b36 place___rem_pio2_large :: instrs_from37

theorem blocks_from36 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 36 instrs_from36 :=
  .cons (by kernel_rfl) (block_b36 cm hcode) (blocks_from37 cm hcode)

noncomputable def instrs_from35 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b35 place___rem_pio2_large :: instrs_from36

theorem blocks_from35 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 35 instrs_from35 :=
  .cons (by kernel_rfl) (block_b35 cm hcode) (blocks_from36 cm hcode)

noncomputable def instrs_from34 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b34 place___rem_pio2_large :: instrs_from35

theorem blocks_from34 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 34 instrs_from34 :=
  .cons (by kernel_rfl) (block_b34 cm hcode) (blocks_from35 cm hcode)

noncomputable def instrs_from33 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b33 place___rem_pio2_large :: instrs_from34

theorem blocks_from33 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 33 instrs_from33 :=
  .cons (by kernel_rfl) (block_b33 cm hcode) (blocks_from34 cm hcode)

noncomputable def instrs_from32 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b32 place___rem_pio2_large :: instrs_from33

theorem blocks_from32 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 32 instrs_from32 :=
  .cons (by kernel_rfl) (block_b32 cm hcode) (blocks_from33 cm hcode)

noncomputable def instrs_from31 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b31 place___rem_pio2_large :: instrs_from32

theorem blocks_from31 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 31 instrs_from31 :=
  .cons (by kernel_rfl) (block_b31 cm hcode) (blocks_from32 cm hcode)

noncomputable def instrs_from30 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b30 place___rem_pio2_large :: instrs_from31

theorem blocks_from30 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 30 instrs_from30 :=
  .cons (by kernel_rfl) (block_b30 cm hcode) (blocks_from31 cm hcode)

noncomputable def instrs_from29 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b29 place___rem_pio2_large :: instrs_from30

theorem blocks_from29 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 29 instrs_from29 :=
  .cons (by kernel_rfl) (block_b29 cm hcode) (blocks_from30 cm hcode)

noncomputable def instrs_from28 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b28 place___rem_pio2_large :: instrs_from29

theorem blocks_from28 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 28 instrs_from28 :=
  .cons (by kernel_rfl) (block_b28 cm hcode) (blocks_from29 cm hcode)

noncomputable def instrs_from27 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b27 place___rem_pio2_large :: instrs_from28

theorem blocks_from27 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 27 instrs_from27 :=
  .cons (by kernel_rfl) (block_b27 cm hcode) (blocks_from28 cm hcode)

noncomputable def instrs_from26 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b26 place___rem_pio2_large :: instrs_from27

theorem blocks_from26 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 26 instrs_from26 :=
  .cons (by kernel_rfl) (block_b26 cm hcode) (blocks_from27 cm hcode)

noncomputable def instrs_from25 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b25 place___rem_pio2_large :: instrs_from26

theorem blocks_from25 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 25 instrs_from25 :=
  .cons (by kernel_rfl) (block_b25 cm hcode) (blocks_from26 cm hcode)

noncomputable def instrs_from24 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b24 place___rem_pio2_large :: instrs_from25

theorem blocks_from24 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 24 instrs_from24 :=
  .cons (by kernel_rfl) (block_b24 cm hcode) (blocks_from25 cm hcode)

noncomputable def instrs_from23 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b23 place___rem_pio2_large :: instrs_from24

theorem blocks_from23 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 23 instrs_from23 :=
  .cons (by kernel_rfl) (block_b23 cm hcode) (blocks_from24 cm hcode)

noncomputable def instrs_from22 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b22 place___rem_pio2_large :: instrs_from23

theorem blocks_from22 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 22 instrs_from22 :=
  .cons (by kernel_rfl) (block_b22 cm hcode) (blocks_from23 cm hcode)

noncomputable def instrs_from21 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b21 place___rem_pio2_large :: instrs_from22

theorem blocks_from21 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 21 instrs_from21 :=
  .cons (by kernel_rfl) (block_b21 cm hcode) (blocks_from22 cm hcode)

noncomputable def instrs_from20 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b20 place___rem_pio2_large :: instrs_from21

theorem blocks_from20 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 20 instrs_from20 :=
  .cons (by kernel_rfl) (block_b20 cm hcode) (blocks_from21 cm hcode)

noncomputable def instrs_from19 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b19 place___rem_pio2_large :: instrs_from20

theorem blocks_from19 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 19 instrs_from19 :=
  .cons (by kernel_rfl) (block_b19 cm hcode) (blocks_from20 cm hcode)

noncomputable def instrs_from18 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b18 place___rem_pio2_large :: instrs_from19

theorem blocks_from18 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 18 instrs_from18 :=
  .cons (by kernel_rfl) (block_b18 cm hcode) (blocks_from19 cm hcode)

noncomputable def instrs_from17 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b17 place___rem_pio2_large :: instrs_from18

theorem blocks_from17 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 17 instrs_from17 :=
  .cons (by kernel_rfl) (block_b17 cm hcode) (blocks_from18 cm hcode)

noncomputable def instrs_from16 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b16 place___rem_pio2_large :: instrs_from17

theorem blocks_from16 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 16 instrs_from16 :=
  .cons (by kernel_rfl) (block_b16 cm hcode) (blocks_from17 cm hcode)

noncomputable def instrs_from15 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b15 place___rem_pio2_large :: instrs_from16

theorem blocks_from15 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 15 instrs_from15 :=
  .cons (by kernel_rfl) (block_b15 cm hcode) (blocks_from16 cm hcode)

noncomputable def instrs_from14 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b14 place___rem_pio2_large :: instrs_from15

theorem blocks_from14 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 14 instrs_from14 :=
  .cons (by kernel_rfl) (block_b14 cm hcode) (blocks_from15 cm hcode)

noncomputable def instrs_from13 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b13 place___rem_pio2_large :: instrs_from14

theorem blocks_from13 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 13 instrs_from13 :=
  .cons (by kernel_rfl) (block_b13 cm hcode) (blocks_from14 cm hcode)

noncomputable def instrs_from12 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b12 place___rem_pio2_large :: instrs_from13

theorem blocks_from12 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 12 instrs_from12 :=
  .cons (by kernel_rfl) (block_b12 cm hcode) (blocks_from13 cm hcode)

noncomputable def instrs_from11 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b11 place___rem_pio2_large :: instrs_from12

theorem blocks_from11 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 11 instrs_from11 :=
  .cons (by kernel_rfl) (block_b11 cm hcode) (blocks_from12 cm hcode)

noncomputable def instrs_from10 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b10 place___rem_pio2_large :: instrs_from11

theorem blocks_from10 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 10 instrs_from10 :=
  .cons (by kernel_rfl) (block_b10 cm hcode) (blocks_from11 cm hcode)

noncomputable def instrs_from9 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b9 place___rem_pio2_large :: instrs_from10

theorem blocks_from9 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 9 instrs_from9 :=
  .cons (by kernel_rfl) (block_b9 cm hcode) (blocks_from10 cm hcode)

noncomputable def instrs_from8 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b8 place___rem_pio2_large :: instrs_from9

theorem blocks_from8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 8 instrs_from8 :=
  .cons (by kernel_rfl) (block_b8 cm hcode) (blocks_from9 cm hcode)

noncomputable def instrs_from7 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b7 place___rem_pio2_large :: instrs_from8

theorem blocks_from7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 7 instrs_from7 :=
  .cons (by kernel_rfl) (block_b7 cm hcode) (blocks_from8 cm hcode)

noncomputable def instrs_from6 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b6 place___rem_pio2_large :: instrs_from7

theorem blocks_from6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 6 instrs_from6 :=
  .cons (by kernel_rfl) (block_b6 cm hcode) (blocks_from7 cm hcode)

noncomputable def instrs_from5 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b5 place___rem_pio2_large :: instrs_from6

theorem blocks_from5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 5 instrs_from5 :=
  .cons (by kernel_rfl) (block_b5 cm hcode) (blocks_from6 cm hcode)

noncomputable def instrs_from4 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b4 place___rem_pio2_large :: instrs_from5

theorem blocks_from4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 4 instrs_from4 :=
  .cons (by kernel_rfl) (block_b4 cm hcode) (blocks_from5 cm hcode)

noncomputable def instrs_from3 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b3 place___rem_pio2_large :: instrs_from4

theorem blocks_from3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 3 instrs_from3 :=
  .cons (by kernel_rfl) (block_b3 cm hcode) (blocks_from4 cm hcode)

noncomputable def instrs_from2 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b2 place___rem_pio2_large :: instrs_from3

theorem blocks_from2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 2 instrs_from2 :=
  .cons (by kernel_rfl) (block_b2 cm hcode) (blocks_from3 cm hcode)

noncomputable def instrs_from1 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b1 place___rem_pio2_large :: instrs_from2

theorem blocks_from1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 1 instrs_from1 :=
  .cons (by kernel_rfl) (block_b1 cm hcode) (blocks_from2 cm hcode)

noncomputable def instrs_from0 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b0 place___rem_pio2_large :: instrs_from1

theorem blocks_from0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) 0 instrs_from0 :=
  .cons (by kernel_rfl) (block_b0 cm hcode) (blocks_from1 cm hcode)

noncomputable def funcInstrs (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large) :=
  .ofBlocks (blocks_from0 cm hcode) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large
