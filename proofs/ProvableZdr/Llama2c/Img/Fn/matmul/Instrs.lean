/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.matmul
import ProvableZdr.Llama2c.Img.Fn.matmul.Instrs.Part1
import ProvableZdr.Llama2c.Img.Fn.matmul.Instrs.Part2
import ProvableZdr.Llama2c.Img.Fn.matmul.Instrs.Part3
import ProvableZdr.Llama2c.Img.Fn.matmul.Instrs.Part4
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Addss
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cvtsi2ss
import X86Proofs.Lift.Generated.Footprints.Cwd
import X86Proofs.Lift.Generated.Footprints.Idiv
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movd
import X86Proofs.Lift.Generated.Footprints.Movdqa
import X86Proofs.Lift.Generated.Footprints.Movdqu
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movsx
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Mulss
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Paddd
import X86Proofs.Lift.Generated.Footprints.Pcmpgtb
import X86Proofs.Lift.Generated.Footprints.Pcmpgtw
import X86Proofs.Lift.Generated.Footprints.Pmaddwd
import X86Proofs.Lift.Generated.Footprints.Pmullw
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Pshufd
import X86Proofs.Lift.Generated.Footprints.Psrldq
import X86Proofs.Lift.Generated.Footprints.Psrlq
import X86Proofs.Lift.Generated.Footprints.Punpckhbw
import X86Proofs.Lift.Generated.Footprints.Punpcklbw
import X86Proofs.Lift.Generated.Footprints.Punpcklwd
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.matmul

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def instrs_b0 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x41, 0x57] (o_b0_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) [0x49, 0x63, 0xC0] (o_b0_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) [0x41, 0x56] (o_b0_2 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 3) [0x41, 0x55] (o_b0_3 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 4) [0x41, 0x54] (o_b0_4 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 5) [0x55] (o_b0_5 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 65), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 6) [0x53] (o_b0_6 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 7) [0x48, 0x89, 0x74, 0x24, 0xC0] (o_b0_7 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 8) [0x48, 0x89, 0x54, 0x24, 0xC8] (o_b0_8 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 9) [0x85, 0xC0] (o_b0_9 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (20, 72), (21, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 10) [0x7E, 0x3C] 1 (t_b0 π)))))))))))

theorem instrs_b0_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b0 place_matmul) :=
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
    (.last (last_b0 cm blockCode) (List.cons_ne_nil _ _)))))))))))

theorem code_b0 : ∀ x ∈ codeRange (place_matmul.blockAddr code 0) (instrs_b0 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x16c0 27 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 0 (b0 place_matmul) (instrs_b0 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep cm _, fun x hx => hcode x (code_b0 x hx)⟩

noncomputable def instrs_b1 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 1)) (π.pc code 11) [0x8B, 0x35, 0x43, 0x4C, 0x01, 0x00] (o_b1_0 π)
    (.cons rmap%[(0, 0), (1, 1), (4, 4), (6, 55), (7, 7), (8, 8), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 12) [0x89, 0xCB] (o_b1_1 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 13) [0x89, 0xCA] (o_b1_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 14) [0x4C, 0x8D, 0x1C, 0x87] (o_b1_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 15) [0x48, 0x89, 0xF9] (o_b1_4 π)
    (.cons rmap%[(0, 0), (1, 63), (2, 59), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 16) [0x4C, 0x63, 0xD2] (o_b1_5 π)
    (.cons rmap%[(0, 0), (1, 63), (2, 59), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 17) [0x45, 0x31, 0xC9] (o_b1_6 π)
    (.cons rmap%[(0, 0), (1, 63), (2, 59), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (9, 67), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 18) [0x29, 0xF3] (o_b1_7 π)
    (.cons rmap%[(0, 0), (1, 63), (2, 59), (3, 69), (4, 4), (6, 55), (7, 7), (8, 8), (9, 67), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 19) [0x8D, 0x46, 0xFF] (o_b1_8 π)
    (.cons rmap%[(0, 71), (1, 63), (2, 59), (3, 69), (4, 4), (6, 55), (7, 7), (8, 8), (9, 67), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 20) [0x89, 0x5C, 0x24, 0xD0] (o_b1_9 π)
    (.cons rmap%[(0, 71), (1, 63), (2, 59), (3, 69), (4, 4), (6, 55), (7, 7), (8, 8), (9, 67), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 21) [0x89, 0x44, 0x24, 0xD4] (o_b1_10 π)
    (.last rmap%[(0, 71), (1, 63), (2, 59), (3, 69), (4, 4), (6, 55), (7, 7), (8, 8), (9, 67), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 22) [0x89, 0xD8] 1 (t_b1 π))))))))))))

theorem instrs_b1_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b1 place_matmul) :=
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

theorem code_b1 : ∀ x ∈ codeRange (place_matmul.blockAddr code 1) (instrs_b1 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x16db 38 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 1 (b1 place_matmul) (instrs_b1 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b1_lockstep cm _, fun x hx => hcode x (code_b1 x hx)⟩

noncomputable def instrs_b2 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 2)) (π.pc code 23) [0x85, 0xC0] (o_b2_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 24) [0x79, 0x1D] 1 (t_b2 π))

theorem instrs_b2_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b2 place_matmul) :=
  .cons (instr_b2_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b2 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b2 : ∀ x ∈ codeRange (place_matmul.blockAddr code 2) (instrs_b2 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1701 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 2 (b2 place_matmul) (instrs_b2 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b2_lockstep cm _, fun x hx => hcode x (code_b2 x hx)⟩

noncomputable def instrs_b3 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 3)) (π.pc code 25) [0xC7, 0x01, 0x00, 0x00, 0x00, 0x00] (o_b3_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 26) [0x48, 0x83, 0xC1, 0x04] (o_b3_1 π)
    (.cons rmap%[(0, 0), (1, 56), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 27) [0x4D, 0x01, 0xD1] (o_b3_2 π)
    (.cons rmap%[(0, 0), (1, 56), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 58), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 28) [0x49, 0x39, 0xCB] (o_b3_3 π)
    (.last rmap%[(0, 0), (1, 56), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 58), (10, 10), (11, 11), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 29) [0x75, 0xEA] 1 (t_b3 π)))))

theorem instrs_b3_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b3 place_matmul) :=
  .cons (instr_b3_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b3 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b3 : ∀ x ∈ codeRange (place_matmul.blockAddr code 3) (instrs_b3 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1705 18 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 3 (b3 place_matmul) (instrs_b3 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b3_lockstep cm _, fun x hx => hcode x (code_b3 x hx)⟩

noncomputable def instrs_b4 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 4)) (π.pc code 30) [0x5B] (o_b4_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 31) [0x5D] (o_b4_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 59), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 32) [0x41, 0x5C] (o_b4_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 62), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 33) [0x41, 0x5D] (o_b4_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 65), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 34) [0x41, 0x5E] (o_b4_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 68), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 64), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 35) [0x41, 0x5F] (o_b4_5 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 71), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 64), (14, 67), (15, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 36) [0xC3] 1 (t_b4 π)))))))

theorem instrs_b4_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b4 place_matmul) :=
  .cons (instr_b4_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b4 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b4 : ∀ x ∈ codeRange (place_matmul.blockAddr code 4) (instrs_b4 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1717 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 4 (b4 place_matmul) (instrs_b4 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b4_lockstep cm _, fun x hx => hcode x (code_b4 x hx)⟩

noncomputable def instrs_b5 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 5)) (π.pc code 37) [0x48, 0x8B, 0x44, 0x24, 0xC8] (o_b5_0 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 38) [0x41, 0x89, 0xF0] (o_b5_1 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 57), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 39) [0x4C, 0x89, 0x5C, 0x24, 0xE8] (o_b5_2 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 57), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 40) [0x4C, 0x63, 0xE6] (o_b5_3 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 57), (9, 9), (10, 10), (11, 11), (12, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 41) [0x4C, 0x89, 0x54, 0x24, 0xF0] (o_b5_4 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 57), (9, 9), (10, 10), (11, 11), (12, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 42) [0x41, 0xC1, 0xE8, 0x04] (o_b5_5 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 63), (9, 9), (10, 10), (11, 11), (12, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 43) [0x66, 0x45, 0x0F, 0xEF, 0xC9] (o_b5_6 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 63), (9, 9), (10, 10), (11, 11), (12, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 44) [0x66, 0x45, 0x0F, 0xEF, 0xC0] (o_b5_7 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 63), (9, 9), (10, 10), (11, 11), (12, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 45) [0x4C, 0x8B, 0x68, 0x08] (o_b5_8 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 63), (9, 9), (10, 10), (11, 11), (12, 60), (13, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 46) [0x48, 0x8B, 0x44, 0x24, 0xC0] (o_b5_9 π)
    (.cons rmap%[(0, 71), (1, 1), (4, 4), (6, 6), (8, 63), (9, 9), (10, 10), (11, 11), (12, 60), (13, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 47) [0x49, 0xC1, 0xE0, 0x04] (o_b5_10 π)
    (.cons rmap%[(0, 71), (1, 1), (4, 4), (6, 6), (8, 73), (9, 9), (10, 10), (11, 11), (12, 60), (13, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 48) [0x48, 0x8B, 0x40, 0x08] (o_b5_11 π)
    (.cons rmap%[(0, 75), (1, 1), (4, 4), (6, 6), (8, 73), (9, 9), (10, 10), (11, 11), (12, 60), (13, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 49) [0x48, 0x89, 0x44, 0x24, 0xB8] (o_b5_12 π)
    (.last rmap%[(0, 75), (1, 1), (4, 4), (6, 6), (8, 73), (9, 9), (10, 10), (11, 11), (12, 60), (13, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 50) [0x0F, 0x1F, 0x44, 0x00, 0x00] 1 (t_b5 π))))))))))))))

theorem instrs_b5_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b5 place_matmul) :=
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
    (.last (last_b5 cm blockCode) (List.cons_ne_nil _ _))))))))))))))

theorem code_b5 : ∀ x ∈ codeRange (place_matmul.blockAddr code 5) (instrs_b5 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1722 62 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 5 (b5 place_matmul) (instrs_b5 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b5_lockstep cm _, fun x hx => hcode x (code_b5 x hx)⟩

noncomputable def instrs_b6 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 6)) (π.pc code 51) [0x48, 0x89, 0x4C, 0x24, 0xD8] (o_b6_0 π)
    (.cons rmap%[(1, 1), (4, 4), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 52) [0x4C, 0x89, 0xCD] (o_b6_1 π)
    (.cons rmap%[(1, 1), (4, 4), (5, 56), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 53) [0x31, 0xDB] (o_b6_2 π)
    (.cons rmap%[(1, 1), (3, 58), (4, 4), (5, 56), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 54) [0x66, 0x0F, 0xEF, 0xD2] (o_b6_3 π)
    (.cons rmap%[(1, 1), (3, 58), (4, 4), (5, 56), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 55) [0x4C, 0x89, 0x4C, 0x24, 0xE0] (o_b6_4 π)
    (.cons rmap%[(1, 1), (3, 58), (4, 4), (5, 56), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 56) [0x66, 0x0F, 0xEF, 0xFF] (o_b6_5 π)
    (.last rmap%[(1, 1), (3, 58), (4, 4), (5, 56), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 63), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 57) [0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] 1 (t_b6 π)))))))

theorem instrs_b6_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b6 place_matmul) :=
  .cons (instr_b6_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b6_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b6_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b6_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b6_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b6_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b6 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b6 : ∀ x ∈ codeRange (place_matmul.blockAddr code 6) (instrs_b6 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1760 32 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 6 (b6 place_matmul) (instrs_b6 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b6_lockstep cm _, fun x hx => hcode x (code_b6 x hx)⟩

noncomputable def instrs_b7 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 7)) (π.pc code 58) [0x89, 0xDF] (o_b7_0 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 59) [0x89, 0xE8] (o_b7_1 π)
    (.cons rmap%[(0, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 60) [0x66, 0x0F, 0xEF, 0xC0] (o_b7_2 π)
    (.cons rmap%[(0, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 59), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 61) [0x85, 0xF6] (o_b7_3 π)
    (.last rmap%[(0, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 61), (20, 62), (21, 63), (22, 22), (23, 59), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 62) [0x0F, 0x8E, 0xA6, 0x02, 0x00, 0x00] 1 (t_b7 π)))))

theorem instrs_b7_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b7 place_matmul) :=
  .cons (instr_b7_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b7 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b7 : ∀ x ∈ codeRange (place_matmul.blockAddr code 7) (instrs_b7 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1780 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 7 (b7 place_matmul) (instrs_b7 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b7_lockstep cm _, fun x hx => hcode x (code_b7 x hx)⟩

noncomputable def instrs_b8 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 8)) (π.pc code 63) [0x48, 0x8B, 0x4C, 0x24, 0xC0] (o_b8_0 π)
    (.cons rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 64) [0x83, 0x7C, 0x24, 0xD4, 0x0E] (o_b8_1 π)
    (.cons rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (12, 12), (13, 13), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 65) [0x4C, 0x8B, 0x19] (o_b8_2 π)
    (.cons rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 60), (12, 12), (13, 13), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 66) [0x48, 0x8B, 0x4C, 0x24, 0xC8] (o_b8_3 π)
    (.cons rmap%[(0, 0), (1, 62), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 60), (12, 12), (13, 13), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 67) [0x4C, 0x8B, 0x11] (o_b8_4 π)
    (.last rmap%[(0, 0), (1, 62), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 64), (11, 60), (12, 12), (13, 13), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 68) [0x0F, 0x86, 0xED, 0x02, 0x00, 0x00] 1 (t_b8 π))))))

theorem instrs_b8_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b8 place_matmul) :=
  .cons (instr_b8_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b8 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b8 : ∀ x ∈ codeRange (place_matmul.blockAddr code 8) (instrs_b8 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1790 27 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 8 (b8 place_matmul) (instrs_b8 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b8_lockstep cm _, fun x hx => hcode x (code_b8 x hx)⟩

noncomputable def instrs_b9 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 9)) (π.pc code 69) [0x4D, 0x8D, 0x0C, 0x1B] (o_b9_0 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 70) [0x49, 0x8D, 0x0C, 0x2A] (o_b9_1 π)
    (.cons rmap%[(0, 0), (1, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 71) [0x66, 0x0F, 0xEF, 0xC9] (o_b9_2 π)
    (.cons rmap%[(0, 0), (1, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (24, 59), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 72) [0x31, 0xD2] (o_b9_3 π)
    (.last rmap%[(0, 0), (1, 57), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (24, 59), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 73) [0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00] 1 (t_b9 π)))))

theorem instrs_b9_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b9 place_matmul) :=
  .cons (instr_b9_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b9 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b9 : ∀ x ∈ codeRange (place_matmul.blockAddr code 9) (instrs_b9 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x17ab 21 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b9 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 9 (b9 place_matmul) (instrs_b9 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b9_lockstep cm _, fun x hx => hcode x (code_b9 x hx)⟩

noncomputable def instrs_b10 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 10)) (π.pc code 74) [0xF3, 0x0F, 0x6F, 0x04, 0x11] (o_b10_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 75) [0xF3, 0x45, 0x0F, 0x6F, 0x1C, 0x11] (o_b10_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 76) [0x66, 0x0F, 0x6F, 0xF7] (o_b10_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (29, 59), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 77) [0x66, 0x0F, 0x6F, 0xEF] (o_b10_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (28, 61), (29, 59), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 78) [0x48, 0x83, 0xC2, 0x10] (o_b10_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (28, 61), (29, 59), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 79) [0x66, 0x0F, 0x64, 0xF0] (o_b10_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (28, 61), (29, 65), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 80) [0x66, 0x41, 0x0F, 0x64, 0xEB] (o_b10_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (28, 67), (29, 65), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 81) [0x66, 0x0F, 0x6F, 0xD8] (o_b10_7 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 69), (28, 67), (29, 65), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 82) [0x66, 0x41, 0x0F, 0x6F, 0xE3] (o_b10_8 π)
    (.last rmap%[(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 69), (27, 71), (28, 67), (29, 65), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 83) [0x66, 0x0F, 0x60, 0xDE] 1 (t_b10 π))))))))))

theorem instrs_b10_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b10 place_matmul) :=
  .cons (instr_b10_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_8 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b10 cm blockCode) (List.cons_ne_nil _ _))))))))))

theorem code_b10 : ∀ x ∈ codeRange (place_matmul.blockAddr code 10) (instrs_b10 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x17c0 45 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b10 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 10 (b10 place_matmul) (instrs_b10 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b10_lockstep cm _, fun x hx => hcode x (code_b10 x hx)⟩

noncomputable def instrs_b11 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 11)) (π.pc code 84) [0x66, 0x0F, 0x68, 0xC6] (o_b11_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 85) [0x66, 0x41, 0x0F, 0x6F, 0xF3] (o_b11_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 86) [0x66, 0x0F, 0x68, 0xF5] (o_b11_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 87) [0x66, 0x0F, 0x60, 0xE5] (o_b11_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 88) [0x66, 0x0F, 0xF5, 0xC6] (o_b11_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 89) [0x66, 0x0F, 0xF5, 0xDC] (o_b11_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (26, 65), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 90) [0x66, 0x0F, 0xFE, 0xC8] (o_b11_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 67), (25, 25), (26, 65), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 91) [0x66, 0x0F, 0xFE, 0xCB] (o_b11_7 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 69), (25, 25), (26, 65), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 92) [0x49, 0x39, 0xD0] (o_b11_8 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 71), (22, 22), (23, 63), (24, 69), (25, 25), (26, 65), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 93) [0x75, 0xAD] 1 (t_b11 π))))))))))

theorem instrs_b11_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b11 place_matmul) :=
  .cons (instr_b11_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b11_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b11_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b11_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b11_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b11_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b11_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b11_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b11_8 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b11 cm blockCode) (List.cons_ne_nil _ _))))))))))

theorem code_b11 : ∀ x ∈ codeRange (place_matmul.blockAddr code 11) (instrs_b11 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x17ed 38 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b11 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 11 (b11 place_matmul) (instrs_b11 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b11_lockstep cm _, fun x hx => hcode x (code_b11 x hx)⟩

noncomputable def instrs_b12 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 12)) (π.pc code 94) [0x66, 0x0F, 0x6F, 0xC1] (o_b12_0 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 95) [0x89, 0xF2] (o_b12_1 π)
    (.cons rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 96) [0x66, 0x0F, 0x73, 0xD8, 0x08] (o_b12_2 π)
    (.cons rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 59), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 97) [0x83, 0xE2, 0xF0] (o_b12_3 π)
    (.cons rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 59), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 98) [0x66, 0x0F, 0xFE, 0xC1] (o_b12_4 π)
    (.cons rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 99) [0x41, 0x89, 0xD1] (o_b12_5 π)
    (.cons rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 100) [0x66, 0x0F, 0x6F, 0xD8] (o_b12_6 π)
    (.cons rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (26, 67), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 101) [0x66, 0x0F, 0x73, 0xDB, 0x04] (o_b12_7 π)
    (.cons rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 102) [0x66, 0x0F, 0xFE, 0xC3] (o_b12_8 π)
    (.cons rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 71), (24, 24), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 103) [0x66, 0x0F, 0x7E, 0xC1] (o_b12_9 π)
    (.cons rmap%[(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 71), (24, 24), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 104) [0x66, 0x0F, 0x6F, 0xC1] (o_b12_10 π)
    (.cons rmap%[(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 75), (24, 24), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 105) [0x66, 0x0F, 0x73, 0xD9, 0x08] (o_b12_11 π)
    (.cons rmap%[(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 75), (24, 77), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 106) [0x66, 0x0F, 0xFE, 0xC8] (o_b12_12 π)
    (.cons rmap%[(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 75), (24, 79), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 107) [0x39, 0xF2] (o_b12_13 π)
    (.last rmap%[(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (19, 81), (22, 22), (23, 75), (24, 79), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 108) [0x0F, 0x84, 0xE0, 0x01, 0x00, 0x00] 1 (t_b12 π)))))))))))))))

theorem instrs_b12_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b12 place_matmul) :=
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
    (.cons (instr_b12_11 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b12_12 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b12_13 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b12 cm blockCode) (List.cons_ne_nil _ _)))))))))))))))

theorem code_b12 : ∀ x ∈ codeRange (place_matmul.blockAddr code 12) (instrs_b12 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1813 59 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b12 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 12 (b12 place_matmul) (instrs_b12 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b12_lockstep cm _, fun x hx => hcode x (code_b12 x hx)⟩

noncomputable def instrs_b13 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 13)) (π.pc code 109) [0x41, 0x89, 0xF6] (o_b13_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 110) [0x45, 0x29, 0xCE] (o_b13_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 111) [0x45, 0x8D, 0x7E, 0xFF] (o_b13_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 112) [0x41, 0x83, 0xFF, 0x06] (o_b13_3 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 113) [0x0F, 0x86, 0xBA, 0x00, 0x00, 0x00] 1 (t_b13 π)))))

theorem instrs_b13_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b13 place_matmul) :=
  .cons (instr_b13_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b13_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b13_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b13_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b13 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b13 : ∀ x ∈ codeRange (place_matmul.blockAddr code 13) (instrs_b13 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x184e 20 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b13 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 13 (b13 place_matmul) (instrs_b13 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b13_lockstep cm _, fun x hx => hcode x (code_b13 x hx)⟩

noncomputable def instrs_b14 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 14)) (π.pc code 114) [0x4B, 0x8D, 0x0C, 0x0B] (o_b14_0 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 115) [0x4D, 0x01, 0xD1] (o_b14_1 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 116) [0x66, 0x41, 0x0F, 0x6F, 0xF1] (o_b14_2 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 117) [0xF3, 0x0F, 0x7E, 0x24, 0x19] (o_b14_3 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (27, 61), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 118) [0xF3, 0x41, 0x0F, 0x7E, 0x04, 0x29] (o_b14_4 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 119) [0x66, 0x41, 0x0F, 0x6F, 0xE9] (o_b14_5 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 65), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 120) [0x45, 0x89, 0xF1] (o_b14_6 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 65), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 121) [0x41, 0x83, 0xE1, 0xF8] (o_b14_7 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 65), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 122) [0x66, 0x0F, 0x64, 0xE8] (o_b14_8 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 71), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 123) [0x66, 0x0F, 0x64, 0xF4] (o_b14_9 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 71), (29, 73), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 124) [0x66, 0x44, 0x0F, 0x6F, 0xD4] (o_b14_10 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 71), (29, 73), (30, 30), (31, 31), (32, 32), (33, 75), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 125) [0x44, 0x01, 0xCA] (o_b14_11 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 77), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 71), (29, 73), (30, 30), (31, 31), (32, 32), (33, 75), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 126) [0x66, 0x0F, 0x6F, 0xD8] (o_b14_12 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 77), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (26, 79), (27, 61), (28, 71), (29, 73), (30, 30), (31, 31), (32, 32), (33, 75), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 127) [0x41, 0x83, 0xE6, 0x07] (o_b14_13 π)
    (.last rmap%[(0, 0), (1, 55), (2, 77), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (19, 81), (22, 22), (23, 63), (24, 24), (25, 25), (26, 79), (27, 61), (28, 71), (29, 73), (30, 30), (31, 31), (32, 32), (33, 75), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 128) [0x66, 0x0F, 0x60, 0xDD] 1 (t_b14 π)))))))))))))))

theorem instrs_b14_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b14 place_matmul) :=
  .cons (instr_b14_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b14_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b14_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b14_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b14_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b14_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b14_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b14_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b14_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b14_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b14_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b14_11 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b14_12 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b14_13 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b14 cm blockCode) (List.cons_ne_nil _ _)))))))))))))))

theorem code_b14 : ∀ x ∈ codeRange (place_matmul.blockAddr code 14) (instrs_b14 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1862 63 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b14 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 14 (b14 place_matmul) (instrs_b14 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b14_lockstep cm _, fun x hx => hcode x (code_b14 x hx)⟩

noncomputable def instrs_b15 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 15)) (π.pc code 129) [0x66, 0x44, 0x0F, 0x60, 0xD6] (o_b15_0 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 130) [0x66, 0x0F, 0x60, 0xC5] (o_b15_1 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 131) [0x66, 0x41, 0x0F, 0xD5, 0xDA] (o_b15_2 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 57), (24, 24), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 132) [0x66, 0x0F, 0x60, 0xE6] (o_b15_3 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 57), (24, 24), (25, 25), (26, 59), (27, 61), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 133) [0x66, 0x0F, 0x70, 0xC0, 0x4E] (o_b15_4 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 63), (24, 24), (25, 25), (26, 59), (27, 61), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 134) [0x66, 0x0F, 0x70, 0xE4, 0x4E] (o_b15_5 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 63), (24, 24), (25, 25), (26, 59), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 135) [0x66, 0x0F, 0xD5, 0xC4] (o_b15_6 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 59), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 136) [0x66, 0x41, 0x0F, 0x6F, 0xE0] (o_b15_7 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 59), (27, 69), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 137) [0x66, 0x0F, 0x65, 0xE3] (o_b15_8 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 59), (27, 71), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 138) [0x66, 0x0F, 0x6F, 0xEB] (o_b15_9 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 59), (27, 71), (28, 73), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 139) [0x66, 0x0F, 0x61, 0xEC] (o_b15_10 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 59), (27, 71), (28, 75), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 140) [0x66, 0x0F, 0x61, 0xDC] (o_b15_11 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 77), (27, 71), (28, 75), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 141) [0x66, 0x0F, 0x6F, 0xE0] (o_b15_12 π)
    (.last rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 77), (27, 79), (28, 75), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 142) [0x66, 0x0F, 0xFE, 0xCD] 1 (t_b15 π))))))))))))))

theorem instrs_b15_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b15 place_matmul) :=
  .cons (instr_b15_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_11 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_12 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b15 cm blockCode) (List.cons_ne_nil _ _))))))))))))))

theorem code_b15 : ∀ x ∈ codeRange (place_matmul.blockAddr code 15) (instrs_b15 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x18a1 61 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b15 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 15 (b15 place_matmul) (instrs_b15 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b15_lockstep cm _, fun x hx => hcode x (code_b15 x hx)⟩

noncomputable def instrs_b16 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 16)) (π.pc code 143) [0x66, 0x0F, 0x70, 0xDB, 0x4E] (o_b16_0 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 144) [0x66, 0x0F, 0xFE, 0xCB] (o_b16_1 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 57), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 145) [0x66, 0x41, 0x0F, 0x6F, 0xD8] (o_b16_2 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 57), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 146) [0x66, 0x0F, 0x65, 0xD8] (o_b16_3 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 57), (25, 25), (26, 61), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 147) [0x66, 0x0F, 0x61, 0xE3] (o_b16_4 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 57), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 148) [0x66, 0x0F, 0x61, 0xC3] (o_b16_5 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 65), (24, 57), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 149) [0x66, 0x0F, 0xFE, 0xCC] (o_b16_6 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 65), (24, 67), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 150) [0x66, 0x0F, 0x70, 0xC0, 0x4E] (o_b16_7 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 69), (24, 67), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 151) [0x66, 0x0F, 0xFE, 0xC8] (o_b16_8 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 69), (24, 71), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 152) [0x66, 0x0F, 0x6F, 0xC1] (o_b16_9 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 73), (24, 71), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 153) [0x66, 0x0F, 0x73, 0xD0, 0x20] (o_b16_10 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 75), (24, 71), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 154) [0x66, 0x0F, 0xFE, 0xC8] (o_b16_11 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 75), (24, 77), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 155) [0x66, 0x0F, 0x7E, 0xC9] (o_b16_12 π)
    (.last rmap%[(0, 0), (1, 79), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 75), (24, 77), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 156) [0x0F, 0x84, 0x12, 0x01, 0x00, 0x00] 1 (t_b16 π))))))))))))))

theorem instrs_b16_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b16 place_matmul) :=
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

theorem code_b16 : ∀ x ∈ codeRange (place_matmul.blockAddr code 16) (instrs_b16 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x18de 62 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b16 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 16 (b16 place_matmul) (instrs_b16 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b16_lockstep cm _, fun x hx => hcode x (code_b16 x hx)⟩

noncomputable def instrs_b17 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 17)) (π.pc code 157) [0x44, 0x8D, 0x0C, 0x17] (o_b17_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 158) [0x44, 0x8D, 0x34, 0x10] (o_b17_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 159) [0x4D, 0x63, 0xC9] (o_b17_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 160) [0x4D, 0x63, 0xF6] (o_b17_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 161) [0x47, 0x0F, 0xBE, 0x0C, 0x0B] (o_b17_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 162) [0x47, 0x0F, 0xBE, 0x34, 0x32] (o_b17_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 163) [0x45, 0x0F, 0xAF, 0xCE] (o_b17_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 164) [0x44, 0x01, 0xC9] (o_b17_7 π)
    (.cons rmap%[(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 165) [0x44, 0x8D, 0x4A, 0x01] (o_b17_8 π)
    (.cons rmap%[(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 166) [0x41, 0x39, 0xF1] (o_b17_9 π)
    (.last rmap%[(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (20, 73), (21, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 167) [0x0F, 0x8D, 0xE6, 0x00, 0x00, 0x00] 1 (t_b17 π)))))))))))

theorem instrs_b17_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b17 place_matmul) :=
  .cons (instr_b17_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_9 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b17 cm blockCode) (List.cons_ne_nil _ _)))))))))))

theorem code_b17 : ∀ x ∈ codeRange (place_matmul.blockAddr code 17) (instrs_b17 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x191c 44 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b17 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 17 (b17 place_matmul) (instrs_b17 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b17_lockstep cm _, fun x hx => hcode x (code_b17 x hx)⟩

noncomputable def instrs_b18 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 18)) (π.pc code 168) [0x45, 0x8D, 0x34, 0x01] (o_b18_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 169) [0x41, 0x01, 0xF9] (o_b18_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 170) [0x4D, 0x63, 0xF6] (o_b18_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 171) [0x4D, 0x63, 0xC9] (o_b18_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 172) [0x47, 0x0F, 0xBE, 0x0C, 0x0B] (o_b18_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 173) [0x47, 0x0F, 0xBE, 0x34, 0x32] (o_b18_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 174) [0x45, 0x0F, 0xAF, 0xF1] (o_b18_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 175) [0x44, 0x8D, 0x4A, 0x02] (o_b18_7 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 176) [0x44, 0x01, 0xF1] (o_b18_8 π)
    (.cons rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 177) [0x44, 0x39, 0xCE] (o_b18_9 π)
    (.last rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 178) [0x0F, 0x8E, 0xBB, 0x00, 0x00, 0x00] 1 (t_b18 π)))))))))))

theorem instrs_b18_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b18 place_matmul) :=
  .cons (instr_b18_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b18_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b18_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b18_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b18_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b18_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b18_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b18_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b18_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b18_9 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b18 cm blockCode) (List.cons_ne_nil _ _)))))))))))

theorem code_b18 : ∀ x ∈ codeRange (place_matmul.blockAddr code 18) (instrs_b18 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1948 43 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b18 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 18 (b18 place_matmul) (instrs_b18 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b18_lockstep cm _, fun x hx => hcode x (code_b18 x hx)⟩

noncomputable def instrs_b19 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 19)) (π.pc code 179) [0x46, 0x8D, 0x34, 0x0F] (o_b19_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 180) [0x41, 0x01, 0xC1] (o_b19_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 181) [0x4D, 0x63, 0xF6] (o_b19_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 182) [0x4D, 0x63, 0xC9] (o_b19_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 183) [0x47, 0x0F, 0xBE, 0x0C, 0x0A] (o_b19_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 184) [0x47, 0x0F, 0xBE, 0x34, 0x33] (o_b19_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 185) [0x45, 0x0F, 0xAF, 0xF1] (o_b19_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 186) [0x44, 0x8D, 0x4A, 0x03] (o_b19_7 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 187) [0x44, 0x01, 0xF1] (o_b19_8 π)
    (.cons rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 188) [0x44, 0x39, 0xCE] (o_b19_9 π)
    (.last rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 189) [0x0F, 0x8E, 0x90, 0x00, 0x00, 0x00] 1 (t_b19 π)))))))))))

theorem instrs_b19_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b19 place_matmul) :=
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
    (.last (last_b19 cm blockCode) (List.cons_ne_nil _ _)))))))))))

theorem code_b19 : ∀ x ∈ codeRange (place_matmul.blockAddr code 19) (instrs_b19 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1973 43 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b19 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 19 (b19 place_matmul) (instrs_b19 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b19_lockstep cm _, fun x hx => hcode x (code_b19 x hx)⟩

noncomputable def instrs_b20 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 20)) (π.pc code 190) [0x46, 0x8D, 0x34, 0x0F] (o_b20_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 191) [0x41, 0x01, 0xC1] (o_b20_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 192) [0x4D, 0x63, 0xF6] (o_b20_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 193) [0x4D, 0x63, 0xC9] (o_b20_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 194) [0x47, 0x0F, 0xBE, 0x0C, 0x0A] (o_b20_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 195) [0x47, 0x0F, 0xBE, 0x34, 0x33] (o_b20_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 196) [0x45, 0x0F, 0xAF, 0xF1] (o_b20_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 197) [0x44, 0x8D, 0x4A, 0x04] (o_b20_7 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 198) [0x44, 0x01, 0xF1] (o_b20_8 π)
    (.cons rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 199) [0x44, 0x39, 0xCE] (o_b20_9 π)
    (.last rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 200) [0x7E, 0x69] 1 (t_b20 π)))))))))))

theorem instrs_b20_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b20 place_matmul) :=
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
    (.last (last_b20 cm blockCode) (List.cons_ne_nil _ _)))))))))))

theorem code_b20 : ∀ x ∈ codeRange (place_matmul.blockAddr code 20) (instrs_b20 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x199e 39 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b20 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 20 (b20 place_matmul) (instrs_b20 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b20_lockstep cm _, fun x hx => hcode x (code_b20 x hx)⟩

noncomputable def instrs_b21 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 21)) (π.pc code 201) [0x46, 0x8D, 0x34, 0x0F] (o_b21_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 202) [0x41, 0x01, 0xC1] (o_b21_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 203) [0x4D, 0x63, 0xF6] (o_b21_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 204) [0x4D, 0x63, 0xC9] (o_b21_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 205) [0x47, 0x0F, 0xBE, 0x0C, 0x0A] (o_b21_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 206) [0x47, 0x0F, 0xBE, 0x34, 0x33] (o_b21_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 207) [0x45, 0x0F, 0xAF, 0xF1] (o_b21_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 208) [0x44, 0x8D, 0x4A, 0x05] (o_b21_7 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 209) [0x44, 0x01, 0xF1] (o_b21_8 π)
    (.cons rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 210) [0x44, 0x39, 0xCE] (o_b21_9 π)
    (.last rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 211) [0x7E, 0x42] 1 (t_b21 π)))))))))))

theorem instrs_b21_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b21 place_matmul) :=
  .cons (instr_b21_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b21_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b21_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b21_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b21_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b21_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b21_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b21_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b21_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b21_9 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b21 cm blockCode) (List.cons_ne_nil _ _)))))))))))

theorem code_b21 : ∀ x ∈ codeRange (place_matmul.blockAddr code 21) (instrs_b21 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x19c5 39 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b21 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 21 (b21 place_matmul) (instrs_b21 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b21_lockstep cm _, fun x hx => hcode x (code_b21 x hx)⟩

noncomputable def instrs_b22 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 22)) (π.pc code 212) [0x46, 0x8D, 0x34, 0x0F] (o_b22_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 213) [0x41, 0x01, 0xC1] (o_b22_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 214) [0x83, 0xC2, 0x06] (o_b22_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 215) [0x4D, 0x63, 0xF6] (o_b22_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 216) [0x4D, 0x63, 0xC9] (o_b22_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 217) [0x47, 0x0F, 0xBE, 0x34, 0x33] (o_b22_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 218) [0x47, 0x0F, 0xBE, 0x0C, 0x0A] (o_b22_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 219) [0x45, 0x0F, 0xAF, 0xF1] (o_b22_7 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 220) [0x44, 0x01, 0xF1] (o_b22_8 π)
    (.cons rmap%[(0, 0), (1, 71), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 221) [0x39, 0xD6] (o_b22_9 π)
    (.last rmap%[(0, 0), (1, 71), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 69), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 222) [0x7E, 0x1D] 1 (t_b22 π)))))))))))

theorem instrs_b22_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b22 place_matmul) :=
  .cons (instr_b22_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b22_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b22_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b22_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b22_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b22_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b22_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b22_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b22_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b22_9 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b22 cm blockCode) (List.cons_ne_nil _ _)))))))))))

theorem code_b22 : ∀ x ∈ codeRange (place_matmul.blockAddr code 22) (instrs_b22 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x19ec 37 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b22 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 22 (b22 place_matmul) (instrs_b22 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b22_lockstep cm _, fun x hx => hcode x (code_b22 x hx)⟩

noncomputable def instrs_b23 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 23)) (π.pc code 223) [0x44, 0x8D, 0x0C, 0x17] (o_b23_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 224) [0x01, 0xC2] (o_b23_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 225) [0x4D, 0x63, 0xC9] (o_b23_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 226) [0x48, 0x63, 0xD2] (o_b23_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 227) [0x47, 0x0F, 0xBE, 0x0C, 0x0B] (o_b23_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 228) [0x41, 0x0F, 0xBE, 0x14, 0x12] (o_b23_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 229) [0x44, 0x0F, 0xAF, 0xCA] (o_b23_6 π)
    (.last rmap%[(0, 0), (1, 1), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 230) [0x44, 0x01, 0xC9] 1 (t_b23 π))))))))

theorem instrs_b23_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b23 place_matmul) :=
  .cons (instr_b23_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b23 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b23 : ∀ x ∈ codeRange (place_matmul.blockAddr code 23) (instrs_b23 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1a11 29 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b23 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 23 (b23 place_matmul) (instrs_b23 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b23_lockstep cm _, fun x hx => hcode x (code_b23 x hx)⟩

noncomputable def instrs_b24 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 24)) (π.pc code 231) [0x66, 0x0F, 0xEF, 0xC0] (o_b24_0 π)
    (.last rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 232) [0xF3, 0x0F, 0x2A, 0xC1] 1 (t_b24 π))

theorem instrs_b24_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b24 place_matmul) :=
  .cons (instr_b24_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b24 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b24 : ∀ x ∈ codeRange (place_matmul.blockAddr code 24) (instrs_b24 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1a2e 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b24 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 24 (b24 place_matmul) (instrs_b24 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b24_lockstep cm _, fun x hx => hcode x (code_b24 x hx)⟩

noncomputable def instrs_b25 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 25)) (π.pc code 233) [0x99] (o_b25_0 π)
    (.cons rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 234) [0x4C, 0x01, 0xE3] (o_b25_1 π)
    (.cons rmap%[(0, 0), (2, 55), (3, 57), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 235) [0x4C, 0x01, 0xE5] (o_b25_2 π)
    (.cons rmap%[(0, 0), (2, 55), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 236) [0xF7, 0xFE] (o_b25_3 π)
    (.cons rmap%[(0, 61), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 237) [0x48, 0x98] (o_b25_4 π)
    (.cons rmap%[(0, 63), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 238) [0xF3, 0x41, 0x0F, 0x59, 0x44, 0x85, 0x00] (o_b25_5 π)
    (.cons rmap%[(0, 63), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 66), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 239) [0x89, 0xF8] (o_b25_6 π)
    (.cons rmap%[(0, 68), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 66), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 240) [0x99] (o_b25_7 π)
    (.cons rmap%[(0, 68), (2, 70), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 66), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 241) [0xF7, 0xFE] (o_b25_8 π)
    (.cons rmap%[(0, 73), (2, 72), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 66), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 242) [0x48, 0x63, 0xF8] (o_b25_9 π)
    (.cons rmap%[(0, 73), (2, 72), (3, 57), (4, 4), (5, 59), (6, 6), (7, 75), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 66), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 243) [0x48, 0x8B, 0x44, 0x24, 0xB8] (o_b25_10 π)
    (.cons rmap%[(0, 77), (2, 72), (3, 57), (4, 4), (5, 59), (6, 6), (7, 75), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 66), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 244) [0xF3, 0x0F, 0x59, 0x04, 0xB8] (o_b25_11 π)
    (.cons rmap%[(0, 77), (2, 72), (3, 57), (4, 4), (5, 59), (6, 6), (7, 75), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 80), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 79), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 245) [0xF3, 0x0F, 0x58, 0xD0] (o_b25_12 π)
    (.cons rmap%[(0, 77), (2, 72), (3, 57), (4, 4), (5, 59), (6, 6), (7, 75), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 80), (24, 24), (25, 83), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 82), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 246) [0x39, 0x5C, 0x24, 0xD0] (o_b25_13 π)
    (.last rmap%[(0, 77), (2, 72), (3, 57), (4, 4), (5, 59), (6, 6), (7, 75), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (20, 85), (21, 86), (22, 22), (23, 80), (24, 24), (25, 83), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 82), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 247) [0x0F, 0x8D, 0x18, 0xFD, 0xFF, 0xFF] 1 (t_b25 π)))))))))))))))

theorem instrs_b25_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b25 place_matmul) :=
  .cons (instr_b25_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_11 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_12 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_13 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b25 cm blockCode) (List.cons_ne_nil _ _)))))))))))))))

theorem code_b25 : ∀ x ∈ codeRange (place_matmul.blockAddr code 25) (instrs_b25 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1a36 50 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b25 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 25 (b25 place_matmul) (instrs_b25 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b25_lockstep cm _, fun x hx => hcode x (code_b25 x hx)⟩

noncomputable def instrs_b26 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 26)) (π.pc code 248) [0x48, 0x8B, 0x4C, 0x24, 0xD8] (o_b26_0 π)
    (.cons rmap%[(1, 55), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 249) [0x4C, 0x8B, 0x4C, 0x24, 0xE0] (o_b26_1 π)
    (.cons rmap%[(1, 55), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 250) [0x48, 0x8B, 0x44, 0x24, 0xF0] (o_b26_2 π)
    (.cons rmap%[(0, 59), (1, 55), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 251) [0xF3, 0x0F, 0x11, 0x11] (o_b26_3 π)
    (.cons rmap%[(0, 59), (1, 55), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 252) [0x48, 0x83, 0xC1, 0x04] (o_b26_4 π)
    (.cons rmap%[(0, 59), (1, 62), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 253) [0x49, 0x01, 0xC1] (o_b26_5 π)
    (.cons rmap%[(0, 59), (1, 62), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 64), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 254) [0x48, 0x39, 0x4C, 0x24, 0xE8] (o_b26_6 π)
    (.last rmap%[(0, 59), (1, 62), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 64), (10, 10), (11, 11), (12, 12), (13, 13), (19, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 255) [0x0F, 0x85, 0xD3, 0xFC, 0xFF, 0xFF] 1 (t_b26 π))))))))

theorem instrs_b26_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b26 place_matmul) :=
  .cons (instr_b26_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b26_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b26 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b26 : ∀ x ∈ codeRange (place_matmul.blockAddr code 26) (instrs_b26 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1a68 37 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b26 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 26 (b26 place_matmul) (instrs_b26 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b26_lockstep cm _, fun x hx => hcode x (code_b26 x hx)⟩

noncomputable def instrs_b27 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 27)) (π.pc code 256) [0x5B] (o_b27_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 257) [0x5D] (o_b27_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 59), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 258) [0x41, 0x5C] (o_b27_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 62), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 259) [0x41, 0x5D] (o_b27_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 65), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 260) [0x41, 0x5E] (o_b27_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 68), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 64), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 261) [0x41, 0x5F] (o_b27_5 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 71), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 64), (14, 67), (15, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 262) [0xC3] 1 (t_b27 π)))))))

theorem instrs_b27_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b27 place_matmul) :=
  .cons (instr_b27_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b27_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b27_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b27_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b27_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b27_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b27 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b27 : ∀ x ∈ codeRange (place_matmul.blockAddr code 27) (instrs_b27 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1a8d 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b27 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 27 (b27 place_matmul) (instrs_b27 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b27_lockstep cm _, fun x hx => hcode x (code_b27 x hx)⟩

noncomputable def instrs_b28 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 28)) (π.pc code 263) [0x66, 0x0F, 0xEF, 0xC9] (o_b28_0 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 264) [0x45, 0x31, 0xC9] (o_b28_1 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 265) [0x31, 0xD2] (o_b28_2 π)
    (.cons rmap%[(0, 0), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 266) [0x31, 0xC9] (o_b28_3 π)
    (.last rmap%[(0, 0), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 267) [0xE9, 0xA6, 0xFD, 0xFF, 0xFF] 1 (t_b28 π)))))

theorem instrs_b28_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) blockCode (instrs_b28 place_matmul) :=
  .cons (instr_b28_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b28_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b28_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b28_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b28 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b28 : ∀ x ∈ codeRange (place_matmul.blockAddr code 28) (instrs_b28 place_matmul).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x1a98 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b28 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_matmul ctx (ir place_matmul) 28 (b28 place_matmul) (instrs_b28 place_matmul) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b28_lockstep cm _, fun x hx => hcode x (code_b28 x hx)⟩

noncomputable def instrs_from28 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  [instrs_b28 place_matmul]

theorem blocks_from28 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 28 instrs_from28 :=
  .cons (by kernel_rfl) (block_b28 cm hcode) (.nil (blocks_past place_matmul))

noncomputable def instrs_from27 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b27 place_matmul :: instrs_from28

theorem blocks_from27 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 27 instrs_from27 :=
  .cons (by kernel_rfl) (block_b27 cm hcode) (blocks_from28 cm hcode)

noncomputable def instrs_from26 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b26 place_matmul :: instrs_from27

theorem blocks_from26 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 26 instrs_from26 :=
  .cons (by kernel_rfl) (block_b26 cm hcode) (blocks_from27 cm hcode)

noncomputable def instrs_from25 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b25 place_matmul :: instrs_from26

theorem blocks_from25 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 25 instrs_from25 :=
  .cons (by kernel_rfl) (block_b25 cm hcode) (blocks_from26 cm hcode)

noncomputable def instrs_from24 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b24 place_matmul :: instrs_from25

theorem blocks_from24 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 24 instrs_from24 :=
  .cons (by kernel_rfl) (block_b24 cm hcode) (blocks_from25 cm hcode)

noncomputable def instrs_from23 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b23 place_matmul :: instrs_from24

theorem blocks_from23 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 23 instrs_from23 :=
  .cons (by kernel_rfl) (block_b23 cm hcode) (blocks_from24 cm hcode)

noncomputable def instrs_from22 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b22 place_matmul :: instrs_from23

theorem blocks_from22 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 22 instrs_from22 :=
  .cons (by kernel_rfl) (block_b22 cm hcode) (blocks_from23 cm hcode)

noncomputable def instrs_from21 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b21 place_matmul :: instrs_from22

theorem blocks_from21 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 21 instrs_from21 :=
  .cons (by kernel_rfl) (block_b21 cm hcode) (blocks_from22 cm hcode)

noncomputable def instrs_from20 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b20 place_matmul :: instrs_from21

theorem blocks_from20 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 20 instrs_from20 :=
  .cons (by kernel_rfl) (block_b20 cm hcode) (blocks_from21 cm hcode)

noncomputable def instrs_from19 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b19 place_matmul :: instrs_from20

theorem blocks_from19 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 19 instrs_from19 :=
  .cons (by kernel_rfl) (block_b19 cm hcode) (blocks_from20 cm hcode)

noncomputable def instrs_from18 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b18 place_matmul :: instrs_from19

theorem blocks_from18 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 18 instrs_from18 :=
  .cons (by kernel_rfl) (block_b18 cm hcode) (blocks_from19 cm hcode)

noncomputable def instrs_from17 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b17 place_matmul :: instrs_from18

theorem blocks_from17 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 17 instrs_from17 :=
  .cons (by kernel_rfl) (block_b17 cm hcode) (blocks_from18 cm hcode)

noncomputable def instrs_from16 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b16 place_matmul :: instrs_from17

theorem blocks_from16 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 16 instrs_from16 :=
  .cons (by kernel_rfl) (block_b16 cm hcode) (blocks_from17 cm hcode)

noncomputable def instrs_from15 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b15 place_matmul :: instrs_from16

theorem blocks_from15 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 15 instrs_from15 :=
  .cons (by kernel_rfl) (block_b15 cm hcode) (blocks_from16 cm hcode)

noncomputable def instrs_from14 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b14 place_matmul :: instrs_from15

theorem blocks_from14 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 14 instrs_from14 :=
  .cons (by kernel_rfl) (block_b14 cm hcode) (blocks_from15 cm hcode)

noncomputable def instrs_from13 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b13 place_matmul :: instrs_from14

theorem blocks_from13 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 13 instrs_from13 :=
  .cons (by kernel_rfl) (block_b13 cm hcode) (blocks_from14 cm hcode)

noncomputable def instrs_from12 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b12 place_matmul :: instrs_from13

theorem blocks_from12 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 12 instrs_from12 :=
  .cons (by kernel_rfl) (block_b12 cm hcode) (blocks_from13 cm hcode)

noncomputable def instrs_from11 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b11 place_matmul :: instrs_from12

theorem blocks_from11 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 11 instrs_from11 :=
  .cons (by kernel_rfl) (block_b11 cm hcode) (blocks_from12 cm hcode)

noncomputable def instrs_from10 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b10 place_matmul :: instrs_from11

theorem blocks_from10 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 10 instrs_from10 :=
  .cons (by kernel_rfl) (block_b10 cm hcode) (blocks_from11 cm hcode)

noncomputable def instrs_from9 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b9 place_matmul :: instrs_from10

theorem blocks_from9 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 9 instrs_from9 :=
  .cons (by kernel_rfl) (block_b9 cm hcode) (blocks_from10 cm hcode)

noncomputable def instrs_from8 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b8 place_matmul :: instrs_from9

theorem blocks_from8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 8 instrs_from8 :=
  .cons (by kernel_rfl) (block_b8 cm hcode) (blocks_from9 cm hcode)

noncomputable def instrs_from7 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b7 place_matmul :: instrs_from8

theorem blocks_from7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 7 instrs_from7 :=
  .cons (by kernel_rfl) (block_b7 cm hcode) (blocks_from8 cm hcode)

noncomputable def instrs_from6 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b6 place_matmul :: instrs_from7

theorem blocks_from6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 6 instrs_from6 :=
  .cons (by kernel_rfl) (block_b6 cm hcode) (blocks_from7 cm hcode)

noncomputable def instrs_from5 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b5 place_matmul :: instrs_from6

theorem blocks_from5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 5 instrs_from5 :=
  .cons (by kernel_rfl) (block_b5 cm hcode) (blocks_from6 cm hcode)

noncomputable def instrs_from4 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b4 place_matmul :: instrs_from5

theorem blocks_from4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 4 instrs_from4 :=
  .cons (by kernel_rfl) (block_b4 cm hcode) (blocks_from5 cm hcode)

noncomputable def instrs_from3 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b3 place_matmul :: instrs_from4

theorem blocks_from3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 3 instrs_from3 :=
  .cons (by kernel_rfl) (block_b3 cm hcode) (blocks_from4 cm hcode)

noncomputable def instrs_from2 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b2 place_matmul :: instrs_from3

theorem blocks_from2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 2 instrs_from2 :=
  .cons (by kernel_rfl) (block_b2 cm hcode) (blocks_from3 cm hcode)

noncomputable def instrs_from1 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b1 place_matmul :: instrs_from2

theorem blocks_from1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 1 instrs_from1 :=
  .cons (by kernel_rfl) (block_b1 cm hcode) (blocks_from2 cm hcode)

noncomputable def instrs_from0 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b0 place_matmul :: instrs_from1

theorem blocks_from0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_matmul ctx (ir place_matmul) 0 instrs_from0 :=
  .cons (by kernel_rfl) (block_b0 cm hcode) (blocks_from1 cm hcode)

noncomputable def funcInstrs (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs engineMachine cm code place_matmul ctx (ir place_matmul) :=
  .ofBlocks (blocks_from0 cm hcode) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.matmul
