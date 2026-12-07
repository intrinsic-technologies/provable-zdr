/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.__libc_realloc
import ProvableZdr.Llama2c.Img.Fn.__libc_realloc.Instrs.Part1
import ProvableZdr.Llama2c.Img.Fn.__libc_realloc.Instrs.Part2
import ProvableZdr.Llama2c.Img.Fn.__libc_realloc.Instrs.Part3
import ProvableZdr.Llama2c.Img.Fn.__libc_realloc.Instrs.Part4
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Adc
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Bt
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsx
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Not
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.__libc_realloc

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def instrs_b0 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x41, 0x57] (o_b0_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) [0x41, 0x56] (o_b0_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) [0x41, 0x55] (o_b0_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 3) [0x41, 0x54] (o_b0_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 4) [0x49, 0x89, 0xF4] (o_b0_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 5) [0x55] (o_b0_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 65), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 6) [0x53] (o_b0_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 7) [0x48, 0x83, 0xEC, 0x18] (o_b0_7 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 8) [0x48, 0x85, 0xFF] (o_b0_8 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 9) [0x0F, 0x84, 0xDC, 0x00, 0x00, 0x00] 1 (t_b0 π))))))))))

theorem instrs_b0_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b0 place___libc_realloc) :=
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

theorem code_b0 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 0) (instrs_b0 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10b57 26 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 0 (b0 place___libc_realloc) (instrs_b0 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep cm _, fun x hx => hcode x (code_b0 x hx)⟩

noncomputable def instrs_b1 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 1)) (π.pc code 10) [0x48, 0xB8, 0xFE, 0xEF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F] (o_b1_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 11) [0x48, 0x39, 0xF0] (o_b1_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 12) [0x0F, 0x82, 0x69, 0x01, 0x00, 0x00] 1 (t_b1 π)))

theorem instrs_b1_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b1 place___libc_realloc) :=
  .cons (instr_b1_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b1 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b1 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 1) (instrs_b1 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10b71 19 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 1 (b1 place___libc_realloc) (instrs_b1 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b1_lockstep cm _, fun x hx => hcode x (code_b1 x hx)⟩

noncomputable def instrs_b2 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 2)) (π.pc code 13) [0x48, 0x89, 0xFB] (o_b2_0 π)
    (.cons rmap%[(3, 55), (4, 4), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 14) [0x40, 0xF6, 0xC7, 0x0F] (o_b2_1 π)
    (.last rmap%[(3, 55), (4, 4), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 15) [0x74, 0x01] 1 (t_b2 π)))

theorem instrs_b2_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b2 place___libc_realloc) :=
  .cons (instr_b2_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b2 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b2 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 2) (instrs_b2 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10b84 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 2 (b2 place___libc_realloc) (instrs_b2 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b2_lockstep cm _, fun x hx => hcode x (code_b2 x hx)⟩

noncomputable def instrs_b3 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 3)) (π.pc code 16) [0xF4] 1 (t_b3 π)

theorem instrs_b3_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b3 place___libc_realloc) :=
  .kernel .trap (by kernel_rfl) (by kernel_decide)

theorem code_b3 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 3) (instrs_b3 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10b8d 1 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 3 (b3 place___libc_realloc) (instrs_b3 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b3_lockstep cm _, fun x hx => hcode x (code_b3 x hx)⟩

noncomputable def instrs_b4 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 4)) (π.pc code 17) [0x0F, 0xB6, 0x43, 0xFD] (o_b4_0 π)
    (.cons rmap%[(0, 55), (3, 3), (4, 4), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 18) [0x0F, 0xB7, 0x53, 0xFE] (o_b4_1 π)
    (.cons rmap%[(0, 55), (2, 57), (3, 3), (4, 4), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 19) [0x89, 0xC6] (o_b4_2 π)
    (.cons rmap%[(0, 55), (2, 57), (3, 3), (4, 4), (6, 59), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 20) [0x89, 0xC7] (o_b4_3 π)
    (.cons rmap%[(0, 55), (2, 57), (3, 3), (4, 4), (6, 59), (7, 61), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 21) [0x83, 0xE6, 0x1F] (o_b4_4 π)
    (.cons rmap%[(0, 55), (2, 57), (3, 3), (4, 4), (6, 63), (7, 61), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 22) [0x83, 0xE7, 0x1F] (o_b4_5 π)
    (.cons rmap%[(0, 55), (2, 57), (3, 3), (4, 4), (6, 63), (7, 65), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 23) [0x80, 0x7B, 0xFC, 0x00] (o_b4_6 π)
    (.last rmap%[(0, 55), (2, 57), (3, 3), (4, 4), (6, 63), (7, 65), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 24) [0x74, 0x12] 1 (t_b4 π))))))))

theorem instrs_b4_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b4 place___libc_realloc) :=
  .cons (instr_b4_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_6 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b4 cm blockCode) (List.cons_ne_nil _ _))))))))

theorem code_b4 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 4) (instrs_b4 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10b8e 24 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 4 (b4 place___libc_realloc) (instrs_b4 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b4_lockstep cm _, fun x hx => hcode x (code_b4 x hx)⟩

noncomputable def instrs_b5 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 5)) (π.pc code 25) [0x85, 0xD2] (o_b5_0 π)
    (.last rmap%[(2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 26) [0x74, 0x01] 1 (t_b5 π))

theorem instrs_b5_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b5 place___libc_realloc) :=
  .cons (instr_b5_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b5 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b5 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 5) (instrs_b5 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10ba6 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 5 (b5 place___libc_realloc) (instrs_b5 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b5_lockstep cm _, fun x hx => hcode x (code_b5 x hx)⟩

noncomputable def instrs_b6 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 6)) (π.pc code 27) [0xF4] 1 (t_b6 π)

theorem instrs_b6_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b6 place___libc_realloc) :=
  .kernel .trap (by kernel_rfl) (by kernel_decide)

theorem code_b6 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 6) (instrs_b6 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10baa 1 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 6 (b6 place___libc_realloc) (instrs_b6 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b6_lockstep cm _, fun x hx => hcode x (code_b6 x hx)⟩

noncomputable def instrs_b7 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 7)) (π.pc code 28) [0x48, 0x63, 0x53, 0xF8] (o_b7_0 π)
    (.cons rmap%[(2, 55), (3, 3), (4, 4), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 29) [0x81, 0xFA, 0xFF, 0xFF, 0x00, 0x00] (o_b7_1 π)
    (.last rmap%[(2, 55), (3, 3), (4, 4), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 30) [0x7F, 0x01] 1 (t_b7 π)))

theorem instrs_b7_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b7 place___libc_realloc) :=
  .cons (instr_b7_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b7 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b7 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 7) (instrs_b7 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10bab 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 7 (b7 place___libc_realloc) (instrs_b7 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b7_lockstep cm _, fun x hx => hcode x (code_b7 x hx)⟩

noncomputable def instrs_b8 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 8)) (π.pc code 31) [0xF4] 1 (t_b8 π)

theorem instrs_b8_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b8 place___libc_realloc) :=
  .kernel .trap (by kernel_rfl) (by kernel_decide)

theorem code_b8 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 8) (instrs_b8 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10bb7 1 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 8 (b8 place___libc_realloc) (instrs_b8 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b8_lockstep cm _, fun x hx => hcode x (code_b8 x hx)⟩

noncomputable def instrs_b9 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 9)) (π.pc code 32) [0x89, 0xD1] (o_b9_0 π)
    (.cons rmap%[(1, 55), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 33) [0x48, 0x89, 0xD8] (o_b9_1 π)
    (.cons rmap%[(0, 57), (1, 55), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 34) [0xC1, 0xE1, 0x04] (o_b9_2 π)
    (.cons rmap%[(0, 57), (1, 59), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 35) [0x48, 0x63, 0xC9] (o_b9_3 π)
    (.cons rmap%[(0, 57), (1, 61), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 36) [0x48, 0x29, 0xC8] (o_b9_4 π)
    (.cons rmap%[(0, 63), (1, 61), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 37) [0x48, 0x8B, 0x68, 0xF0] (o_b9_5 π)
    (.cons rmap%[(0, 63), (1, 61), (2, 2), (3, 3), (4, 4), (5, 65), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 38) [0x48, 0x8D, 0x48, 0xF0] (o_b9_6 π)
    (.cons rmap%[(0, 63), (1, 67), (2, 2), (3, 3), (4, 4), (5, 65), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 39) [0x48, 0x3B, 0x4D, 0x10] (o_b9_7 π)
    (.last rmap%[(0, 63), (1, 67), (2, 2), (3, 3), (4, 4), (5, 65), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 40) [0x74, 0x01] 1 (t_b9 π)))))))))

theorem instrs_b9_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b9 place___libc_realloc) :=
  .cons (instr_b9_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b9 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b9 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 9) (instrs_b9 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10bb8 28 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b9 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 9 (b9 place___libc_realloc) (instrs_b9 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b9_lockstep cm _, fun x hx => hcode x (code_b9 x hx)⟩

noncomputable def instrs_b10 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 10)) (π.pc code 41) [0xF4] 1 (t_b10 π)

theorem instrs_b10_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b10 place___libc_realloc) :=
  .kernel .trap (by kernel_rfl) (by kernel_decide)

theorem code_b10 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 10) (instrs_b10 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10bd4 1 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b10 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 10 (b10 place___libc_realloc) (instrs_b10 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b10_lockstep cm _, fun x hx => hcode x (code_b10 x hx)⟩

noncomputable def instrs_b11 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 11)) (π.pc code 42) [0x0F, 0xB6, 0x4D, 0x20] (o_b11_0 π)
    (.cons rmap%[(1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 43) [0x83, 0xE1, 0x1F] (o_b11_1 π)
    (.cons rmap%[(1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 44) [0x39, 0xCF] (o_b11_2 π)
    (.last rmap%[(1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 45) [0x7E, 0x01] 1 (t_b11 π))))

theorem instrs_b11_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b11 place___libc_realloc) :=
  .cons (instr_b11_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b11_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b11_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b11 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b11 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 11) (instrs_b11 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10bd5 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b11 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 11 (b11 place___libc_realloc) (instrs_b11 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b11_lockstep cm _, fun x hx => hcode x (code_b11 x hx)⟩

noncomputable def instrs_b12 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 12)) (π.pc code 46) [0xF4] 1 (t_b12 π)

theorem instrs_b12_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b12 place___libc_realloc) :=
  .kernel .trap (by kernel_rfl) (by kernel_decide)

theorem code_b12 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 12) (instrs_b12 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10be0 1 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b12 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 12 (b12 place___libc_realloc) (instrs_b12 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b12_lockstep cm _, fun x hx => hcode x (code_b12 x hx)⟩

noncomputable def instrs_b13 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 13)) (π.pc code 47) [0x8B, 0x45, 0x18] (o_b13_0 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 48) [0x0F, 0xA3, 0xF0] (o_b13_1 π)
    (.last rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 49) [0x73, 0x01] 1 (t_b13 π)))

theorem instrs_b13_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b13 place___libc_realloc) :=
  .cons (instr_b13_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b13_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b13 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b13 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 13) (instrs_b13 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10be1 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b13 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 13 (b13 place___libc_realloc) (instrs_b13 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b13_lockstep cm _, fun x hx => hcode x (code_b13 x hx)⟩

noncomputable def instrs_b14 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 14)) (π.pc code 50) [0xF4] 1 (t_b14 π)

theorem instrs_b14_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b14 place___libc_realloc) :=
  .kernel .trap (by kernel_rfl) (by kernel_decide)

theorem code_b14 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 14) (instrs_b14 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10be9 1 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b14 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 14 (b14 place___libc_realloc) (instrs_b14 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b14_lockstep cm _, fun x hx => hcode x (code_b14 x hx)⟩

noncomputable def instrs_b15 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 15)) (π.pc code 51) [0x8B, 0x45, 0x1C] (o_b15_0 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 52) [0x0F, 0xA3, 0xF0] (o_b15_1 π)
    (.last rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 53) [0x73, 0x01] 1 (t_b15 π)))

theorem instrs_b15_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b15 place___libc_realloc) :=
  .cons (instr_b15_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b15 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b15 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 15) (instrs_b15 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10bea 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b15 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 15 (b15 place___libc_realloc) (instrs_b15 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b15_lockstep cm _, fun x hx => hcode x (code_b15 x hx)⟩

noncomputable def instrs_b16 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 16)) (π.pc code 54) [0xF4] 1 (t_b16 π)

theorem instrs_b16_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b16 place___libc_realloc) :=
  .kernel .trap (by kernel_rfl) (by kernel_decide)

theorem code_b16 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 16) (instrs_b16 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10bf2 1 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b16 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 16 (b16 place___libc_realloc) (instrs_b16 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b16_lockstep cm _, fun x hx => hcode x (code_b16 x hx)⟩

noncomputable def instrs_b17 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 17)) (π.pc code 55) [0x48, 0x89, 0xE8] (o_b17_0 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 56) [0x48, 0x8B, 0x35, 0x03, 0x58, 0x00, 0x00] (o_b17_1 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 57) [0x48, 0x25, 0x00, 0xF0, 0xFF, 0xFF] (o_b17_2 π)
    (.cons rmap%[(0, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 58) [0x48, 0x39, 0x30] (o_b17_3 π)
    (.last rmap%[(0, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 59) [0x74, 0x01] 1 (t_b17 π)))))

theorem instrs_b17_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b17 place___libc_realloc) :=
  .cons (instr_b17_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b17 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b17 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 17) (instrs_b17 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10bf3 21 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b17 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 17 (b17 place___libc_realloc) (instrs_b17 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b17_lockstep cm _, fun x hx => hcode x (code_b17 x hx)⟩

noncomputable def instrs_b18 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 18)) (π.pc code 60) [0xF4] 1 (t_b18 π)

theorem instrs_b18_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b18 place___libc_realloc) :=
  .kernel .trap (by kernel_rfl) (by kernel_decide)

theorem code_b18 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 18) (instrs_b18 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10c08 1 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b18 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 18 (b18 place___libc_realloc) (instrs_b18 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b18_lockstep cm _, fun x hx => hcode x (code_b18 x hx)⟩

noncomputable def instrs_b19 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 19)) (π.pc code 61) [0x0F, 0xB7, 0x4D, 0x20] (o_b19_0 π)
    (.cons rmap%[(1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 62) [0x89, 0xC8] (o_b19_1 π)
    (.cons rmap%[(0, 57), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 63) [0x66, 0xC1, 0xE8, 0x06] (o_b19_2 π)
    (.cons rmap%[(0, 59), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 64) [0x83, 0xE0, 0x3F] (o_b19_3 π)
    (.cons rmap%[(0, 61), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 65) [0x3C, 0x2F] (o_b19_4 π)
    (.last rmap%[(0, 61), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 66) [0x77, 0x49] 1 (t_b19 π))))))

theorem instrs_b19_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b19 place___libc_realloc) :=
  .cons (instr_b19_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b19_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b19_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b19_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b19_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b19 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b19 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 19) (instrs_b19 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10c09 17 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b19 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 19 (b19 place___libc_realloc) (instrs_b19 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b19_lockstep cm _, fun x hx => hcode x (code_b19 x hx)⟩

noncomputable def instrs_b20 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 20)) (π.pc code 67) [0x83, 0xE0, 0x3F] (o_b20_0 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 68) [0x48, 0x8D, 0x35, 0xFC, 0x1C, 0x00, 0x00] (o_b20_1 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 69) [0x0F, 0xB7, 0x0C, 0x46] (o_b20_2 π)
    (.cons rmap%[(0, 55), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 70) [0x89, 0xF8] (o_b20_3 π)
    (.cons rmap%[(0, 61), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 71) [0x0F, 0xAF, 0xC1] (o_b20_4 π)
    (.cons rmap%[(0, 63), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 72) [0x39, 0xC2] (o_b20_5 π)
    (.last rmap%[(0, 63), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 65), (21, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 73) [0x7D, 0x10] 1 (t_b20 π)))))))

theorem instrs_b20_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b20 place___libc_realloc) :=
  .cons (instr_b20_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b20_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b20 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b20 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 20) (instrs_b20 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10c1a 23 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b20 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 20 (b20 place___libc_realloc) (instrs_b20 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b20_lockstep cm _, fun x hx => hcode x (code_b20 x hx)⟩

noncomputable def instrs_b21 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 21)) (π.pc code 74) [0xF4] 1 (t_b21 π)

theorem instrs_b21_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b21 place___libc_realloc) :=
  .kernel .trap (by kernel_rfl) (by kernel_decide)

theorem code_b21 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 21) (instrs_b21 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10c31 1 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b21 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 21 (b21 place___libc_realloc) (instrs_b21 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b21_lockstep cm _, fun x hx => hcode x (code_b21 x hx)⟩

noncomputable def instrs_b22 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 22)) (π.pc code 75) [0x8D, 0x47, 0x01] (o_b22_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 76) [0x0F, 0xAF, 0xC1] (o_b22_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 77) [0x39, 0xC2] (o_b22_2 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 59), (21, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 78) [0x7C, 0x22] 1 (t_b22 π))))

theorem instrs_b22_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b22 place___libc_realloc) :=
  .cons (instr_b22_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b22_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b22_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b22 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b22 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 22) (instrs_b22 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10c41 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b22 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 22 (b22 place___libc_realloc) (instrs_b22 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b22_lockstep cm _, fun x hx => hcode x (code_b22 x hx)⟩

noncomputable def instrs_b23 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 23)) (π.pc code 79) [0xEB, 0x1F] 1 (t_b23 π)

theorem instrs_b23_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b23 place___libc_realloc) :=
  .last (last_b23 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b23 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 23) (instrs_b23 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10c4b 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b23 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 23 (b23 place___libc_realloc) (instrs_b23 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b23_lockstep cm _, fun x hx => hcode x (code_b23 x hx)⟩

noncomputable def instrs_b24 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 24)) (π.pc code 80) [0x48, 0x83, 0xC4, 0x18] (o_b24_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (4, 55), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 81) [0x48, 0x89, 0xF7] (o_b24_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (4, 55), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 82) [0x5B] (o_b24_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 59), (4, 60), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 83) [0x5D] (o_b24_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 59), (4, 63), (5, 62), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 84) [0x41, 0x5C] (o_b24_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 59), (4, 66), (5, 62), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 85) [0x41, 0x5D] (o_b24_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 59), (4, 69), (5, 62), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 86) [0x41, 0x5E] (o_b24_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 59), (4, 72), (5, 62), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 87) [0x41, 0x5F] (o_b24_7 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 59), (4, 75), (5, 62), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 88) [0xE9, 0x0D, 0x5A, 0xFF, 0xFF] 1 (t_b24 π)))))))))

theorem instrs_b24_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b24 place___libc_realloc) :=
  .cons (instr_b24_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b24_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b24_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b24_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b24_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b24_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b24_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b24_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b24 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b24 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 24) (instrs_b24 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10c4d 22 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b24 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 24 (b24 place___libc_realloc) (instrs_b24 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b24_lockstep cm _, fun x hx => hcode x (code_b24 x hx)⟩

noncomputable def instrs_b25 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 25)) (π.pc code 89) [0xF7, 0xD1] (o_b25_0 π)
    (.cons rmap%[(1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 90) [0x66, 0xF7, 0xC1, 0xC0, 0x0F] (o_b25_1 π)
    (.last rmap%[(1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 91) [0x74, 0x01] 1 (t_b25 π)))

theorem instrs_b25_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b25 place___libc_realloc) :=
  .cons (instr_b25_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b25_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b25 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b25 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 25) (instrs_b25 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10c63 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b25 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 25 (b25 place___libc_realloc) (instrs_b25 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b25_lockstep cm _, fun x hx => hcode x (code_b25 x hx)⟩

noncomputable def instrs_b26 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 26)) (π.pc code 92) [0xF4] 1 (t_b26 π)

theorem instrs_b26_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b26 place___libc_realloc) :=
  .kernel .trap (by kernel_rfl) (by kernel_decide)

theorem code_b26 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 26) (instrs_b26 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10c6c 1 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b26 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 26 (b26 place___libc_realloc) (instrs_b26 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b26_lockstep cm _, fun x hx => hcode x (code_b26 x hx)⟩

noncomputable def instrs_b27 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 27)) (π.pc code 93) [0x48, 0x81, 0x7D, 0x20, 0xFF, 0x0F, 0x00, 0x00] (o_b27_0 π)
    (.last rmap%[(2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 94) [0x0F, 0x86, 0xDD, 0x01, 0x00, 0x00] 1 (t_b27 π))

theorem instrs_b27_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b27 place___libc_realloc) :=
  .cons (instr_b27_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b27 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b27 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 27) (instrs_b27 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10c6d 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b27 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 27 (b27 place___libc_realloc) (instrs_b27 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b27_lockstep cm _, fun x hx => hcode x (code_b27 x hx)⟩

noncomputable def instrs_b28 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 28)) (π.pc code 95) [0x48, 0x8B, 0x45, 0x20] (o_b28_0 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 96) [0x48, 0x25, 0x00, 0xF0, 0xFF, 0xFF] (o_b28_1 π)
    (.cons rmap%[(0, 57), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 97) [0x48, 0x89, 0xC1] (o_b28_2 π)
    (.cons rmap%[(0, 57), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 98) [0x48, 0xC1, 0xE9, 0x04] (o_b28_3 π)
    (.cons rmap%[(0, 57), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 99) [0x48, 0x83, 0xE9, 0x01] (o_b28_4 π)
    (.cons rmap%[(0, 57), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 100) [0x48, 0x39, 0xD1] (o_b28_5 π)
    (.last rmap%[(0, 57), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 101) [0x0F, 0x83, 0x09, 0x03, 0x00, 0x00] 1 (t_b28 π)))))))

theorem instrs_b28_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b28 place___libc_realloc) :=
  .cons (instr_b28_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b28_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b28_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b28_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b28_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b28_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b28 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b28 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 28) (instrs_b28 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10c7b 30 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b28 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 28 (b28 place___libc_realloc) (instrs_b28 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b28_lockstep cm _, fun x hx => hcode x (code_b28 x hx)⟩

noncomputable def instrs_b29 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 29)) (π.pc code 102) [0xF4] 1 (t_b29 π)

theorem instrs_b29_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b29 place___libc_realloc) :=
  .kernel .trap (by kernel_rfl) (by kernel_decide)

theorem code_b29 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 29) (instrs_b29 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10c99 1 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b29 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 29 (b29 place___libc_realloc) (instrs_b29 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b29_lockstep cm _, fun x hx => hcode x (code_b29 x hx)⟩

noncomputable def instrs_b30 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 30)) (π.pc code 103) [0x48, 0x83, 0xE8, 0x10] (o_b30_0 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 104) [0xE9, 0xAE, 0x01, 0x00, 0x00] 1 (t_b30 π))

theorem instrs_b30_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b30 place___libc_realloc) :=
  .cons (instr_b30_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b30 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b30 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 30) (instrs_b30 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10cc5 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b30 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 30 (b30 place___libc_realloc) (instrs_b30 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b30_lockstep cm _, fun x hx => hcode x (code_b30 x hx)⟩

noncomputable def instrs_b31 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 31)) (π.pc code 105) [0x3C, 0x05] (o_b31_0 π)
    (.last rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 106) [0x74, 0x01] 1 (t_b31 π))

theorem instrs_b31_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b31 place___libc_realloc) :=
  .cons (instr_b31_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b31 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b31 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 31) (instrs_b31 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10cce 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b31 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 31 (b31 place___libc_realloc) (instrs_b31 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b31_lockstep cm _, fun x hx => hcode x (code_b31 x hx)⟩

noncomputable def instrs_b32 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 32)) (π.pc code 107) [0xF4] 1 (t_b32 π)

theorem instrs_b32_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b32 place___libc_realloc) :=
  .kernel .trap (by kernel_rfl) (by kernel_decide)

theorem code_b32 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 32) (instrs_b32 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10cd2 1 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b32 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 32 (b32 place___libc_realloc) (instrs_b32 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b32_lockstep cm _, fun x hx => hcode x (code_b32 x hx)⟩

noncomputable def instrs_b33 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 33)) (π.pc code 108) [0x8B, 0x42, 0xFC] (o_b33_0 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 109) [0x48, 0x83, 0xF8, 0x04] (o_b33_1 π)
    (.last rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 110) [0x77, 0x01] 1 (t_b33 π)))

theorem instrs_b33_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b33 place___libc_realloc) :=
  .cons (instr_b33_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b33_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b33 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b33 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 33) (instrs_b33 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10cd3 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b33 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 33 (b33 place___libc_realloc) (instrs_b33 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b33_lockstep cm _, fun x hx => hcode x (code_b33 x hx)⟩

noncomputable def instrs_b34 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 34)) (π.pc code 111) [0xF4] 1 (t_b34 π)

theorem instrs_b34_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b34 place___libc_realloc) :=
  .kernel .trap (by kernel_rfl) (by kernel_decide)

theorem code_b34 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 34) (instrs_b34 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10cdc 1 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b34 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 34 (b34 place___libc_realloc) (instrs_b34 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b34_lockstep cm _, fun x hx => hcode x (code_b34 x hx)⟩

noncomputable def instrs_b35 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 35)) (π.pc code 112) [0x80, 0x7A, 0xFB, 0x00] (o_b35_0 π)
    (.last rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 113) [0x0F, 0x84, 0xBB, 0x01, 0x00, 0x00] 1 (t_b35 π))

theorem instrs_b35_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b35 place___libc_realloc) :=
  .cons (instr_b35_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b35 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b35 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 35) (instrs_b35 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10cdd 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b35 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 35 (b35 place___libc_realloc) (instrs_b35 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b35_lockstep cm _, fun x hx => hcode x (code_b35 x hx)⟩

noncomputable def instrs_b36 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 36)) (π.pc code 114) [0xF4] 1 (t_b36 π)

theorem instrs_b36_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b36 place___libc_realloc) :=
  .kernel .trap (by kernel_rfl) (by kernel_decide)

theorem code_b36 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 36) (instrs_b36 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10ce7 1 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b36 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 36 (b36 place___libc_realloc) (instrs_b36 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b36_lockstep cm _, fun x hx => hcode x (code_b36 x hx)⟩

noncomputable def instrs_b37 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 37)) (π.pc code 115) [0xE8, 0xDF, 0xAD, 0xFF, 0xFF] 1 (t_b37 π)

theorem instrs_b37_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b37 place___libc_realloc) :=
  .last (last_b37 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b37 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 37) (instrs_b37 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10ced 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b37 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 37 (b37 place___libc_realloc) (instrs_b37 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b37_lockstep cm _, fun x hx => hcode x (code_b37 x hx)⟩

noncomputable def instrs_b38 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 38)) (π.pc code 116) [0x31, 0xED] (o_b38_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 117) [0xC7, 0x00, 0x0C, 0x00, 0x00, 0x00] (o_b38_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 118) [0xE9, 0xD5, 0x00, 0x00, 0x00] 1 (t_b38 π)))

theorem instrs_b38_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b38 place___libc_realloc) :=
  .cons (instr_b38_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b38_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b38 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b38 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 38) (instrs_b38 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10cf2 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b38 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 38 (b38 place___libc_realloc) (instrs_b38 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b38_lockstep cm _, fun x hx => hcode x (code_b38 x hx)⟩

noncomputable def instrs_b39 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 39)) (π.pc code 119) [0x49, 0x8D, 0x7C, 0x24, 0x03] (o_b39_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 120) [0x48, 0x89, 0xF8] (o_b39_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 121) [0x48, 0xC1, 0xE8, 0x04] (o_b39_2 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 122) [0x48, 0x81, 0xFF, 0x9F, 0x00, 0x00, 0x00] (o_b39_3 π)
    (.last rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 123) [0x0F, 0x86, 0xCE, 0x00, 0x00, 0x00] 1 (t_b39 π)))))

theorem instrs_b39_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b39 place___libc_realloc) :=
  .cons (instr_b39_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b39_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b39_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b39_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b39 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b39 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 39) (instrs_b39 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10cff 25 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b39 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 39 (b39 place___libc_realloc) (instrs_b39 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b39_lockstep cm _, fun x hx => hcode x (code_b39 x hx)⟩

noncomputable def instrs_b40 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 40)) (π.pc code 124) [0x48, 0x8D, 0x78, 0x01] (o_b40_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 125) [0x4C, 0x8D, 0x0D, 0xFD, 0x1B, 0x00, 0x00] (o_b40_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 126) [0x41, 0x89, 0xF8] (o_b40_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 59), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 127) [0x89, 0xF8] (o_b40_3 π)
    (.cons rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 59), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 128) [0x41, 0xD1, 0xE8] (o_b40_4 π)
    (.cons rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 63), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 129) [0xC1, 0xE8, 0x02] (o_b40_5 π)
    (.cons rmap%[(0, 65), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 63), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 130) [0x44, 0x09, 0xC0] (o_b40_6 π)
    (.cons rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 63), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 131) [0x41, 0x89, 0xC0] (o_b40_7 π)
    (.cons rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 69), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 132) [0x41, 0xC1, 0xE8, 0x02] (o_b40_8 π)
    (.cons rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 71), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 133) [0x44, 0x09, 0xC0] (o_b40_9 π)
    (.cons rmap%[(0, 73), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 71), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 134) [0x41, 0x89, 0xC0] (o_b40_10 π)
    (.cons rmap%[(0, 73), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 75), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 135) [0x41, 0xC1, 0xE8, 0x04] (o_b40_11 π)
    (.cons rmap%[(0, 73), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 77), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 136) [0x44, 0x09, 0xC0] (o_b40_12 π)
    (.cons rmap%[(0, 79), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 77), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 137) [0x41, 0x89, 0xC0] (o_b40_13 π)
    (.last rmap%[(0, 79), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 81), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 138) [0x41, 0xC1, 0xE8, 0x08] 1 (t_b40 π)))))))))))))))

theorem instrs_b40_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b40 place___libc_realloc) :=
  .cons (instr_b40_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b40_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b40_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b40_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b40_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b40_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b40_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b40_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b40_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b40_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b40_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b40_11 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b40_12 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b40_13 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b40 cm blockCode) (List.cons_ne_nil _ _)))))))))))))))

theorem code_b40 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 40) (instrs_b40 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10d18 52 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b40 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 40 (b40 place___libc_realloc) (instrs_b40 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b40_lockstep cm _, fun x hx => hcode x (code_b40 x hx)⟩

noncomputable def instrs_b41 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 41)) (π.pc code 139) [0x44, 0x09, 0xC0] (o_b41_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 140) [0x44, 0x8D, 0x40, 0x01] (o_b41_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 141) [0xF7, 0xD0] (o_b41_2 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 142) [0x44, 0x21, 0xC0] (o_b41_3 π)
    (.cons rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 143) [0x4C, 0x8D, 0x05, 0x61, 0x38, 0x00, 0x00] (o_b41_4 π)
    (.cons rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 63), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 144) [0x69, 0xC0, 0x29, 0xE6, 0x6B, 0x07] (o_b41_5 π)
    (.cons rmap%[(0, 65), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 63), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 145) [0xC1, 0xE8, 0x1B] (o_b41_6 π)
    (.cons rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 63), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 146) [0x41, 0x0F, 0xBE, 0x04, 0x00] (o_b41_7 π)
    (.cons rmap%[(0, 69), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 63), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 147) [0x44, 0x8D, 0x04, 0x85, 0xFC, 0xFF, 0xFF, 0xFF] (o_b41_8 π)
    (.cons rmap%[(0, 69), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 71), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 148) [0x41, 0x8D, 0x40, 0x01] (o_b41_9 π)
    (.cons rmap%[(0, 73), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 71), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 149) [0x4C, 0x63, 0xD0] (o_b41_10 π)
    (.cons rmap%[(0, 73), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 71), (9, 9), (10, 75), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 150) [0x47, 0x0F, 0xB7, 0x14, 0x51] (o_b41_11 π)
    (.cons rmap%[(0, 73), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 71), (9, 9), (10, 77), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 151) [0x49, 0x39, 0xFA] (o_b41_12 π)
    (.last rmap%[(0, 73), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 71), (9, 9), (10, 77), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 79), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 152) [0x73, 0x08] 1 (t_b41 π))))))))))))))

theorem instrs_b41_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b41 place___libc_realloc) :=
  .cons (instr_b41_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_11 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b41_12 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b41 cm blockCode) (List.cons_ne_nil _ _))))))))))))))

theorem code_b41 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 41) (instrs_b41 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10d4c 58 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b41 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 41 (b41 place___libc_realloc) (instrs_b41 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b41_lockstep cm _, fun x hx => hcode x (code_b41 x hx)⟩

noncomputable def instrs_b42 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 42)) (π.pc code 153) [0x41, 0x8D, 0x40, 0x03] (o_b42_0 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 154) [0x41, 0x83, 0xC0, 0x02] 1 (t_b42 π))

theorem instrs_b42_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b42 place___libc_realloc) :=
  .cons (instr_b42_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b42 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b42 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 42) (instrs_b42 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10d86 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b42 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 42 (b42 place___libc_realloc) (instrs_b42 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b42_lockstep cm _, fun x hx => hcode x (code_b42 x hx)⟩

noncomputable def instrs_b43 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 43)) (π.pc code 155) [0x4D, 0x63, 0xC0] (o_b43_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 156) [0x47, 0x0F, 0xB7, 0x04, 0x41] (o_b43_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 157) [0x49, 0x39, 0xF8] (o_b43_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 158) [0x83, 0xD0, 0x00] 1 (t_b43 π))))

theorem instrs_b43_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b43 place___libc_realloc) :=
  .cons (instr_b43_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b43_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b43_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b43 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b43 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 43) (instrs_b43 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10d8e 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b43 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 43 (b43 place___libc_realloc) (instrs_b43 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b43_lockstep cm _, fun x hx => hcode x (code_b43 x hx)⟩

noncomputable def instrs_b44 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 44)) (π.pc code 159) [0x40, 0x0F, 0xB6, 0xF6] (o_b44_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 160) [0x39, 0xC6] (o_b44_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 161) [0x7E, 0x47] 1 (t_b44 π)))

theorem instrs_b44_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b44 place___libc_realloc) :=
  .cons (instr_b44_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b44_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b44 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b44 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 44) (instrs_b44 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10d9c 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b44 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 44 (b44 place___libc_realloc) (instrs_b44 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b44_lockstep cm _, fun x hx => hcode x (code_b44 x hx)⟩

noncomputable def instrs_b45 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 45)) (π.pc code 162) [0x4C, 0x89, 0xE7] (o_b45_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 163) [0xE8, 0xC4, 0x58, 0xFF, 0xFF] 1 (t_b45 π))

theorem instrs_b45_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b45 place___libc_realloc) :=
  .cons (instr_b45_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b45 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b45 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 45) (instrs_b45 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10da4 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b45 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 45 (b45 place___libc_realloc) (instrs_b45 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b45_lockstep cm _, fun x hx => hcode x (code_b45 x hx)⟩

noncomputable def instrs_b46 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 46)) (π.pc code 164) [0x48, 0x89, 0xC5] (o_b46_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 165) [0x48, 0x85, 0xC0] (o_b46_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 166) [0x74, 0x20] 1 (t_b46 π)))

theorem instrs_b46_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b46 place___libc_realloc) :=
  .cons (instr_b46_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b46_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b46 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b46 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 46) (instrs_b46 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10dac 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b46 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 46 (b46 place___libc_realloc) (instrs_b46 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b46_lockstep cm _, fun x hx => hcode x (code_b46 x hx)⟩

noncomputable def instrs_b47 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 47)) (π.pc code 167) [0x49, 0x29, 0xDD] (o_b47_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 168) [0x4C, 0x89, 0xE2] (o_b47_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 169) [0x48, 0x89, 0xC7] (o_b47_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 170) [0x48, 0x89, 0xDE] (o_b47_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 61), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 171) [0x4D, 0x39, 0xE5] (o_b47_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 61), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 172) [0x49, 0x0F, 0x46, 0xD5] (o_b47_5 π)
    (.last rmap%[(0, 0), (1, 1), (2, 66), (3, 3), (4, 4), (5, 5), (6, 61), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 173) [0xE8, 0xCE, 0xA6, 0xFF, 0xFF] 1 (t_b47 π)))))))

theorem instrs_b47_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b47 place___libc_realloc) :=
  .cons (instr_b47_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b47_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b47_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b47_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b47_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b47_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b47 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b47 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 47) (instrs_b47 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10db4 24 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b47 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 47 (b47 place___libc_realloc) (instrs_b47 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b47_lockstep cm _, fun x hx => hcode x (code_b47 x hx)⟩

noncomputable def instrs_b48 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 48)) (π.pc code 174) [0x48, 0x89, 0xDF] (o_b48_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 175) [0xE8, 0x56, 0x4A, 0xFF, 0xFF] 1 (t_b48 π))

theorem instrs_b48_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b48 place___libc_realloc) :=
  .cons (instr_b48_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b48 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b48 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 48) (instrs_b48 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10dcc 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b48 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 48 (b48 place___libc_realloc) (instrs_b48 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b48_lockstep cm _, fun x hx => hcode x (code_b48 x hx)⟩

noncomputable def instrs_b49 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 49)) (π.pc code 176) [0x48, 0x83, 0xC4, 0x18] (o_b49_0 π)
    (.cons rmap%[(1, 1), (2, 2), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 177) [0x48, 0x89, 0xE8] (o_b49_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 178) [0x5B] (o_b49_2 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 60), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 179) [0x5D] (o_b49_3 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 63), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 180) [0x41, 0x5C] (o_b49_4 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 66), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 181) [0x41, 0x5D] (o_b49_5 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 69), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 182) [0x41, 0x5E] (o_b49_6 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 72), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 183) [0x41, 0x5F] (o_b49_7 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 75), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 184) [0xC3] 1 (t_b49 π)))))))))

theorem instrs_b49_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b49 place___libc_realloc) :=
  .cons (instr_b49_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b49_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b49_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b49_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b49_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b49_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b49_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b49_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b49 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b49 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 49) (instrs_b49 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10dd4 18 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b49 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 49 (b49 place___libc_realloc) (instrs_b49 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b49_lockstep cm _, fun x hx => hcode x (code_b49 x hx)⟩

noncomputable def instrs_b50 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 50)) (π.pc code 185) [0x83, 0xC0, 0x01] (o_b50_0 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 186) [0xEB, 0xB1] 1 (t_b50 π))

theorem instrs_b50_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b50 place___libc_realloc) :=
  .cons (instr_b50_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b50 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b50 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 50) (instrs_b50 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10de6 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b50 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 50 (b50 place___libc_realloc) (instrs_b50 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b50_lockstep cm _, fun x hx => hcode x (code_b50 x hx)⟩

noncomputable def instrs_b51 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 51)) (π.pc code 187) [0x31, 0xF6] (o_b51_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 188) [0x44, 0x29, 0xE1] (o_b51_1 π)
    (.last rmap%[(1, 57), (2, 2), (3, 3), (4, 4), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 189) [0x74, 0x14] 1 (t_b51 π)))

theorem instrs_b51_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b51 place___libc_realloc) :=
  .cons (instr_b51_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b51_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b51 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b51 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 51) (instrs_b51 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10deb 7 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b51 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 51 (b51 place___libc_realloc) (instrs_b51 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b51_lockstep cm _, fun x hx => hcode x (code_b51 x hx)⟩

noncomputable def instrs_b52 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 52)) (π.pc code 190) [0x89, 0xC8] (o_b52_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 191) [0xF7, 0xD8] (o_b52_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 192) [0x48, 0x98] (o_b52_2 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 193) [0xC6, 0x04, 0x02, 0x00] (o_b52_3 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 194) [0x83, 0xF9, 0x04] (o_b52_4 π)
    (.last rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 62), (20, 63), (21, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 195) [0x7F, 0x16] 1 (t_b52 π))))))

theorem instrs_b52_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b52 place___libc_realloc) :=
  .cons (instr_b52_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b52_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b52_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b52_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b52_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b52 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b52 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 52) (instrs_b52 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10df2 15 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b52 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 52 (b52 place___libc_realloc) (instrs_b52 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b52_lockstep cm _, fun x hx => hcode x (code_b52 x hx)⟩

noncomputable def instrs_b53 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 53)) (π.pc code 196) [0x89, 0xCE] (o_b53_0 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 197) [0xC1, 0xE6, 0x05] 1 (t_b53 π))

theorem instrs_b53_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b53 place___libc_realloc) :=
  .cons (instr_b53_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b53 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b53 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 53) (instrs_b53 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10e01 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b53 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 53 (b53 place___libc_realloc) (instrs_b53 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b53_lockstep cm _, fun x hx => hcode x (code_b53 x hx)⟩

noncomputable def instrs_b54 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 54)) (π.pc code 198) [0x0F, 0xB6, 0x43, 0xFD] (o_b54_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 199) [0x48, 0x89, 0xDD] (o_b54_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 200) [0x83, 0xE0, 0x1F] (o_b54_2 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 201) [0x01, 0xF0] (o_b54_3 π)
    (.cons rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 202) [0x88, 0x43, 0xFD] (o_b54_4 π)
    (.last rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 203) [0xEB, 0xBD] 1 (t_b54 π))))))

theorem instrs_b54_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b54 place___libc_realloc) :=
  .cons (instr_b54_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b54_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b54_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b54_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b54_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b54 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b54 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 54) (instrs_b54 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10e06 17 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b54 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 54 (b54 place___libc_realloc) (instrs_b54 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b54_lockstep cm _, fun x hx => hcode x (code_b54 x hx)⟩

noncomputable def instrs_b55 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 55)) (π.pc code 204) [0x89, 0x4A, 0xFC] (o_b55_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 205) [0xBE, 0xA0, 0xFF, 0xFF, 0xFF] (o_b55_1 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 56), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 206) [0xC6, 0x42, 0xFB, 0x00] (o_b55_2 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 56), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 207) [0xEB, 0xE1] 1 (t_b55 π))))

theorem instrs_b55_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b55 place___libc_realloc) :=
  .cons (instr_b55_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b55_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b55_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b55 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b55 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 55) (instrs_b55 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10e17 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b55 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 55 (b55 place___libc_realloc) (instrs_b55 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b55_lockstep cm _, fun x hx => hcode x (code_b55 x hx)⟩

noncomputable def instrs_b56 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 56)) (π.pc code 208) [0xB9, 0x01, 0x00, 0x00, 0x00] (o_b56_0 π)
    (.cons rmap%[(1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 209) [0x4C, 0x89, 0xFA] (o_b56_1 π)
    (.cons rmap%[(1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 210) [0x31, 0xC0] (o_b56_2 π)
    (.cons rmap%[(0, 59), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 211) [0x4C, 0x89, 0x44, 0x24, 0x08] (o_b56_3 π)
    (.last rmap%[(0, 59), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 212) [0xE8, 0x82, 0x01, 0x00, 0x00] 1 (t_b56 π)))))

theorem instrs_b56_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b56 place___libc_realloc) :=
  .cons (instr_b56_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b56_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b56_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b56_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b56 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b56 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 56) (instrs_b56 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10e25 20 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b56 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 56 (b56 place___libc_realloc) (instrs_b56 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b56_lockstep cm _, fun x hx => hcode x (code_b56 x hx)⟩

noncomputable def instrs_b57 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 57)) (π.pc code 213) [0x4C, 0x8B, 0x44, 0x24, 0x08] (o_b57_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 214) [0x48, 0x89, 0xC7] (o_b57_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 215) [0xE9, 0xEF, 0x00, 0x00, 0x00] 1 (t_b57 π)))

theorem instrs_b57_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b57 place___libc_realloc) :=
  .cons (instr_b57_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b57_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b57 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b57 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 57) (instrs_b57 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10e39 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b57 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 57 (b57 place___libc_realloc) (instrs_b57 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b57_lockstep cm _, fun x hx => hcode x (code_b57 x hx)⟩

noncomputable def instrs_b58 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 58)) (π.pc code 216) [0x44, 0x89, 0x7F, 0xFC] (o_b58_0 π)
    (.cons rmap%[(1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 217) [0xBA, 0xA0, 0xFF, 0xFF, 0xFF] (o_b58_1 π)
    (.cons rmap%[(1, 1), (2, 56), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 218) [0xC6, 0x47, 0xFB, 0x00] (o_b58_2 π)
    (.last rmap%[(1, 1), (2, 56), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 219) [0xE9, 0x39, 0x01, 0x00, 0x00] 1 (t_b58 π))))

theorem instrs_b58_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b58 place___libc_realloc) :=
  .cons (instr_b58_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b58_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b58_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b58 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b58 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 58) (instrs_b58 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10e46 18 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b58 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 58 (b58 place___libc_realloc) (instrs_b58 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b58_lockstep cm _, fun x hx => hcode x (code_b58 x hx)⟩

noncomputable def instrs_b59 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 59)) (π.pc code 220) [0x0F, 0xB6, 0x4B, 0xFD] (o_b59_0 π)
    (.cons rmap%[(1, 55), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 221) [0x89, 0xCA] (o_b59_1 π)
    (.last rmap%[(1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 222) [0x83, 0xE2, 0x1F] 1 (t_b59 π)))

theorem instrs_b59_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b59 place___libc_realloc) :=
  .cons (instr_b59_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b59_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b59 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b59 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 59) (instrs_b59 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10e58 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b59 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 59 (b59 place___libc_realloc) (instrs_b59 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b59_lockstep cm _, fun x hx => hcode x (code_b59 x hx)⟩

noncomputable def instrs_b60 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 60)) (π.pc code 223) [0x0F, 0xB7, 0x45, 0x20] (o_b60_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 224) [0x48, 0x8D, 0x35, 0xB4, 0x1A, 0x00, 0x00] (o_b60_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 225) [0x66, 0xC1, 0xE8, 0x06] (o_b60_2 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 226) [0x83, 0xE0, 0x3F] (o_b60_3 π)
    (.cons rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 227) [0x0F, 0xB7, 0x04, 0x46] (o_b60_4 π)
    (.cons rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 228) [0xC1, 0xE0, 0x04] (o_b60_5 π)
    (.last rmap%[(0, 65), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 229) [0x48, 0x98] 1 (t_b60 π)))))))

theorem instrs_b60_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b60 place___libc_realloc) :=
  .cons (instr_b60_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b60_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b60_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b60_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b60_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b60_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b60 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b60 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 60) (instrs_b60 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10e61 27 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b60 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 60 (b60 place___libc_realloc) (instrs_b60 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b60_lockstep cm _, fun x hx => hcode x (code_b60 x hx)⟩

noncomputable def instrs_b61 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 61)) (π.pc code 230) [0x0F, 0xB6, 0xD2] (o_b61_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 231) [0x48, 0x8B, 0x75, 0x10] (o_b61_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 232) [0x48, 0x0F, 0xAF, 0xD0] (o_b61_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 57), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 233) [0x4C, 0x8D, 0x44, 0x16, 0x10] (o_b61_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 57), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 234) [0x49, 0x8D, 0x54, 0x00, 0xFC] (o_b61_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 57), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 235) [0x89, 0xC8] (o_b61_5 π)
    (.cons rmap%[(0, 65), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 57), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 236) [0xC0, 0xE8, 0x05] (o_b61_6 π)
    (.cons rmap%[(0, 67), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 57), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 237) [0x80, 0xF9, 0x9F] (o_b61_7 π)
    (.last rmap%[(0, 67), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 57), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 69), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 238) [0x0F, 0x87, 0x2F, 0xFE, 0xFF, 0xFF] 1 (t_b61 π)))))))))

theorem instrs_b61_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b61 place___libc_realloc) :=
  .cons (instr_b61_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b61_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b61_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b61_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b61_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b61_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b61_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b61_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b61 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b61 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 61) (instrs_b61 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10e7c 35 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b61 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 61 (b61 place___libc_realloc) (instrs_b61 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b61_lockstep cm _, fun x hx => hcode x (code_b61 x hx)⟩

noncomputable def instrs_b62 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 62)) (π.pc code 239) [0x0F, 0xB6, 0xC0] 1 (t_b62 π)

theorem instrs_b62_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b62 place___libc_realloc) :=
  .last (last_b62 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b62 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 62) (instrs_b62 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10e9f 3 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b62 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 62 (b62 place___libc_realloc) (instrs_b62 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b62_lockstep cm _, fun x hx => hcode x (code_b62 x hx)⟩

noncomputable def instrs_b63 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 63)) (π.pc code 240) [0x48, 0x89, 0xD1] (o_b63_0 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 241) [0x48, 0x29, 0xD9] (o_b63_1 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 242) [0x48, 0x39, 0xC1] (o_b63_2 π)
    (.last rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 243) [0x73, 0x01] 1 (t_b63 π))))

theorem instrs_b63_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b63 place___libc_realloc) :=
  .cons (instr_b63_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b63_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b63_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b63 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b63 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 63) (instrs_b63 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10ea2 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b63 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 63 (b63 place___libc_realloc) (instrs_b63 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b63_lockstep cm _, fun x hx => hcode x (code_b63 x hx)⟩

noncomputable def instrs_b64 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 64)) (π.pc code 244) [0xF4] 1 (t_b64 π)

theorem instrs_b64_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b64 place___libc_realloc) :=
  .kernel .trap (by kernel_rfl) (by kernel_decide)

theorem code_b64 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 64) (instrs_b64 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10ead 1 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b64 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 64 (b64 place___libc_realloc) (instrs_b64 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b64_lockstep cm _, fun x hx => hcode x (code_b64 x hx)⟩

noncomputable def instrs_b65 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 65)) (π.pc code 245) [0x49, 0x89, 0xD5] (o_b65_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 246) [0x49, 0x29, 0xC5] (o_b65_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 247) [0x41, 0x80, 0x7D, 0x00, 0x00] (o_b65_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 248) [0x74, 0x01] 1 (t_b65 π))))

theorem instrs_b65_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b65 place___libc_realloc) :=
  .cons (instr_b65_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b65_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b65_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b65 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b65 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 65) (instrs_b65 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10eae 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b65 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 65 (b65 place___libc_realloc) (instrs_b65 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b65_lockstep cm _, fun x hx => hcode x (code_b65 x hx)⟩

noncomputable def instrs_b66 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 66)) (π.pc code 249) [0xF4] 1 (t_b66 π)

theorem instrs_b66_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b66 place___libc_realloc) :=
  .kernel .trap (by kernel_rfl) (by kernel_decide)

theorem code_b66 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 66) (instrs_b66 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10ebb 1 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b66 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 66 (b66 place___libc_realloc) (instrs_b66 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b66_lockstep cm _, fun x hx => hcode x (code_b66 x hx)⟩

noncomputable def instrs_b67 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 67)) (π.pc code 250) [0x80, 0x3A, 0x00] (o_b67_0 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 251) [0x74, 0x01] 1 (t_b67 π))

theorem instrs_b67_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b67 place___libc_realloc) :=
  .cons (instr_b67_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b67 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b67 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 67) (instrs_b67 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10ebc 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b67 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 67 (b67 place___libc_realloc) (instrs_b67 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b67_lockstep cm _, fun x hx => hcode x (code_b67 x hx)⟩

noncomputable def instrs_b68 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 68)) (π.pc code 252) [0xF4] 1 (t_b68 π)

theorem instrs_b68_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b68 place___libc_realloc) :=
  .kernel .trap (by kernel_rfl) (by kernel_decide)

theorem code_b68 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 68) (instrs_b68 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10ec1 1 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b68 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 68 (b68 place___libc_realloc) (instrs_b68 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b68_lockstep cm _, fun x hx => hcode x (code_b68 x hx)⟩

noncomputable def instrs_b69 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 69)) (π.pc code 253) [0x0F, 0xB7, 0x7D, 0x20] (o_b69_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 254) [0xB8, 0xEB, 0xFF, 0x01, 0x00] (o_b69_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 255) [0x89, 0xFE] (o_b69_2 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 256) [0x66, 0xC1, 0xEE, 0x06] (o_b69_3 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 257) [0x83, 0xE6, 0x3F] (o_b69_4 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 258) [0x48, 0x39, 0xC1] (o_b69_5 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 65), (19, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 259) [0x48, 0x0F, 0x46, 0xC1] (o_b69_6 π)
    (.cons rmap%[(0, 68), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 65), (19, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 260) [0x4C, 0x39, 0xE0] (o_b69_7 π)
    (.last rmap%[(0, 68), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 261) [0x0F, 0x83, 0x1B, 0xFE, 0xFF, 0xFF] 1 (t_b69 π)))))))))

theorem instrs_b69_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b69 place___libc_realloc) :=
  .cons (instr_b69_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b69_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b69_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b69_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b69_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b69_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b69_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b69_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b69 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b69 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 69) (instrs_b69 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10ec2 34 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b69 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 69 (b69 place___libc_realloc) (instrs_b69 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b69_lockstep cm _, fun x hx => hcode x (code_b69 x hx)⟩

noncomputable def instrs_b70 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 70)) (π.pc code 262) [0x49, 0x81, 0xFC, 0xEB, 0xFF, 0x01, 0x00] (o_b70_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 263) [0x0F, 0x86, 0xB3, 0xFE, 0xFF, 0xFF] 1 (t_b70 π))

theorem instrs_b70_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b70 place___libc_realloc) :=
  .cons (instr_b70_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b70 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b70 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 70) (instrs_b70 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10ee4 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b70 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 70 (b70 place___libc_realloc) (instrs_b70 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b70_lockstep cm _, fun x hx => hcode x (code_b70 x hx)⟩

noncomputable def instrs_b71 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 71)) (π.pc code 264) [0x40, 0x80, 0xFE, 0x2F] (o_b71_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 265) [0x0F, 0x86, 0xA9, 0xFE, 0xFF, 0xFF] 1 (t_b71 π))

theorem instrs_b71_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b71 place___libc_realloc) :=
  .cons (instr_b71_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b71 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b71 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 71) (instrs_b71 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10ef1 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b71 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 71 (b71 place___libc_realloc) (instrs_b71 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b71_lockstep cm _, fun x hx => hcode x (code_b71 x hx)⟩

noncomputable def instrs_b72 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 72)) (π.pc code 266) [0xF7, 0xD7] (o_b72_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 267) [0x66, 0xF7, 0xC7, 0xC0, 0x0F] (o_b72_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 268) [0x74, 0x01] 1 (t_b72 π)))

theorem instrs_b72_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b72 place___libc_realloc) :=
  .cons (instr_b72_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b72_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b72 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b72 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 72) (instrs_b72 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10efb 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b72 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 72 (b72 place___libc_realloc) (instrs_b72 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b72_lockstep cm _, fun x hx => hcode x (code_b72 x hx)⟩

noncomputable def instrs_b73 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 73)) (π.pc code 269) [0xF4] 1 (t_b73 π)

theorem instrs_b73_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b73 place___libc_realloc) :=
  .kernel .trap (by kernel_rfl) (by kernel_decide)

theorem code_b73 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 73) (instrs_b73 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10f04 1 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b73 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 73 (b73 place___libc_realloc) (instrs_b73 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b73_lockstep cm _, fun x hx => hcode x (code_b73 x hx)⟩

noncomputable def instrs_b74 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 74)) (π.pc code 270) [0x49, 0x89, 0xDE] (o_b74_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 271) [0x48, 0x8B, 0x75, 0x20] (o_b74_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 272) [0x48, 0x8B, 0x7D, 0x10] (o_b74_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 273) [0x4D, 0x29, 0xC6] (o_b74_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 274) [0x4F, 0x8D, 0x84, 0x26, 0x13, 0x10, 0x00, 0x00] (o_b74_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 275) [0x48, 0x81, 0xE6, 0x00, 0xF0, 0xFF, 0xFF] (o_b74_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 65), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 276) [0x4D, 0x89, 0xC7] (o_b74_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 65), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 277) [0x49, 0x81, 0xE7, 0x00, 0xF0, 0xFF, 0xFF] (o_b74_7 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 65), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 278) [0x4C, 0x39, 0xFE] (o_b74_8 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 65), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 69), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 279) [0x0F, 0x85, 0xF0, 0xFE, 0xFF, 0xFF] 1 (t_b74 π))))))))))

theorem instrs_b74_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b74 place___libc_realloc) :=
  .cons (instr_b74_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b74_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b74_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b74_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b74_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b74_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b74_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b74_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b74_8 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b74 cm blockCode) (List.cons_ne_nil _ _))))))))))

theorem code_b74 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 74) (instrs_b74 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10f05 48 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b74 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 74 (b74 place___libc_realloc) (instrs_b74 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b74_lockstep cm _, fun x hx => hcode x (code_b74 x hx)⟩

noncomputable def instrs_b75 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 75)) (π.pc code 280) [0x48, 0x83, 0xFF, 0xFF] (o_b75_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 281) [0x0F, 0x84, 0x65, 0xFE, 0xFF, 0xFF] 1 (t_b75 π))

theorem instrs_b75_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b75 place___libc_realloc) :=
  .cons (instr_b75_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b75 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b75 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 75) (instrs_b75 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10f35 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b75 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 75 (b75 place___libc_realloc) (instrs_b75 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b75_lockstep cm _, fun x hx => hcode x (code_b75 x hx)⟩

noncomputable def instrs_b76 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 76)) (π.pc code 282) [0x48, 0x8B, 0x45, 0x20] (o_b76_0 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 283) [0x48, 0x89, 0x7D, 0x10] (o_b76_1 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 284) [0x49, 0x83, 0xEF, 0x14] (o_b76_2 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 285) [0x48, 0x83, 0xC7, 0x10] (o_b76_3 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 286) [0x49, 0x81, 0xE0, 0x00, 0xF0, 0xFF, 0xFF] (o_b76_4 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 287) [0x31, 0xD2] (o_b76_5 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 64), (4, 4), (5, 5), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 288) [0x25, 0xFF, 0x0F, 0x00, 0x00] (o_b76_6 π)
    (.cons rmap%[(0, 66), (1, 1), (2, 64), (4, 4), (5, 5), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 289) [0x4C, 0x09, 0xC0] (o_b76_7 π)
    (.cons rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 5), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 290) [0x48, 0x89, 0x45, 0x20] (o_b76_8 π)
    (.cons rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 5), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 291) [0x4A, 0x8D, 0x2C, 0x37] (o_b76_9 π)
    (.cons rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 60), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 292) [0x4C, 0x01, 0xFF] (o_b76_10 π)
    (.cons rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 73), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 293) [0x4D, 0x29, 0xF7] (o_b76_11 π)
    (.cons rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 73), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 294) [0xC6, 0x07, 0x00] (o_b76_12 π)
    (.cons rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 73), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 295) [0x45, 0x29, 0xE7] (o_b76_13 π)
    (.last rmap%[(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 73), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 78), (19, 79), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 296) [0x74, 0x1B] 1 (t_b76 π)))))))))))))))

theorem instrs_b76_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b76 place___libc_realloc) :=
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
    (.cons (instr_b76_12 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b76_13 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b76 cm blockCode) (List.cons_ne_nil _ _)))))))))))))))

theorem code_b76 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 76) (instrs_b76 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10f3f 55 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b76 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 76 (b76 place___libc_realloc) (instrs_b76 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b76_lockstep cm _, fun x hx => hcode x (code_b76 x hx)⟩

noncomputable def instrs_b77 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 77)) (π.pc code 297) [0x44, 0x89, 0xF8] (o_b77_0 π)
    (.cons rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 298) [0xF7, 0xD8] (o_b77_1 π)
    (.cons rmap%[(0, 57), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 299) [0x48, 0x98] (o_b77_2 π)
    (.cons rmap%[(0, 59), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 300) [0xC6, 0x04, 0x07, 0x00] (o_b77_3 π)
    (.cons rmap%[(0, 59), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 301) [0x41, 0x83, 0xFF, 0x04] (o_b77_4 π)
    (.last rmap%[(0, 59), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (19, 62), (20, 63), (21, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 302) [0x0F, 0x8F, 0xBB, 0xFE, 0xFF, 0xFF] 1 (t_b77 π))))))

theorem instrs_b77_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b77 place___libc_realloc) :=
  .cons (instr_b77_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b77_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b77_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b77_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b77_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b77 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b77 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 77) (instrs_b77 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10f76 21 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b77 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 77 (b77 place___libc_realloc) (instrs_b77 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b77_lockstep cm _, fun x hx => hcode x (code_b77 x hx)⟩

noncomputable def instrs_b78 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 78)) (π.pc code 303) [0x44, 0x89, 0xFA] (o_b78_0 π)
    (.last rmap%[(1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 304) [0xC1, 0xE2, 0x05] 1 (t_b78 π))

theorem instrs_b78_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b78 place___libc_realloc) :=
  .cons (instr_b78_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b78 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b78 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 78) (instrs_b78 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10f8b 6 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b78 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 78 (b78 place___libc_realloc) (instrs_b78 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b78_lockstep cm _, fun x hx => hcode x (code_b78 x hx)⟩

noncomputable def instrs_b79 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 79)) (π.pc code 305) [0x0F, 0xB6, 0x45, 0xFD] (o_b79_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 306) [0x83, 0xE0, 0x1F] (o_b79_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 307) [0x01, 0xD0] (o_b79_2 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 308) [0x88, 0x45, 0xFD] (o_b79_3 π)
    (.last rmap%[(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 309) [0xE9, 0x32, 0xFE, 0xFF, 0xFF] 1 (t_b79 π)))))

theorem instrs_b79_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b79 place___libc_realloc) :=
  .cons (instr_b79_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b79_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b79_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b79_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b79 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b79 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 79) (instrs_b79 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10f91 17 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b79 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 79 (b79 place___libc_realloc) (instrs_b79 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b79_lockstep cm _, fun x hx => hcode x (code_b79 x hx)⟩

noncomputable def instrs_b80 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 80)) (π.pc code 310) [0x0F, 0xB6, 0x4B, 0xFD] (o_b80_0 π)
    (.cons rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 311) [0x89, 0xCA] (o_b80_1 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 312) [0x83, 0xE2, 0x1F] (o_b80_2 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 313) [0xF6, 0x45, 0x20, 0x1F] (o_b80_3 π)
    (.last rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 314) [0x0F, 0x84, 0x10, 0xFD, 0xFF, 0xFF] 1 (t_b80 π)))))

theorem instrs_b80_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b80 place___libc_realloc) :=
  .cons (instr_b80_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b80_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b80_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b80_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b80 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b80 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 80) (instrs_b80 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10fa2 19 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b80 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 80 (b80 place___libc_realloc) (instrs_b80 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b80_lockstep cm _, fun x hx => hcode x (code_b80 x hx)⟩

noncomputable def instrs_b81 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 81)) (π.pc code 315) [0xE9, 0xA7, 0xFE, 0xFF, 0xFF] 1 (t_b81 π)

theorem instrs_b81_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc)) blockCode (instrs_b81 place___libc_realloc) :=
  .last (last_b81 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b81 : ∀ x ∈ codeRange (place___libc_realloc.blockAddr code 81) (instrs_b81 place___libc_realloc).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x10fb5 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b81 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 81 (b81 place___libc_realloc) (instrs_b81 place___libc_realloc) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b81_lockstep cm _, fun x hx => hcode x (code_b81 x hx)⟩

noncomputable def instrs_from81 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  [instrs_b81 place___libc_realloc]

theorem blocks_from81 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 81 instrs_from81 :=
  .cons (by kernel_rfl) (block_b81 cm hcode) (.nil (blocks_past place___libc_realloc))

noncomputable def instrs_from80 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b80 place___libc_realloc :: instrs_from81

theorem blocks_from80 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 80 instrs_from80 :=
  .cons (by kernel_rfl) (block_b80 cm hcode) (blocks_from81 cm hcode)

noncomputable def instrs_from79 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b79 place___libc_realloc :: instrs_from80

theorem blocks_from79 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 79 instrs_from79 :=
  .cons (by kernel_rfl) (block_b79 cm hcode) (blocks_from80 cm hcode)

noncomputable def instrs_from78 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b78 place___libc_realloc :: instrs_from79

theorem blocks_from78 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 78 instrs_from78 :=
  .cons (by kernel_rfl) (block_b78 cm hcode) (blocks_from79 cm hcode)

noncomputable def instrs_from77 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b77 place___libc_realloc :: instrs_from78

theorem blocks_from77 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 77 instrs_from77 :=
  .cons (by kernel_rfl) (block_b77 cm hcode) (blocks_from78 cm hcode)

noncomputable def instrs_from76 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b76 place___libc_realloc :: instrs_from77

theorem blocks_from76 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 76 instrs_from76 :=
  .cons (by kernel_rfl) (block_b76 cm hcode) (blocks_from77 cm hcode)

noncomputable def instrs_from75 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b75 place___libc_realloc :: instrs_from76

theorem blocks_from75 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 75 instrs_from75 :=
  .cons (by kernel_rfl) (block_b75 cm hcode) (blocks_from76 cm hcode)

noncomputable def instrs_from74 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b74 place___libc_realloc :: instrs_from75

theorem blocks_from74 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 74 instrs_from74 :=
  .cons (by kernel_rfl) (block_b74 cm hcode) (blocks_from75 cm hcode)

noncomputable def instrs_from73 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b73 place___libc_realloc :: instrs_from74

theorem blocks_from73 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 73 instrs_from73 :=
  .cons (by kernel_rfl) (block_b73 cm hcode) (blocks_from74 cm hcode)

noncomputable def instrs_from72 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b72 place___libc_realloc :: instrs_from73

theorem blocks_from72 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 72 instrs_from72 :=
  .cons (by kernel_rfl) (block_b72 cm hcode) (blocks_from73 cm hcode)

noncomputable def instrs_from71 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b71 place___libc_realloc :: instrs_from72

theorem blocks_from71 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 71 instrs_from71 :=
  .cons (by kernel_rfl) (block_b71 cm hcode) (blocks_from72 cm hcode)

noncomputable def instrs_from70 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b70 place___libc_realloc :: instrs_from71

theorem blocks_from70 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 70 instrs_from70 :=
  .cons (by kernel_rfl) (block_b70 cm hcode) (blocks_from71 cm hcode)

noncomputable def instrs_from69 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b69 place___libc_realloc :: instrs_from70

theorem blocks_from69 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 69 instrs_from69 :=
  .cons (by kernel_rfl) (block_b69 cm hcode) (blocks_from70 cm hcode)

noncomputable def instrs_from68 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b68 place___libc_realloc :: instrs_from69

theorem blocks_from68 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 68 instrs_from68 :=
  .cons (by kernel_rfl) (block_b68 cm hcode) (blocks_from69 cm hcode)

noncomputable def instrs_from67 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b67 place___libc_realloc :: instrs_from68

theorem blocks_from67 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 67 instrs_from67 :=
  .cons (by kernel_rfl) (block_b67 cm hcode) (blocks_from68 cm hcode)

noncomputable def instrs_from66 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b66 place___libc_realloc :: instrs_from67

theorem blocks_from66 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 66 instrs_from66 :=
  .cons (by kernel_rfl) (block_b66 cm hcode) (blocks_from67 cm hcode)

noncomputable def instrs_from65 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b65 place___libc_realloc :: instrs_from66

theorem blocks_from65 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 65 instrs_from65 :=
  .cons (by kernel_rfl) (block_b65 cm hcode) (blocks_from66 cm hcode)

noncomputable def instrs_from64 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b64 place___libc_realloc :: instrs_from65

theorem blocks_from64 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 64 instrs_from64 :=
  .cons (by kernel_rfl) (block_b64 cm hcode) (blocks_from65 cm hcode)

noncomputable def instrs_from63 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b63 place___libc_realloc :: instrs_from64

theorem blocks_from63 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 63 instrs_from63 :=
  .cons (by kernel_rfl) (block_b63 cm hcode) (blocks_from64 cm hcode)

noncomputable def instrs_from62 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b62 place___libc_realloc :: instrs_from63

theorem blocks_from62 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 62 instrs_from62 :=
  .cons (by kernel_rfl) (block_b62 cm hcode) (blocks_from63 cm hcode)

noncomputable def instrs_from61 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b61 place___libc_realloc :: instrs_from62

theorem blocks_from61 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 61 instrs_from61 :=
  .cons (by kernel_rfl) (block_b61 cm hcode) (blocks_from62 cm hcode)

noncomputable def instrs_from60 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b60 place___libc_realloc :: instrs_from61

theorem blocks_from60 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 60 instrs_from60 :=
  .cons (by kernel_rfl) (block_b60 cm hcode) (blocks_from61 cm hcode)

noncomputable def instrs_from59 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b59 place___libc_realloc :: instrs_from60

theorem blocks_from59 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 59 instrs_from59 :=
  .cons (by kernel_rfl) (block_b59 cm hcode) (blocks_from60 cm hcode)

noncomputable def instrs_from58 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b58 place___libc_realloc :: instrs_from59

theorem blocks_from58 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 58 instrs_from58 :=
  .cons (by kernel_rfl) (block_b58 cm hcode) (blocks_from59 cm hcode)

noncomputable def instrs_from57 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b57 place___libc_realloc :: instrs_from58

theorem blocks_from57 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 57 instrs_from57 :=
  .cons (by kernel_rfl) (block_b57 cm hcode) (blocks_from58 cm hcode)

noncomputable def instrs_from56 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b56 place___libc_realloc :: instrs_from57

theorem blocks_from56 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 56 instrs_from56 :=
  .cons (by kernel_rfl) (block_b56 cm hcode) (blocks_from57 cm hcode)

noncomputable def instrs_from55 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b55 place___libc_realloc :: instrs_from56

theorem blocks_from55 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 55 instrs_from55 :=
  .cons (by kernel_rfl) (block_b55 cm hcode) (blocks_from56 cm hcode)

noncomputable def instrs_from54 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b54 place___libc_realloc :: instrs_from55

theorem blocks_from54 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 54 instrs_from54 :=
  .cons (by kernel_rfl) (block_b54 cm hcode) (blocks_from55 cm hcode)

noncomputable def instrs_from53 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b53 place___libc_realloc :: instrs_from54

theorem blocks_from53 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 53 instrs_from53 :=
  .cons (by kernel_rfl) (block_b53 cm hcode) (blocks_from54 cm hcode)

noncomputable def instrs_from52 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b52 place___libc_realloc :: instrs_from53

theorem blocks_from52 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 52 instrs_from52 :=
  .cons (by kernel_rfl) (block_b52 cm hcode) (blocks_from53 cm hcode)

noncomputable def instrs_from51 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b51 place___libc_realloc :: instrs_from52

theorem blocks_from51 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 51 instrs_from51 :=
  .cons (by kernel_rfl) (block_b51 cm hcode) (blocks_from52 cm hcode)

noncomputable def instrs_from50 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b50 place___libc_realloc :: instrs_from51

theorem blocks_from50 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 50 instrs_from50 :=
  .cons (by kernel_rfl) (block_b50 cm hcode) (blocks_from51 cm hcode)

noncomputable def instrs_from49 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b49 place___libc_realloc :: instrs_from50

theorem blocks_from49 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 49 instrs_from49 :=
  .cons (by kernel_rfl) (block_b49 cm hcode) (blocks_from50 cm hcode)

noncomputable def instrs_from48 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b48 place___libc_realloc :: instrs_from49

theorem blocks_from48 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 48 instrs_from48 :=
  .cons (by kernel_rfl) (block_b48 cm hcode) (blocks_from49 cm hcode)

noncomputable def instrs_from47 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b47 place___libc_realloc :: instrs_from48

theorem blocks_from47 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 47 instrs_from47 :=
  .cons (by kernel_rfl) (block_b47 cm hcode) (blocks_from48 cm hcode)

noncomputable def instrs_from46 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b46 place___libc_realloc :: instrs_from47

theorem blocks_from46 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 46 instrs_from46 :=
  .cons (by kernel_rfl) (block_b46 cm hcode) (blocks_from47 cm hcode)

noncomputable def instrs_from45 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b45 place___libc_realloc :: instrs_from46

theorem blocks_from45 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 45 instrs_from45 :=
  .cons (by kernel_rfl) (block_b45 cm hcode) (blocks_from46 cm hcode)

noncomputable def instrs_from44 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b44 place___libc_realloc :: instrs_from45

theorem blocks_from44 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 44 instrs_from44 :=
  .cons (by kernel_rfl) (block_b44 cm hcode) (blocks_from45 cm hcode)

noncomputable def instrs_from43 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b43 place___libc_realloc :: instrs_from44

theorem blocks_from43 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 43 instrs_from43 :=
  .cons (by kernel_rfl) (block_b43 cm hcode) (blocks_from44 cm hcode)

noncomputable def instrs_from42 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b42 place___libc_realloc :: instrs_from43

theorem blocks_from42 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 42 instrs_from42 :=
  .cons (by kernel_rfl) (block_b42 cm hcode) (blocks_from43 cm hcode)

noncomputable def instrs_from41 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b41 place___libc_realloc :: instrs_from42

theorem blocks_from41 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 41 instrs_from41 :=
  .cons (by kernel_rfl) (block_b41 cm hcode) (blocks_from42 cm hcode)

noncomputable def instrs_from40 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b40 place___libc_realloc :: instrs_from41

theorem blocks_from40 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 40 instrs_from40 :=
  .cons (by kernel_rfl) (block_b40 cm hcode) (blocks_from41 cm hcode)

noncomputable def instrs_from39 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b39 place___libc_realloc :: instrs_from40

theorem blocks_from39 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 39 instrs_from39 :=
  .cons (by kernel_rfl) (block_b39 cm hcode) (blocks_from40 cm hcode)

noncomputable def instrs_from38 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b38 place___libc_realloc :: instrs_from39

theorem blocks_from38 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 38 instrs_from38 :=
  .cons (by kernel_rfl) (block_b38 cm hcode) (blocks_from39 cm hcode)

noncomputable def instrs_from37 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b37 place___libc_realloc :: instrs_from38

theorem blocks_from37 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 37 instrs_from37 :=
  .cons (by kernel_rfl) (block_b37 cm hcode) (blocks_from38 cm hcode)

noncomputable def instrs_from36 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b36 place___libc_realloc :: instrs_from37

theorem blocks_from36 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 36 instrs_from36 :=
  .cons (by kernel_rfl) (block_b36 cm hcode) (blocks_from37 cm hcode)

noncomputable def instrs_from35 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b35 place___libc_realloc :: instrs_from36

theorem blocks_from35 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 35 instrs_from35 :=
  .cons (by kernel_rfl) (block_b35 cm hcode) (blocks_from36 cm hcode)

noncomputable def instrs_from34 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b34 place___libc_realloc :: instrs_from35

theorem blocks_from34 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 34 instrs_from34 :=
  .cons (by kernel_rfl) (block_b34 cm hcode) (blocks_from35 cm hcode)

noncomputable def instrs_from33 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b33 place___libc_realloc :: instrs_from34

theorem blocks_from33 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 33 instrs_from33 :=
  .cons (by kernel_rfl) (block_b33 cm hcode) (blocks_from34 cm hcode)

noncomputable def instrs_from32 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b32 place___libc_realloc :: instrs_from33

theorem blocks_from32 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 32 instrs_from32 :=
  .cons (by kernel_rfl) (block_b32 cm hcode) (blocks_from33 cm hcode)

noncomputable def instrs_from31 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b31 place___libc_realloc :: instrs_from32

theorem blocks_from31 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 31 instrs_from31 :=
  .cons (by kernel_rfl) (block_b31 cm hcode) (blocks_from32 cm hcode)

noncomputable def instrs_from30 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b30 place___libc_realloc :: instrs_from31

theorem blocks_from30 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 30 instrs_from30 :=
  .cons (by kernel_rfl) (block_b30 cm hcode) (blocks_from31 cm hcode)

noncomputable def instrs_from29 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b29 place___libc_realloc :: instrs_from30

theorem blocks_from29 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 29 instrs_from29 :=
  .cons (by kernel_rfl) (block_b29 cm hcode) (blocks_from30 cm hcode)

noncomputable def instrs_from28 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b28 place___libc_realloc :: instrs_from29

theorem blocks_from28 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 28 instrs_from28 :=
  .cons (by kernel_rfl) (block_b28 cm hcode) (blocks_from29 cm hcode)

noncomputable def instrs_from27 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b27 place___libc_realloc :: instrs_from28

theorem blocks_from27 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 27 instrs_from27 :=
  .cons (by kernel_rfl) (block_b27 cm hcode) (blocks_from28 cm hcode)

noncomputable def instrs_from26 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b26 place___libc_realloc :: instrs_from27

theorem blocks_from26 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 26 instrs_from26 :=
  .cons (by kernel_rfl) (block_b26 cm hcode) (blocks_from27 cm hcode)

noncomputable def instrs_from25 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b25 place___libc_realloc :: instrs_from26

theorem blocks_from25 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 25 instrs_from25 :=
  .cons (by kernel_rfl) (block_b25 cm hcode) (blocks_from26 cm hcode)

noncomputable def instrs_from24 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b24 place___libc_realloc :: instrs_from25

theorem blocks_from24 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 24 instrs_from24 :=
  .cons (by kernel_rfl) (block_b24 cm hcode) (blocks_from25 cm hcode)

noncomputable def instrs_from23 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b23 place___libc_realloc :: instrs_from24

theorem blocks_from23 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 23 instrs_from23 :=
  .cons (by kernel_rfl) (block_b23 cm hcode) (blocks_from24 cm hcode)

noncomputable def instrs_from22 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b22 place___libc_realloc :: instrs_from23

theorem blocks_from22 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 22 instrs_from22 :=
  .cons (by kernel_rfl) (block_b22 cm hcode) (blocks_from23 cm hcode)

noncomputable def instrs_from21 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b21 place___libc_realloc :: instrs_from22

theorem blocks_from21 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 21 instrs_from21 :=
  .cons (by kernel_rfl) (block_b21 cm hcode) (blocks_from22 cm hcode)

noncomputable def instrs_from20 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b20 place___libc_realloc :: instrs_from21

theorem blocks_from20 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 20 instrs_from20 :=
  .cons (by kernel_rfl) (block_b20 cm hcode) (blocks_from21 cm hcode)

noncomputable def instrs_from19 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b19 place___libc_realloc :: instrs_from20

theorem blocks_from19 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 19 instrs_from19 :=
  .cons (by kernel_rfl) (block_b19 cm hcode) (blocks_from20 cm hcode)

noncomputable def instrs_from18 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b18 place___libc_realloc :: instrs_from19

theorem blocks_from18 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 18 instrs_from18 :=
  .cons (by kernel_rfl) (block_b18 cm hcode) (blocks_from19 cm hcode)

noncomputable def instrs_from17 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b17 place___libc_realloc :: instrs_from18

theorem blocks_from17 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 17 instrs_from17 :=
  .cons (by kernel_rfl) (block_b17 cm hcode) (blocks_from18 cm hcode)

noncomputable def instrs_from16 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b16 place___libc_realloc :: instrs_from17

theorem blocks_from16 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 16 instrs_from16 :=
  .cons (by kernel_rfl) (block_b16 cm hcode) (blocks_from17 cm hcode)

noncomputable def instrs_from15 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b15 place___libc_realloc :: instrs_from16

theorem blocks_from15 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 15 instrs_from15 :=
  .cons (by kernel_rfl) (block_b15 cm hcode) (blocks_from16 cm hcode)

noncomputable def instrs_from14 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b14 place___libc_realloc :: instrs_from15

theorem blocks_from14 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 14 instrs_from14 :=
  .cons (by kernel_rfl) (block_b14 cm hcode) (blocks_from15 cm hcode)

noncomputable def instrs_from13 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b13 place___libc_realloc :: instrs_from14

theorem blocks_from13 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 13 instrs_from13 :=
  .cons (by kernel_rfl) (block_b13 cm hcode) (blocks_from14 cm hcode)

noncomputable def instrs_from12 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b12 place___libc_realloc :: instrs_from13

theorem blocks_from12 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 12 instrs_from12 :=
  .cons (by kernel_rfl) (block_b12 cm hcode) (blocks_from13 cm hcode)

noncomputable def instrs_from11 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b11 place___libc_realloc :: instrs_from12

theorem blocks_from11 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 11 instrs_from11 :=
  .cons (by kernel_rfl) (block_b11 cm hcode) (blocks_from12 cm hcode)

noncomputable def instrs_from10 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b10 place___libc_realloc :: instrs_from11

theorem blocks_from10 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 10 instrs_from10 :=
  .cons (by kernel_rfl) (block_b10 cm hcode) (blocks_from11 cm hcode)

noncomputable def instrs_from9 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b9 place___libc_realloc :: instrs_from10

theorem blocks_from9 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 9 instrs_from9 :=
  .cons (by kernel_rfl) (block_b9 cm hcode) (blocks_from10 cm hcode)

noncomputable def instrs_from8 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b8 place___libc_realloc :: instrs_from9

theorem blocks_from8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 8 instrs_from8 :=
  .cons (by kernel_rfl) (block_b8 cm hcode) (blocks_from9 cm hcode)

noncomputable def instrs_from7 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b7 place___libc_realloc :: instrs_from8

theorem blocks_from7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 7 instrs_from7 :=
  .cons (by kernel_rfl) (block_b7 cm hcode) (blocks_from8 cm hcode)

noncomputable def instrs_from6 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b6 place___libc_realloc :: instrs_from7

theorem blocks_from6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 6 instrs_from6 :=
  .cons (by kernel_rfl) (block_b6 cm hcode) (blocks_from7 cm hcode)

noncomputable def instrs_from5 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b5 place___libc_realloc :: instrs_from6

theorem blocks_from5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 5 instrs_from5 :=
  .cons (by kernel_rfl) (block_b5 cm hcode) (blocks_from6 cm hcode)

noncomputable def instrs_from4 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b4 place___libc_realloc :: instrs_from5

theorem blocks_from4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 4 instrs_from4 :=
  .cons (by kernel_rfl) (block_b4 cm hcode) (blocks_from5 cm hcode)

noncomputable def instrs_from3 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b3 place___libc_realloc :: instrs_from4

theorem blocks_from3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 3 instrs_from3 :=
  .cons (by kernel_rfl) (block_b3 cm hcode) (blocks_from4 cm hcode)

noncomputable def instrs_from2 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b2 place___libc_realloc :: instrs_from3

theorem blocks_from2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 2 instrs_from2 :=
  .cons (by kernel_rfl) (block_b2 cm hcode) (blocks_from3 cm hcode)

noncomputable def instrs_from1 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b1 place___libc_realloc :: instrs_from2

theorem blocks_from1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 1 instrs_from1 :=
  .cons (by kernel_rfl) (block_b1 cm hcode) (blocks_from2 cm hcode)

noncomputable def instrs_from0 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b0 place___libc_realloc :: instrs_from1

theorem blocks_from0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) 0 instrs_from0 :=
  .cons (by kernel_rfl) (block_b0 cm hcode) (blocks_from1 cm hcode)

noncomputable def funcInstrs (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs engineMachine cm code place___libc_realloc ctx (ir place___libc_realloc) :=
  .ofBlocks (blocks_from0 cm hcode) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__libc_realloc
