/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import LinuxUserProofs.Lift.X87
import ProvableZdr.Llama2c.Img.Fn.vfscanf
import ProvableZdr.Llama2c.Img.Fn.vfscanf.Instrs.Part1
import ProvableZdr.Llama2c.Img.Fn.vfscanf.Instrs.Part10
import ProvableZdr.Llama2c.Img.Fn.vfscanf.Instrs.Part11
import ProvableZdr.Llama2c.Img.Fn.vfscanf.Instrs.Part2
import ProvableZdr.Llama2c.Img.Fn.vfscanf.Instrs.Part3
import ProvableZdr.Llama2c.Img.Fn.vfscanf.Instrs.Part4
import ProvableZdr.Llama2c.Img.Fn.vfscanf.Instrs.Part5
import ProvableZdr.Llama2c.Img.Fn.vfscanf.Instrs.Part6
import ProvableZdr.Llama2c.Img.Fn.vfscanf.Instrs.Part7
import ProvableZdr.Llama2c.Img.Fn.vfscanf.Instrs.Part8
import ProvableZdr.Llama2c.Img.Fn.vfscanf.Instrs.Part9
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Jmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.vfscanf

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def instrs_b0 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x41, 0x57] (o_b0_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) [0x49, 0x89, 0xFF] (o_b0_1 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) [0x41, 0x56] (o_b0_2 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 3) [0x41, 0x55] (o_b0_3 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 4) [0x41, 0x54] (o_b0_4 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 5) [0x49, 0x89, 0xF4] (o_b0_5 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 6) [0x55] (o_b0_6 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 7) [0x53] (o_b0_7 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 8) [0x48, 0x89, 0xD3] (o_b0_8 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 71), (4, 69), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 9) [0x48, 0x81, 0xEC, 0x68, 0x01, 0x00, 0x00] (o_b0_9 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 71), (4, 73), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 10) [0x8B, 0x87, 0x8C, 0x00, 0x00, 0x00] (o_b0_10 π)
    (.cons rmap%[(0, 75), (1, 1), (2, 2), (3, 71), (4, 73), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 11) [0x85, 0xC0] (o_b0_11 π)
    (.last rmap%[(0, 75), (1, 1), (2, 2), (3, 71), (4, 73), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 13), (14, 14), (15, 57), (20, 77), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 12) [0x79, 0x28] 1 (t_b0 π)))))))))))))

theorem instrs_b0_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b0 place_vfscanf) :=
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
    (.last (last_b0 cm blockCode) (List.cons_ne_nil _ _)))))))))))))

theorem code_b0 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 0) (instrs_b0 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe340 36 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 0 (b0 place_vfscanf) (instrs_b0 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep cm _, fun x hx => hcode x (code_b0 x hx)⟩

noncomputable def instrs_b1 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 1)) (π.pc code 13) [0x48, 0x83, 0x7F, 0x08, 0x00] (o_b1_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 14) [0x74, 0x0A] 1 (t_b1 π))

theorem instrs_b1_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b1 place_vfscanf) :=
  .cons (instr_b1_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b1 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b1 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 1) (instrs_b1 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe364 7 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 1 (b1 place_vfscanf) (instrs_b1 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b1_lockstep cm _, fun x hx => hcode x (code_b1 x hx)⟩

noncomputable def instrs_b2 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 2)) (π.pc code 15) [0xC7, 0x44, 0x24, 0x08, 0x00, 0x00, 0x00, 0x00] (o_b2_0 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 16) [0xEB, 0x2B] 1 (t_b2 π))

theorem instrs_b2_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b2 place_vfscanf) :=
  .cons (instr_b2_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b2 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b2 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 2) (instrs_b2 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe36b 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 2 (b2 place_vfscanf) (instrs_b2 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b2_lockstep cm _, fun x hx => hcode x (code_b2 x hx)⟩

noncomputable def instrs_b3 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 3)) (π.pc code 17) [0xE8, 0xE5, 0xFD, 0xFF, 0xFF] 1 (t_b3 π)

theorem instrs_b3_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b3 place_vfscanf) :=
  .last (last_b3 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b3 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 3) (instrs_b3 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe375 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 3 (b3 place_vfscanf) (instrs_b3 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b3_lockstep cm _, fun x hx => hcode x (code_b3 x hx)⟩

noncomputable def instrs_b4 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 4)) (π.pc code 18) [0x49, 0x83, 0x7F, 0x08, 0x00] (o_b4_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 19) [0xBD, 0xFF, 0xFF, 0xFF, 0xFF] (o_b4_1 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 20) [0x0F, 0x84, 0xAF, 0x00, 0x00, 0x00] 1 (t_b4 π)))

theorem instrs_b4_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b4 place_vfscanf) :=
  .cons (instr_b4_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b4 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b4 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 4) (instrs_b4 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe37a 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 4 (b4 place_vfscanf) (instrs_b4 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b4_lockstep cm _, fun x hx => hcode x (code_b4 x hx)⟩

noncomputable def instrs_b5 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 5)) (π.pc code 21) [0xEB, 0xDF] 1 (t_b5 π)

theorem instrs_b5_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b5 place_vfscanf) :=
  .last (last_b5 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b5 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 5) (instrs_b5 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe38a 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 5 (b5 place_vfscanf) (instrs_b5 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b5_lockstep cm _, fun x hx => hcode x (code_b5 x hx)⟩

noncomputable def instrs_b6 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 6)) (π.pc code 22) [0xE8, 0x26, 0xFA, 0xFF, 0xFF] 1 (t_b6 π)

theorem instrs_b6_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b6 place_vfscanf) :=
  .last (last_b6 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b6 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 6) (instrs_b6 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe38c 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 6 (b6 place_vfscanf) (instrs_b6 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b6_lockstep cm _, fun x hx => hcode x (code_b6 x hx)⟩

noncomputable def instrs_b7 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 7)) (π.pc code 23) [0x49, 0x83, 0x7F, 0x08, 0x00] (o_b7_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 24) [0x89, 0x44, 0x24, 0x08] (o_b7_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 25) [0x0F, 0x84, 0xAD, 0x00, 0x00, 0x00] 1 (t_b7 π)))

theorem instrs_b7_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b7 place_vfscanf) :=
  .cons (instr_b7_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b7 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b7 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 7) (instrs_b7 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe391 15 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 7 (b7 place_vfscanf) (instrs_b7 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b7_lockstep cm _, fun x hx => hcode x (code_b7 x hx)⟩

noncomputable def instrs_b8 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 8)) (π.pc code 26) [0x45, 0x31, 0xED] (o_b8_0 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 27) [0x31, 0xED] 1 (t_b8 π))

theorem instrs_b8_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b8 place_vfscanf) :=
  .cons (instr_b8_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b8 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b8 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 8) (instrs_b8 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe3a0 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 8 (b8 place_vfscanf) (instrs_b8 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b8_lockstep cm _, fun x hx => hcode x (code_b8 x hx)⟩

noncomputable def instrs_b9 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 9)) (π.pc code 28) [0x41, 0x0F, 0xB6, 0x04, 0x24] (o_b9_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 29) [0x84, 0xC0] (o_b9_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 30) [0x74, 0x7F] 1 (t_b9 π)))

theorem instrs_b9_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b9 place_vfscanf) :=
  .cons (instr_b9_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b9 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b9 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 9) (instrs_b9 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe3a5 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b9 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 9 (b9 place_vfscanf) (instrs_b9 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b9_lockstep cm _, fun x hx => hcode x (code_b9 x hx)⟩

noncomputable def instrs_b10 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 10)) (π.pc code 31) [0x0F, 0xB6, 0xD0] (o_b10_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 32) [0x83, 0xEA, 0x09] (o_b10_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 33) [0x83, 0xFA, 0x04] (o_b10_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 34) [0x0F, 0x86, 0xC3, 0x00, 0x00, 0x00] 1 (t_b10 π))))

theorem instrs_b10_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b10 place_vfscanf) :=
  .cons (instr_b10_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b10 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b10 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 10) (instrs_b10 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe3ae 15 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b10 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 10 (b10 place_vfscanf) (instrs_b10 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b10_lockstep cm _, fun x hx => hcode x (code_b10 x hx)⟩

noncomputable def instrs_b11 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 11)) (π.pc code 35) [0x3C, 0x20] (o_b11_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 36) [0x0F, 0x84, 0xBB, 0x00, 0x00, 0x00] 1 (t_b11 π))

theorem instrs_b11_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b11 place_vfscanf) :=
  .cons (instr_b11_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b11 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b11 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 11) (instrs_b11 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe3bd 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b11 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 11 (b11 place_vfscanf) (instrs_b11 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b11_lockstep cm _, fun x hx => hcode x (code_b11 x hx)⟩

noncomputable def instrs_b12 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 12)) (π.pc code 37) [0x3C, 0x25] (o_b12_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 38) [0x75, 0x0E] 1 (t_b12 π))

theorem instrs_b12_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b12 place_vfscanf) :=
  .cons (instr_b12_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b12 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b12 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 12) (instrs_b12 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe3c5 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b12 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 12 (b12 place_vfscanf) (instrs_b12 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b12_lockstep cm _, fun x hx => hcode x (code_b12 x hx)⟩

noncomputable def instrs_b13 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 13)) (π.pc code 39) [0x41, 0x0F, 0xB6, 0x44, 0x24, 0x01] (o_b13_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 40) [0x3C, 0x25] (o_b13_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 41) [0x0F, 0x85, 0xC8, 0x01, 0x00, 0x00] 1 (t_b13 π)))

theorem instrs_b13_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b13 place_vfscanf) :=
  .cons (instr_b13_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b13_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b13 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b13 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 13) (instrs_b13 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe3c9 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b13 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 13 (b13 place_vfscanf) (instrs_b13 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b13_lockstep cm _, fun x hx => hcode x (code_b13 x hx)⟩

noncomputable def instrs_b14 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 14)) (π.pc code 42) [0x31, 0xF6] (o_b14_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 43) [0x4C, 0x89, 0xFF] (o_b14_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 44) [0xE8, 0x36, 0xEF, 0xFF, 0xFF] 1 (t_b14 π)))

theorem instrs_b14_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b14 place_vfscanf) :=
  .cons (instr_b14_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b14_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b14 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b14 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 14) (instrs_b14 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe3d7 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b14 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 14 (b14 place_vfscanf) (instrs_b14 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b14_lockstep cm _, fun x hx => hcode x (code_b14 x hx)⟩

noncomputable def instrs_b15 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 15)) (π.pc code 45) [0x41, 0x0F, 0xB6, 0x14, 0x24] (o_b15_0 π)
    (.cons rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 46) [0x49, 0x8B, 0x47, 0x08] (o_b15_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 47) [0x49, 0x8B, 0xB7, 0xB8, 0x00, 0x00, 0x00] (o_b15_2 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 48) [0x80, 0xFA, 0x25] (o_b15_3 π)
    (.last rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 49) [0x0F, 0x84, 0x22, 0x01, 0x00, 0x00] 1 (t_b15 π)))))

theorem instrs_b15_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b15 place_vfscanf) :=
  .cons (instr_b15_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b15_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b15 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b15 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 15) (instrs_b15 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe3e1 25 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b15 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 15 (b15 place_vfscanf) (instrs_b15 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b15_lockstep cm _, fun x hx => hcode x (code_b15 x hx)⟩

noncomputable def instrs_b16 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 16)) (π.pc code 50) [0x48, 0x39, 0xF0] (o_b16_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 51) [0x0F, 0x84, 0x70, 0x01, 0x00, 0x00] 1 (t_b16 π))

theorem instrs_b16_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b16 place_vfscanf) :=
  .cons (instr_b16_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b16 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b16 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 16) (instrs_b16 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe3fa 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b16 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 16 (b16 place_vfscanf) (instrs_b16 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b16_lockstep cm _, fun x hx => hcode x (code_b16 x hx)⟩

noncomputable def instrs_b17 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 17)) (π.pc code 52) [0x48, 0x8D, 0x70, 0x01] (o_b17_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 53) [0x49, 0x89, 0x77, 0x08] (o_b17_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 54) [0x0F, 0xB6, 0x00] 1 (t_b17 π)))

theorem instrs_b17_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b17 place_vfscanf) :=
  .cons (instr_b17_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b17_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b17 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b17 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 17) (instrs_b17 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe403 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b17 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 17 (b17 place_vfscanf) (instrs_b17 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b17_lockstep cm _, fun x hx => hcode x (code_b17 x hx)⟩

noncomputable def instrs_b18 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 18)) (π.pc code 55) [0x39, 0xC2] (o_b18_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 56) [0x0F, 0x84, 0x6F, 0x01, 0x00, 0x00] 1 (t_b18 π))

theorem instrs_b18_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b18 place_vfscanf) :=
  .cons (instr_b18_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b18 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b18 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 18) (instrs_b18 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe40e 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b18 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 18 (b18 place_vfscanf) (instrs_b18 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b18_lockstep cm _, fun x hx => hcode x (code_b18 x hx)⟩

noncomputable def instrs_b19 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 19)) (π.pc code 57) [0x49, 0x83, 0xBF, 0xC0, 0x00, 0x00, 0x00, 0x00] (o_b19_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 58) [0x78, 0x05] 1 (t_b19 π))

theorem instrs_b19_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b19 place_vfscanf) :=
  .cons (instr_b19_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b19 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b19 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 19) (instrs_b19 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe416 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b19 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 19 (b19 place_vfscanf) (instrs_b19 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b19_lockstep cm _, fun x hx => hcode x (code_b19 x hx)⟩

noncomputable def instrs_b20 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 20)) (π.pc code 59) [0x49, 0x83, 0x6F, 0x08, 0x01] 1 (t_b20 π)

theorem instrs_b20_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b20 place_vfscanf) :=
  .last (last_b20 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b20 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 20) (instrs_b20 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe420 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b20 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 20 (b20 place_vfscanf) (instrs_b20 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b20_lockstep cm _, fun x hx => hcode x (code_b20 x hx)⟩

noncomputable def instrs_b21 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 21)) (π.pc code 60) [0x85, 0xC0] (o_b21_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 61) [0x0F, 0x88, 0x96, 0x0C, 0x00, 0x00] 1 (t_b21 π))

theorem instrs_b21_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b21 place_vfscanf) :=
  .cons (instr_b21_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b21 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b21 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 21) (instrs_b21 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe425 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b21 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 21 (b21 place_vfscanf) (instrs_b21 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b21_lockstep cm _, fun x hx => hcode x (code_b21 x hx)⟩

noncomputable def instrs_b22 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 22)) (π.pc code 62) [0x8B, 0x44, 0x24, 0x08] (o_b22_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 63) [0x85, 0xC0] (o_b22_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 64) [0x0F, 0x85, 0xAF, 0x0C, 0x00, 0x00] 1 (t_b22 π)))

theorem instrs_b22_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b22 place_vfscanf) :=
  .cons (instr_b22_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b22_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b22 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b22 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 22) (instrs_b22 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe42d 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b22 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 22 (b22 place_vfscanf) (instrs_b22 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b22_lockstep cm _, fun x hx => hcode x (code_b22 x hx)⟩

noncomputable def instrs_b23 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 23)) (π.pc code 65) [0x48, 0x81, 0xC4, 0x68, 0x01, 0x00, 0x00] (o_b23_0 π)
    (.cons rmap%[(1, 1), (2, 2), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 66) [0x89, 0xE8] (o_b23_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 67) [0x5B] (o_b23_2 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 60), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 68) [0x5D] (o_b23_3 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 63), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 69) [0x41, 0x5C] (o_b23_4 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 66), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 70) [0x41, 0x5D] (o_b23_5 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 69), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 71) [0x41, 0x5E] (o_b23_6 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 72), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 72) [0x41, 0x5F] (o_b23_7 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 75), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 73) [0xC3] 1 (t_b23 π)))))))))

theorem instrs_b23_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b23 place_vfscanf) :=
  .cons (instr_b23_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b23_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b23 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b23 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 23) (instrs_b23 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe439 20 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b23 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 23 (b23 place_vfscanf) (instrs_b23 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b23_lockstep cm _, fun x hx => hcode x (code_b23 x hx)⟩

noncomputable def instrs_b24 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 24)) (π.pc code 74) [0x4C, 0x89, 0xFF] (o_b24_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 75) [0xBD, 0xFF, 0xFF, 0xFF, 0xFF] (o_b24_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 76) [0xE8, 0x05, 0xFD, 0xFF, 0xFF] 1 (t_b24 π)))

theorem instrs_b24_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b24 place_vfscanf) :=
  .cons (instr_b24_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b24_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b24 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b24 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 24) (instrs_b24 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe44d 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b24 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 24 (b24 place_vfscanf) (instrs_b24 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b24_lockstep cm _, fun x hx => hcode x (code_b24 x hx)⟩

noncomputable def instrs_b25 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 25)) (π.pc code 77) [0x49, 0x83, 0x7F, 0x08, 0x00] (o_b25_0 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 78) [0x74, 0xCC] 1 (t_b25 π))

theorem instrs_b25_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b25 place_vfscanf) :=
  .cons (instr_b25_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b25 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b25 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 25) (instrs_b25 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe45a 7 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b25 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 25 (b25 place_vfscanf) (instrs_b25 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b25_lockstep cm _, fun x hx => hcode x (code_b25 x hx)⟩

noncomputable def instrs_b26 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 26)) (π.pc code 79) [0xE9, 0x3A, 0xFF, 0xFF, 0xFF] 1 (t_b26 π)

theorem instrs_b26_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b26 place_vfscanf) :=
  .last (last_b26 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b26 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 26) (instrs_b26 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe461 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b26 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 26 (b26 place_vfscanf) (instrs_b26 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b26_lockstep cm _, fun x hx => hcode x (code_b26 x hx)⟩

noncomputable def instrs_b27 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 27)) (π.pc code 80) [0x41, 0x0F, 0xB6, 0x44, 0x24, 0x01] (o_b27_0 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 81) [0x4D, 0x89, 0xE6] (o_b27_1 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 82) [0x4D, 0x8D, 0x64, 0x24, 0x01] (o_b27_2 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 57), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 83) [0x89, 0xC2] (o_b27_3 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 57), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 84) [0x83, 0xE8, 0x09] (o_b27_4 π)
    (.cons rmap%[(0, 63), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 57), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 85) [0x83, 0xF8, 0x04] (o_b27_5 π)
    (.last rmap%[(0, 63), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 57), (15, 15), (16, 65), (19, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 86) [0x76, 0xE8] 1 (t_b27 π)))))))

theorem instrs_b27_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b27 place_vfscanf) :=
  .cons (instr_b27_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b27_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b27_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b27_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b27_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b27_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b27 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b27 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 27) (instrs_b27 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe480 24 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b27 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 27 (b27 place_vfscanf) (instrs_b27 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b27_lockstep cm _, fun x hx => hcode x (code_b27 x hx)⟩

noncomputable def instrs_b28 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 28)) (π.pc code 87) [0x80, 0xFA, 0x20] (o_b28_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 88) [0x74, 0xE3] 1 (t_b28 π))

theorem instrs_b28_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b28 place_vfscanf) :=
  .cons (instr_b28_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b28 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b28 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 28) (instrs_b28 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe498 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b28 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 28 (b28 place_vfscanf) (instrs_b28 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b28_lockstep cm _, fun x hx => hcode x (code_b28 x hx)⟩

noncomputable def instrs_b29 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 29)) (π.pc code 89) [0x31, 0xF6] (o_b29_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 90) [0x4C, 0x89, 0xFF] (o_b29_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 91) [0xE8, 0x70, 0xEE, 0xFF, 0xFF] 1 (t_b29 π)))

theorem instrs_b29_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b29 place_vfscanf) :=
  .cons (instr_b29_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b29_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b29 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b29 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 29) (instrs_b29 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe49d 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b29 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 29 (b29 place_vfscanf) (instrs_b29 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b29_lockstep cm _, fun x hx => hcode x (code_b29 x hx)⟩

noncomputable def instrs_b30 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 30)) (π.pc code 92) [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b30_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 93) [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b30_1 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 94) [0x0F, 0x1F, 0x00] 1 (t_b30 π)))

theorem instrs_b30_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b30 place_vfscanf) :=
  .cons (instr_b30_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b30_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b30 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b30 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 30) (instrs_b30 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe4a7 25 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b30 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 30 (b30 place_vfscanf) (instrs_b30 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b30_lockstep cm _, fun x hx => hcode x (code_b30 x hx)⟩

noncomputable def instrs_b31 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 31)) (π.pc code 95) [0x49, 0x8B, 0x47, 0x08] (o_b31_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 96) [0x49, 0x3B, 0x87, 0xB8, 0x00, 0x00, 0x00] (o_b31_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 97) [0x74, 0x45] 1 (t_b31 π)))

theorem instrs_b31_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b31 place_vfscanf) :=
  .cons (instr_b31_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b31_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b31 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b31 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 31) (instrs_b31 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe4c0 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b31 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 31 (b31 place_vfscanf) (instrs_b31 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b31_lockstep cm _, fun x hx => hcode x (code_b31 x hx)⟩

noncomputable def instrs_b32 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 32)) (π.pc code 98) [0x48, 0x8D, 0x50, 0x01] (o_b32_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 99) [0x49, 0x89, 0x57, 0x08] (o_b32_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 100) [0x0F, 0xB6, 0x00] 1 (t_b32 π)))

theorem instrs_b32_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b32 place_vfscanf) :=
  .cons (instr_b32_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b32_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b32 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b32 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 32) (instrs_b32 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe4cd 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b32 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 32 (b32 place_vfscanf) (instrs_b32 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b32_lockstep cm _, fun x hx => hcode x (code_b32 x hx)⟩

noncomputable def instrs_b33 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 33)) (π.pc code 101) [0x8D, 0x50, 0xF7] (o_b33_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 102) [0x83, 0xFA, 0x04] (o_b33_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 103) [0x76, 0xE0] 1 (t_b33 π)))

theorem instrs_b33_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b33 place_vfscanf) :=
  .cons (instr_b33_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b33_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b33 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b33 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 33) (instrs_b33 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe4d8 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b33 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 33 (b33 place_vfscanf) (instrs_b33 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b33_lockstep cm _, fun x hx => hcode x (code_b33 x hx)⟩

noncomputable def instrs_b34 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 34)) (π.pc code 104) [0x83, 0xF8, 0x20] (o_b34_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 105) [0x74, 0xDB] 1 (t_b34 π))

theorem instrs_b34_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b34 place_vfscanf) :=
  .cons (instr_b34_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b34 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b34 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 34) (instrs_b34 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe4e0 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b34 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 34 (b34 place_vfscanf) (instrs_b34 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b34_lockstep cm _, fun x hx => hcode x (code_b34 x hx)⟩

noncomputable def instrs_b35 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 35)) (π.pc code 106) [0x49, 0x83, 0xBF, 0xC0, 0x00, 0x00, 0x00, 0x00] (o_b35_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 107) [0x49, 0x8B, 0x47, 0x08] (o_b35_1 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 108) [0x78, 0x08] 1 (t_b35 π)))

theorem instrs_b35_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b35 place_vfscanf) :=
  .cons (instr_b35_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b35_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b35 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b35 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 35) (instrs_b35 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe4e5 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b35 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 35 (b35 place_vfscanf) (instrs_b35 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b35_lockstep cm _, fun x hx => hcode x (code_b35 x hx)⟩

noncomputable def instrs_b36 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 36)) (π.pc code 109) [0x48, 0x83, 0xE8, 0x01] (o_b36_0 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 110) [0x49, 0x89, 0x47, 0x08] 1 (t_b36 π))

theorem instrs_b36_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b36 place_vfscanf) :=
  .cons (instr_b36_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b36 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b36 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 36) (instrs_b36 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe4f3 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b36 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 36 (b36 place_vfscanf) (instrs_b36 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b36_lockstep cm _, fun x hx => hcode x (code_b36 x hx)⟩

noncomputable def instrs_b37 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 37)) (π.pc code 111) [0x49, 0x2B, 0x47, 0x58] (o_b37_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 112) [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00] (o_b37_1 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 113) [0x49, 0x01, 0xC5] 1 (t_b37 π)))

theorem instrs_b37_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b37 place_vfscanf) :=
  .cons (instr_b37_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b37_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b37 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b37 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 37) (instrs_b37 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe4fb 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b37 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 37 (b37 place_vfscanf) (instrs_b37 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b37_lockstep cm _, fun x hx => hcode x (code_b37 x hx)⟩

noncomputable def instrs_b38 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 38)) (π.pc code 114) [0x4D, 0x8D, 0x66, 0x01] (o_b38_0 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 115) [0xE9, 0x93, 0xFE, 0xFF, 0xFF] 1 (t_b38 π))

theorem instrs_b38_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b38 place_vfscanf) :=
  .cons (instr_b38_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b38 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b38 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 38) (instrs_b38 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe509 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b38 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 38 (b38 place_vfscanf) (instrs_b38 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b38_lockstep cm _, fun x hx => hcode x (code_b38 x hx)⟩

noncomputable def instrs_b39 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 39)) (π.pc code 116) [0x4C, 0x89, 0xFF] (o_b39_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 117) [0xE8, 0x37, 0xEE, 0xFF, 0xFF] 1 (t_b39 π))

theorem instrs_b39_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b39 place_vfscanf) :=
  .cons (instr_b39_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b39 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b39 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 39) (instrs_b39 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe512 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b39 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 39 (b39 place_vfscanf) (instrs_b39 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b39_lockstep cm _, fun x hx => hcode x (code_b39 x hx)⟩

noncomputable def instrs_b40 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 40)) (π.pc code 118) [0xEB, 0xBC] 1 (t_b40 π)

theorem instrs_b40_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b40 place_vfscanf) :=
  .last (last_b40 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b40 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 40) (instrs_b40 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe51a 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b40 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 40 (b40 place_vfscanf) (instrs_b40 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b40_lockstep cm _, fun x hx => hcode x (code_b40 x hx)⟩

noncomputable def instrs_b41 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 41)) (π.pc code 119) [0x4D, 0x8D, 0x74, 0x24, 0x01] (o_b41_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 120) [0xEB, 0x21] 1 (t_b41 π))

theorem instrs_b41_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b41 place_vfscanf) :=
  .cons (instr_b41_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b41 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b41 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 41) (instrs_b41 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe51c 7 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b41 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 41 (b41 place_vfscanf) (instrs_b41 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b41_lockstep cm _, fun x hx => hcode x (code_b41 x hx)⟩

noncomputable def instrs_b42 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 42)) (π.pc code 121) [0x4C, 0x89, 0xFF] (o_b42_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 122) [0xE8, 0x26, 0xEE, 0xFF, 0xFF] 1 (t_b42 π))

theorem instrs_b42_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b42 place_vfscanf) :=
  .cons (instr_b42_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b42 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b42 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 42) (instrs_b42 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe523 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b42 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 42 (b42 place_vfscanf) (instrs_b42 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b42_lockstep cm _, fun x hx => hcode x (code_b42 x hx)⟩

noncomputable def instrs_b43 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 43)) (π.pc code 123) [0xEB, 0x2B] 1 (t_b43 π)

theorem instrs_b43_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b43 place_vfscanf) :=
  .last (last_b43 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b43 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 43) (instrs_b43 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe52b 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b43 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 43 (b43 place_vfscanf) (instrs_b43 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b43_lockstep cm _, fun x hx => hcode x (code_b43 x hx)⟩

noncomputable def instrs_b44 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 44)) (π.pc code 124) [0x49, 0x8B, 0x47, 0x08] 1 (t_b44 π)

theorem instrs_b44_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b44 place_vfscanf) :=
  .last (last_b44 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b44 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 44) (instrs_b44 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe540 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b44 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 44 (b44 place_vfscanf) (instrs_b44 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b44_lockstep cm _, fun x hx => hcode x (code_b44 x hx)⟩

noncomputable def instrs_b45 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 45)) (π.pc code 125) [0x49, 0x3B, 0x87, 0xB8, 0x00, 0x00, 0x00] (o_b45_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 126) [0x74, 0xD6] 1 (t_b45 π))

theorem instrs_b45_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b45 place_vfscanf) :=
  .cons (instr_b45_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b45 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b45 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 45) (instrs_b45 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe544 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b45 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 45 (b45 place_vfscanf) (instrs_b45 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b45_lockstep cm _, fun x hx => hcode x (code_b45 x hx)⟩

noncomputable def instrs_b46 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 46)) (π.pc code 127) [0x48, 0x8D, 0x50, 0x01] (o_b46_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 128) [0x49, 0x89, 0x57, 0x08] (o_b46_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 129) [0x0F, 0xB6, 0x00] 1 (t_b46 π)))

theorem instrs_b46_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b46 place_vfscanf) :=
  .cons (instr_b46_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b46_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b46 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b46 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 46) (instrs_b46 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe54d 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b46 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 46 (b46 place_vfscanf) (instrs_b46 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b46_lockstep cm _, fun x hx => hcode x (code_b46 x hx)⟩

noncomputable def instrs_b47 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 47)) (π.pc code 130) [0x8D, 0x50, 0xF7] (o_b47_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 131) [0x83, 0xFA, 0x04] (o_b47_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 132) [0x76, 0xE0] 1 (t_b47 π)))

theorem instrs_b47_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b47 place_vfscanf) :=
  .cons (instr_b47_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b47_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b47 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b47 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 47) (instrs_b47 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe558 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b47 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 47 (b47 place_vfscanf) (instrs_b47 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b47_lockstep cm _, fun x hx => hcode x (code_b47 x hx)⟩

noncomputable def instrs_b48 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 48)) (π.pc code 133) [0x83, 0xF8, 0x20] (o_b48_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 134) [0x74, 0xDB] 1 (t_b48 π))

theorem instrs_b48_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b48 place_vfscanf) :=
  .cons (instr_b48_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b48 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b48 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 48) (instrs_b48 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe560 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b48 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 48 (b48 place_vfscanf) (instrs_b48 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b48_lockstep cm _, fun x hx => hcode x (code_b48 x hx)⟩

noncomputable def instrs_b49 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 49)) (π.pc code 135) [0x41, 0x0F, 0xB6, 0x54, 0x24, 0x01] (o_b49_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 136) [0x4D, 0x89, 0xF4] (o_b49_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 137) [0xE9, 0x9B, 0xFE, 0xFF, 0xFF] 1 (t_b49 π)))

theorem instrs_b49_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b49 place_vfscanf) :=
  .cons (instr_b49_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b49_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b49 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b49 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 49) (instrs_b49 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe565 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b49 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 49 (b49 place_vfscanf) (instrs_b49 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b49_lockstep cm _, fun x hx => hcode x (code_b49 x hx)⟩

noncomputable def instrs_b50 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 50)) (π.pc code 138) [0x4C, 0x89, 0xFF] (o_b50_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 139) [0xE8, 0xD6, 0xED, 0xFF, 0xFF] 1 (t_b50 π))

theorem instrs_b50_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b50 place_vfscanf) :=
  .cons (instr_b50_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b50 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b50 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 50) (instrs_b50 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe573 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b50 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 50 (b50 place_vfscanf) (instrs_b50 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b50_lockstep cm _, fun x hx => hcode x (code_b50 x hx)⟩

noncomputable def instrs_b51 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 51)) (π.pc code 140) [0x41, 0x0F, 0xB6, 0x14, 0x24] (o_b51_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 141) [0xE9, 0x89, 0xFE, 0xFF, 0xFF] 1 (t_b51 π))

theorem instrs_b51_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b51 place_vfscanf) :=
  .cons (instr_b51_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b51 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b51 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 51) (instrs_b51 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe57b 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b51 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 51 (b51 place_vfscanf) (instrs_b51 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b51_lockstep cm _, fun x hx => hcode x (code_b51 x hx)⟩

noncomputable def instrs_b52 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 52)) (π.pc code 142) [0x49, 0x8B, 0x47, 0x08] (o_b52_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 143) [0x49, 0x2B, 0x47, 0x58] (o_b52_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 144) [0x4D, 0x89, 0xE6] (o_b52_2 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 145) [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00] (o_b52_3 π)
    (.cons rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 146) [0x49, 0x01, 0xC5] (o_b52_4 π)
    (.last rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 63), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 147) [0xE9, 0x6A, 0xFF, 0xFF, 0xFF] 1 (t_b52 π))))))

theorem instrs_b52_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b52 place_vfscanf) :=
  .cons (instr_b52_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b52_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b52_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b52_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b52_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b52 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b52 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 52) (instrs_b52 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe585 26 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b52 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 52 (b52 place_vfscanf) (instrs_b52 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b52_lockstep cm _, fun x hx => hcode x (code_b52 x hx)⟩

noncomputable def instrs_b53 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 53)) (π.pc code 148) [0x3C, 0x2A] (o_b53_0 π)
    (.last rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 149) [0x74, 0x36] 1 (t_b53 π))

theorem instrs_b53_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b53 place_vfscanf) :=
  .cons (instr_b53_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b53 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b53 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 53) (instrs_b53 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe59f 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b53 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 53 (b53 place_vfscanf) (instrs_b53 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b53_lockstep cm _, fun x hx => hcode x (code_b53 x hx)⟩

noncomputable def instrs_b54 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 54)) (π.pc code 150) [0x0F, 0xB6, 0xF0] (o_b54_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 151) [0x8D, 0x56, 0xD0] (o_b54_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 152) [0x83, 0xFA, 0x09] (o_b54_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 153) [0x77, 0x08] 1 (t_b54 π))))

theorem instrs_b54_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b54 place_vfscanf) :=
  .cons (instr_b54_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b54_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b54_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b54 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b54 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 54) (instrs_b54 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe5a3 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b54 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 54 (b54 place_vfscanf) (instrs_b54 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b54_lockstep cm _, fun x hx => hcode x (code_b54 x hx)⟩

noncomputable def instrs_b55 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 55)) (π.pc code 154) [0x41, 0x80, 0x7C, 0x24, 0x02, 0x24] (o_b55_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 155) [0x74, 0x3A] 1 (t_b55 π))

theorem instrs_b55_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b55 place_vfscanf) :=
  .cons (instr_b55_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b55 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b55 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 55) (instrs_b55 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe5ae 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b55 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 55 (b55 place_vfscanf) (instrs_b55 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b55_lockstep cm _, fun x hx => hcode x (code_b55 x hx)⟩

noncomputable def instrs_b56 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 56)) (π.pc code 156) [0x8B, 0x13] (o_b56_0 π)
    (.cons rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 157) [0x83, 0xFA, 0x2F] (o_b56_1 π)
    (.last rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 158) [0x77, 0x50] 1 (t_b56 π)))

theorem instrs_b56_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b56 place_vfscanf) :=
  .cons (instr_b56_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b56_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b56 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b56 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 56) (instrs_b56 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe5b6 7 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b56 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 56 (b56 place_vfscanf) (instrs_b56 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b56_lockstep cm _, fun x hx => hcode x (code_b56 x hx)⟩

noncomputable def instrs_b57 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 57)) (π.pc code 159) [0x89, 0xD7] (o_b57_0 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 160) [0x83, 0xC2, 0x08] (o_b57_1 π)
    (.cons rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 161) [0x48, 0x03, 0x7B, 0x10] (o_b57_2 π)
    (.last rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 162) [0x89, 0x13] 1 (t_b57 π))))

theorem instrs_b57_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b57 place_vfscanf) :=
  .cons (instr_b57_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b57_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b57_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b57 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b57 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 57) (instrs_b57 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe5bd 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b57 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 57 (b57 place_vfscanf) (instrs_b57 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b57_lockstep cm _, fun x hx => hcode x (code_b57 x hx)⟩

noncomputable def instrs_b58 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 58)) (π.pc code 163) [0x48, 0x8B, 0x0F] (o_b58_0 π)
    (.cons rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 164) [0x49, 0x8D, 0x54, 0x24, 0x01] (o_b58_1 π)
    (.last rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 165) [0x48, 0x89, 0x0C, 0x24] 1 (t_b58 π)))

theorem instrs_b58_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b58 place_vfscanf) :=
  .cons (instr_b58_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b58_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b58 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b58 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 58) (instrs_b58 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe5c8 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b58 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 58 (b58 place_vfscanf) (instrs_b58 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b58_lockstep cm _, fun x hx => hcode x (code_b58 x hx)⟩

noncomputable def instrs_b59 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 59)) (π.pc code 166) [0x45, 0x31, 0xE4] (o_b59_0 π)
    (.last rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 55), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 167) [0xEB, 0x59] 1 (t_b59 π))

theorem instrs_b59_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b59 place_vfscanf) :=
  .cons (instr_b59_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b59 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b59 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 59) (instrs_b59 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe5d4 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b59 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 59 (b59 place_vfscanf) (instrs_b59 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b59_lockstep cm _, fun x hx => hcode x (code_b59 x hx)⟩

noncomputable def instrs_b60 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 60)) (π.pc code 168) [0x41, 0x0F, 0xB6, 0x74, 0x24, 0x02] (o_b60_0 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 169) [0x48, 0xC7, 0x04, 0x24, 0x00, 0x00, 0x00, 0x00] (o_b60_1 π)
    (.cons rmap%[(3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 170) [0x49, 0x8D, 0x54, 0x24, 0x02] (o_b60_2 π)
    (.cons rmap%[(2, 58), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 171) [0x89, 0xF0] (o_b60_3 π)
    (.last rmap%[(0, 60), (2, 58), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 172) [0xEB, 0xE4] 1 (t_b60 π)))))

theorem instrs_b60_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b60 place_vfscanf) :=
  .cons (instr_b60_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b60_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b60_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b60_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b60 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b60 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 60) (instrs_b60 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe5d9 23 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b60 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 60 (b60 place_vfscanf) (instrs_b60 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b60_lockstep cm _, fun x hx => hcode x (code_b60 x hx)⟩

noncomputable def instrs_b61 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 61)) (π.pc code 173) [0x89, 0xD6] (o_b61_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 174) [0x48, 0x89, 0xDF] (o_b61_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 175) [0xE8, 0x86, 0xFC, 0xFF, 0xFF] 1 (t_b61 π)))

theorem instrs_b61_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b61 place_vfscanf) :=
  .cons (instr_b61_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b61_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b61 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b61 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 61) (instrs_b61 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe5f0 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b61 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 61 (b61 place_vfscanf) (instrs_b61 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b61_lockstep cm _, fun x hx => hcode x (code_b61 x hx)⟩

noncomputable def instrs_b62 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 62)) (π.pc code 176) [0x41, 0x0F, 0xB6, 0x74, 0x24, 0x03] (o_b62_0 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 177) [0x49, 0x8D, 0x54, 0x24, 0x03] (o_b62_1 π)
    (.cons rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 178) [0x48, 0x89, 0x04, 0x24] (o_b62_2 π)
    (.cons rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 179) [0x89, 0xF0] (o_b62_3 π)
    (.last rmap%[(0, 60), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 180) [0xEB, 0xC7] 1 (t_b62 π)))))

theorem instrs_b62_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b62 place_vfscanf) :=
  .cons (instr_b62_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b62_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b62_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b62_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b62 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b62 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 62) (instrs_b62 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe5fa 19 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b62 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 62 (b62 place_vfscanf) (instrs_b62 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b62_lockstep cm _, fun x hx => hcode x (code_b62 x hx)⟩

noncomputable def instrs_b63 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 63)) (π.pc code 181) [0x48, 0x8B, 0x7B, 0x08] (o_b63_0 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 182) [0x48, 0x8D, 0x57, 0x08] (o_b63_1 π)
    (.cons rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 183) [0x48, 0x89, 0x53, 0x08] (o_b63_2 π)
    (.last rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 184) [0xEB, 0xAD] 1 (t_b63 π))))

theorem instrs_b63_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b63 place_vfscanf) :=
  .cons (instr_b63_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b63_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b63_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b63 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b63 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 63) (instrs_b63 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe60d 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b63 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 63 (b63 place_vfscanf) (instrs_b63 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b63_lockstep cm _, fun x hx => hcode x (code_b63 x hx)⟩

noncomputable def instrs_b64 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 64)) (π.pc code 185) [0x43, 0x8D, 0x04, 0xA4] (o_b64_0 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 186) [0x44, 0x8D, 0x64, 0x46, 0xD0] (o_b64_1 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 187) [0x0F, 0xB6, 0x72, 0x01] (o_b64_2 π)
    (.cons rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 188) [0x4C, 0x89, 0xCA] (o_b64_3 π)
    (.last rmap%[(0, 55), (2, 61), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 189) [0x89, 0xF0] 1 (t_b64 π)))))

theorem instrs_b64_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b64 place_vfscanf) :=
  .cons (instr_b64_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b64_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b64_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b64_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b64 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b64 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 64) (instrs_b64 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe620 18 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b64 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 64 (b64 place_vfscanf) (instrs_b64 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b64_lockstep cm _, fun x hx => hcode x (code_b64 x hx)⟩

noncomputable def instrs_b65 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 65)) (π.pc code 190) [0x8D, 0x4E, 0xD0] (o_b65_0 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 191) [0x4C, 0x8D, 0x4A, 0x01] (o_b65_1 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 192) [0x83, 0xF9, 0x09] (o_b65_2 π)
    (.last rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 193) [0x76, 0xE2] 1 (t_b65 π))))

theorem instrs_b65_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b65 place_vfscanf) :=
  .cons (instr_b65_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b65_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b65_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b65 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b65 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 65) (instrs_b65 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe632 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b65 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 65 (b65 place_vfscanf) (instrs_b65 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b65_lockstep cm _, fun x hx => hcode x (code_b65 x hx)⟩

noncomputable def instrs_b66 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 66)) (π.pc code 194) [0xC7, 0x44, 0x24, 0x10, 0x00, 0x00, 0x00, 0x00] (o_b66_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 195) [0x3C, 0x6D] (o_b66_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 196) [0x74, 0x6D] 1 (t_b66 π)))

theorem instrs_b66_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b66 place_vfscanf) :=
  .cons (instr_b66_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b66_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b66 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b66 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 66) (instrs_b66 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe63e 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b66 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 66 (b66 place_vfscanf) (instrs_b66 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b66_lockstep cm _, fun x hx => hcode x (code_b66 x hx)⟩

noncomputable def instrs_b67 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 67)) (π.pc code 197) [0x4D, 0x89, 0xCE] (o_b67_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 198) [0x3C, 0x6A] (o_b67_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 199) [0x0F, 0x87, 0x2B, 0x01, 0x00, 0x00] 1 (t_b67 π)))

theorem instrs_b67_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b67 place_vfscanf) :=
  .cons (instr_b67_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b67_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b67 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b67 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 67) (instrs_b67 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe64a 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b67 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 67 (b67 place_vfscanf) (instrs_b67 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b67_lockstep cm _, fun x hx => hcode x (code_b67 x hx)⟩

noncomputable def instrs_b68 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 68)) (π.pc code 200) [0x3C, 0x52] (o_b68_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 201) [0x0F, 0x86, 0x8A, 0x00, 0x00, 0x00] 1 (t_b68 π))

theorem instrs_b68_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b68 place_vfscanf) :=
  .cons (instr_b68_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b68 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b68 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 68) (instrs_b68 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe655 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b68 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 68 (b68 place_vfscanf) (instrs_b68 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b68_lockstep cm _, fun x hx => hcode x (code_b68 x hx)⟩

noncomputable def instrs_b69 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 69)) (π.pc code 202) [0x8D, 0x48, 0xAD] (o_b69_0 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 203) [0xBE, 0x01, 0x00, 0x00, 0x00] (o_b69_1 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 204) [0x48, 0xD3, 0xE6] (o_b69_2 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 205) [0xF7, 0xC6, 0x21, 0x41, 0x5F, 0x00] (o_b69_3 π)
    (.last rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 206) [0x0F, 0x85, 0xD3, 0x00, 0x00, 0x00] 1 (t_b69 π)))))

theorem instrs_b69_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b69 place_vfscanf) :=
  .cons (instr_b69_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b69_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b69_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b69_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b69 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b69 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 69) (instrs_b69 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe65d 23 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b69 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 69 (b69 place_vfscanf) (instrs_b69 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b69_lockstep cm _, fun x hx => hcode x (code_b69 x hx)⟩

noncomputable def instrs_b70 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 70)) (π.pc code 207) [0x3C, 0x6A] (o_b70_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 208) [0x0F, 0x84, 0xD5, 0x01, 0x00, 0x00] 1 (t_b70 π))

theorem instrs_b70_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b70 place_vfscanf) :=
  .cons (instr_b70_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b70 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b70 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 70) (instrs_b70 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe674 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b70 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 70 (b70 place_vfscanf) (instrs_b70 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b70_lockstep cm _, fun x hx => hcode x (code_b70 x hx)⟩

noncomputable def instrs_b71 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 71)) (π.pc code 209) [0x3C, 0x68] (o_b71_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 210) [0x0F, 0x84, 0xDE, 0x01, 0x00, 0x00] 1 (t_b71 π))

theorem instrs_b71_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b71 place_vfscanf) :=
  .cons (instr_b71_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b71 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b71 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 71) (instrs_b71 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe67c 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b71 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 71 (b71 place_vfscanf) (instrs_b71 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b71_lockstep cm _, fun x hx => hcode x (code_b71 x hx)⟩

noncomputable def instrs_b72 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 72)) (π.pc code 211) [0x85, 0xED] (o_b72_0 π)
    (.cons rmap%[(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 212) [0xB8, 0xFF, 0xFF, 0xFF, 0xFF] (o_b72_1 π)
    (.cons rmap%[(0, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 213) [0x0F, 0x44, 0xE8] (o_b72_2 π)
    (.last rmap%[(0, 57), (2, 2), (3, 3), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 214) [0xEB, 0x02] 1 (t_b72 π))))

theorem instrs_b72_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b72 place_vfscanf) :=
  .cons (instr_b72_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b72_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b72_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b72 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b72 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 72) (instrs_b72 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe684 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b72 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 72 (b72 place_vfscanf) (instrs_b72 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b72_lockstep cm _, fun x hx => hcode x (code_b72 x hx)⟩

noncomputable def instrs_b73 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 73)) (π.pc code 215) [0xDD, 0xD8] 0 (t_b73 π)

theorem instrs_b73_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b73 place_vfscanf) :=
  .last (last_b73 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b73 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 73) (instrs_b73 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe690 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b73 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 73 (b73 place_vfscanf) (instrs_b73 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b73_lockstep cm _, fun x hx => hcode x (code_b73 x hx)⟩

noncomputable def instrs_b74 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 74)) (π.pc code 216) [0x8B, 0x4C, 0x24, 0x10] (o_b74_0 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 217) [0x85, 0xC9] (o_b74_1 π)
    (.last rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 218) [0x0F, 0x84, 0x8F, 0xFD, 0xFF, 0xFF] 1 (t_b74 π)))

theorem instrs_b74_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b74 place_vfscanf) :=
  .cons (instr_b74_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b74_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b74 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b74 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 74) (instrs_b74 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe692 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b74 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 74 (b74 place_vfscanf) (instrs_b74 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b74_lockstep cm _, fun x hx => hcode x (code_b74 x hx)⟩

noncomputable def instrs_b75 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 75)) (π.pc code 219) [0x48, 0x8B, 0x7C, 0x24, 0x18] (o_b75_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 220) [0xE8, 0x7F, 0x6A, 0xFF, 0xFF] 1 (t_b75 π))

theorem instrs_b75_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b75 place_vfscanf) :=
  .cons (instr_b75_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b75 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b75 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 75) (instrs_b75 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe69e 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b75 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 75 (b75 place_vfscanf) (instrs_b75 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b75_lockstep cm _, fun x hx => hcode x (code_b75 x hx)⟩

noncomputable def instrs_b76 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 76)) (π.pc code 221) [0x48, 0x8B, 0x7C, 0x24, 0x20] (o_b76_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 222) [0xE8, 0x75, 0x6A, 0xFF, 0xFF] 1 (t_b76 π))

theorem instrs_b76_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b76 place_vfscanf) :=
  .cons (instr_b76_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b76 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b76 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 76) (instrs_b76 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe6a8 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b76 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 76 (b76 place_vfscanf) (instrs_b76 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b76_lockstep cm _, fun x hx => hcode x (code_b76 x hx)⟩

noncomputable def instrs_b77 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 77)) (π.pc code 223) [0xE9, 0x76, 0xFD, 0xFF, 0xFF] 1 (t_b77 π)

theorem instrs_b77_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b77 place_vfscanf) :=
  .last (last_b77 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b77 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 77) (instrs_b77 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe6b2 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b77 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 77 (b77 place_vfscanf) (instrs_b77 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b77_lockstep cm _, fun x hx => hcode x (code_b77 x hx)⟩

noncomputable def instrs_b78 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 78)) (π.pc code 224) [0x48, 0xC7, 0x44, 0x24, 0x20, 0x00, 0x00, 0x00, 0x00] (o_b78_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 225) [0x31, 0xC0] (o_b78_1 π)
    (.cons rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 226) [0x48, 0x83, 0x3C, 0x24, 0x00] (o_b78_2 π)
    (.cons rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 227) [0x48, 0xC7, 0x44, 0x24, 0x18, 0x00, 0x00, 0x00, 0x00] (o_b78_3 π)
    (.cons rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 228) [0x0F, 0x95, 0xC0] (o_b78_4 π)
    (.cons rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 229) [0x89, 0x44, 0x24, 0x10] (o_b78_5 π)
    (.cons rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 230) [0x0F, 0xB6, 0x42, 0x01] (o_b78_6 π)
    (.cons rmap%[(0, 64), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 231) [0x4C, 0x89, 0xCA] (o_b78_7 π)
    (.cons rmap%[(0, 64), (1, 1), (2, 66), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 232) [0x4D, 0x8D, 0x49, 0x01] (o_b78_8 π)
    (.last rmap%[(0, 64), (1, 1), (2, 66), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 68), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 233) [0xE9, 0x63, 0xFF, 0xFF, 0xFF] 1 (t_b78 π))))))))))

theorem instrs_b78_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b78 place_vfscanf) :=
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

theorem code_b78 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 78) (instrs_b78 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe6b7 48 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b78 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 78 (b78 place_vfscanf) (instrs_b78 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b78_lockstep cm _, fun x hx => hcode x (code_b78 x hx)⟩

noncomputable def instrs_b79 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 79)) (π.pc code 234) [0x3C, 0x4C] (o_b79_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 235) [0x75, 0x11] 1 (t_b79 π))

theorem instrs_b79_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b79 place_vfscanf) :=
  .cons (instr_b79_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b79 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b79 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 79) (instrs_b79 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe6e7 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b79 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 79 (b79 place_vfscanf) (instrs_b79 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b79_lockstep cm _, fun x hx => hcode x (code_b79 x hx)⟩

noncomputable def instrs_b80 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 80)) (π.pc code 236) [0xC7, 0x44, 0x24, 0x14, 0x02, 0x00, 0x00, 0x00] (o_b80_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 237) [0x0F, 0xB6, 0x42, 0x01] (o_b80_1 π)
    (.last rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 238) [0xE9, 0xC7, 0x00, 0x00, 0x00] 1 (t_b80 π)))

theorem instrs_b80_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b80 place_vfscanf) :=
  .cons (instr_b80_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b80_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b80 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b80 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 80) (instrs_b80 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe6eb 17 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b80 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 80 (b80 place_vfscanf) (instrs_b80 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b80_lockstep cm _, fun x hx => hcode x (code_b80 x hx)⟩

noncomputable def instrs_b81 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 81)) (π.pc code 239) [0x77, 0x86] 1 (t_b81 π)

theorem instrs_b81_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b81 place_vfscanf) :=
  .last (last_b81 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b81 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 81) (instrs_b81 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe6fc 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b81 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 81 (b81 place_vfscanf) (instrs_b81 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b81_lockstep cm _, fun x hx => hcode x (code_b81 x hx)⟩

noncomputable def instrs_b82 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 82)) (π.pc code 240) [0x3C, 0x43] (o_b82_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 241) [0x0F, 0x84, 0x46, 0x02, 0x00, 0x00] 1 (t_b82 π))

theorem instrs_b82_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b82 place_vfscanf) :=
  .cons (instr_b82_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b82 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b82 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 82) (instrs_b82 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe6fe 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b82 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 82 (b82 place_vfscanf) (instrs_b82 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b82_lockstep cm _, fun x hx => hcode x (code_b82 x hx)⟩

noncomputable def instrs_b83 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 83)) (π.pc code 242) [0x77, 0x66] 1 (t_b83 π)

theorem instrs_b83_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b83 place_vfscanf) :=
  .last (last_b83 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b83 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 83) (instrs_b83 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe706 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b83 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 83 (b83 place_vfscanf) (instrs_b83 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b83_lockstep cm _, fun x hx => hcode x (code_b83 x hx)⟩

noncomputable def instrs_b84 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 84)) (π.pc code 243) [0x3C, 0x41] (o_b84_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 244) [0x0F, 0x85, 0x74, 0xFF, 0xFF, 0xFF] 1 (t_b84 π))

theorem instrs_b84_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b84 place_vfscanf) :=
  .cons (instr_b84_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b84 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b84 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 84) (instrs_b84 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe708 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b84 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 84 (b84 place_vfscanf) (instrs_b84 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b84_lockstep cm _, fun x hx => hcode x (code_b84 x hx)⟩

noncomputable def instrs_b85 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 85)) (π.pc code 245) [0xC7, 0x44, 0x24, 0x0C, 0x41, 0x00, 0x00, 0x00] (o_b85_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 246) [0x49, 0x89, 0xD6] (o_b85_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 56), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 247) [0xC7, 0x44, 0x24, 0x14, 0x00, 0x00, 0x00, 0x00] (o_b85_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 56), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 248) [0xE9, 0x9D, 0x01, 0x00, 0x00] 1 (t_b85 π))))

theorem instrs_b85_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b85 place_vfscanf) :=
  .cons (instr_b85_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b85_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b85_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b85 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b85 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 85) (instrs_b85 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe710 24 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b85 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 85 (b85 place_vfscanf) (instrs_b85 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b85_lockstep cm _, fun x hx => hcode x (code_b85 x hx)⟩

noncomputable def instrs_b86 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 86)) (π.pc code 249) [0x0F, 0xB6, 0xF8] (o_b86_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 250) [0x89, 0x7C, 0x24, 0x0C] (o_b86_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 251) [0x3C, 0x6E] (o_b86_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 252) [0x0F, 0x84, 0xFB, 0x01, 0x00, 0x00] 1 (t_b86 π))))

theorem instrs_b86_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b86 place_vfscanf) :=
  .cons (instr_b86_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b86_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b86_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b86 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b86 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 86) (instrs_b86 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe728 15 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b86 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 86 (b86 place_vfscanf) (instrs_b86 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b86_lockstep cm _, fun x hx => hcode x (code_b86 x hx)⟩

noncomputable def instrs_b87 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 87)) (π.pc code 253) [0xC7, 0x44, 0x24, 0x14, 0x00, 0x00, 0x00, 0x00] (o_b87_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 254) [0x49, 0x89, 0xD6] (o_b87_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 56), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 255) [0xE9, 0x7E, 0x01, 0x00, 0x00] 1 (t_b87 π)))

theorem instrs_b87_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b87 place_vfscanf) :=
  .cons (instr_b87_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b87_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b87 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b87 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 87) (instrs_b87 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe737 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b87 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 87 (b87 place_vfscanf) (instrs_b87 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b87_lockstep cm _, fun x hx => hcode x (code_b87 x hx)⟩

noncomputable def instrs_b88 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 88)) (π.pc code 256) [0x89, 0xC1] (o_b88_0 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 257) [0x83, 0xE1, 0x2F] (o_b88_1 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 258) [0x80, 0xF9, 0x03] (o_b88_2 π)
    (.last rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 259) [0x0F, 0x84, 0x4B, 0x01, 0x00, 0x00] 1 (t_b88 π))))

theorem instrs_b88_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b88 place_vfscanf) :=
  .cons (instr_b88_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b88_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b88_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b88 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b88 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 88) (instrs_b88 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe747 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b88 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 88 (b88 place_vfscanf) (instrs_b88 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b88_lockstep cm _, fun x hx => hcode x (code_b88 x hx)⟩

noncomputable def instrs_b89 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 89)) (π.pc code 260) [0x3C, 0x63] (o_b89_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 261) [0x0F, 0x84, 0xFC, 0x01, 0x00, 0x00] 1 (t_b89 π))

theorem instrs_b89_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b89 place_vfscanf) :=
  .cons (instr_b89_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b89 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b89 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 89) (instrs_b89 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe755 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b89 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 89 (b89 place_vfscanf) (instrs_b89 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b89_lockstep cm _, fun x hx => hcode x (code_b89 x hx)⟩

noncomputable def instrs_b90 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 90)) (π.pc code 262) [0x89, 0x44, 0x24, 0x0C] (o_b90_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 263) [0x49, 0x89, 0xD6] (o_b90_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 56), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 264) [0xC7, 0x44, 0x24, 0x14, 0x00, 0x00, 0x00, 0x00] (o_b90_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 56), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 265) [0xEB, 0x7D] 1 (t_b90 π))))

theorem instrs_b90_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b90 place_vfscanf) :=
  .cons (instr_b90_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b90_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b90_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b90 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b90 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 90) (instrs_b90 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe75d 17 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b90 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 90 (b90 place_vfscanf) (instrs_b90 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b90_lockstep cm _, fun x hx => hcode x (code_b90 x hx)⟩

noncomputable def instrs_b91 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 91)) (π.pc code 266) [0x8D, 0x48, 0xBB] (o_b91_0 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 267) [0x80, 0xF9, 0x02] (o_b91_1 π)
    (.last rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 268) [0x0F, 0x87, 0x0A, 0xFF, 0xFF, 0xFF] 1 (t_b91 π)))

theorem instrs_b91_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b91 place_vfscanf) :=
  .cons (instr_b91_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b91_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b91 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b91 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 91) (instrs_b91 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe76e 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b91 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 91 (b91 place_vfscanf) (instrs_b91 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b91_lockstep cm _, fun x hx => hcode x (code_b91 x hx)⟩

noncomputable def instrs_b92 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 92)) (π.pc code 269) [0x89, 0x44, 0x24, 0x0C] (o_b92_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 270) [0xEB, 0xB7] 1 (t_b92 π))

theorem instrs_b92_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b92 place_vfscanf) :=
  .cons (instr_b92_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b92 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b92 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 92) (instrs_b92 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe77a 6 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b92 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 92 (b92 place_vfscanf) (instrs_b92 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b92_lockstep cm _, fun x hx => hcode x (code_b92 x hx)⟩

noncomputable def instrs_b93 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 93)) (π.pc code 271) [0x8D, 0x48, 0x94] (o_b93_0 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 272) [0x80, 0xF9, 0x0E] (o_b93_1 π)
    (.last rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 273) [0x0F, 0x87, 0xF8, 0xFE, 0xFF, 0xFF] 1 (t_b93 π)))

theorem instrs_b93_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b93 place_vfscanf) :=
  .cons (instr_b93_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b93_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b93 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b93 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 93) (instrs_b93 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe780 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b93 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 93 (b93 place_vfscanf) (instrs_b93 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b93_lockstep cm _, fun x hx => hcode x (code_b93 x hx)⟩

noncomputable def instrs_b94 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 94)) (π.pc code 274) [0xBE, 0x01, 0x00, 0x00, 0x00] (o_b94_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 275) [0x48, 0xD3, 0xE6] (o_b94_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 276) [0x48, 0x89, 0xF1] (o_b94_2 π)
    (.cons rmap%[(0, 0), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 277) [0xF7, 0xC6, 0x9C, 0x12, 0x00, 0x00] (o_b94_3 π)
    (.last rmap%[(0, 0), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 278) [0x75, 0x89] 1 (t_b94 π)))))

theorem instrs_b94_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b94 place_vfscanf) :=
  .cons (instr_b94_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b94_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b94_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b94_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b94 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b94 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 94) (instrs_b94 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe78c 19 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b94 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 94 (b94 place_vfscanf) (instrs_b94 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b94_lockstep cm _, fun x hx => hcode x (code_b94 x hx)⟩

noncomputable def instrs_b95 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 95)) (π.pc code 279) [0xF6, 0xC5, 0x41] (o_b95_0 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 280) [0x75, 0x13] 1 (t_b95 π))

theorem instrs_b95_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b95 place_vfscanf) :=
  .cons (instr_b95_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b95 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b95 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 95) (instrs_b95 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe79f 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b95 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 95 (b95 place_vfscanf) (instrs_b95 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b95_lockstep cm _, fun x hx => hcode x (code_b95 x hx)⟩

noncomputable def instrs_b96 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 96)) (π.pc code 281) [0x83, 0xE1, 0x01] (o_b96_0 π)
    (.last rmap%[(1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 282) [0x0F, 0x84, 0xD7, 0xFE, 0xFF, 0xFF] 1 (t_b96 π))

theorem instrs_b96_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b96 place_vfscanf) :=
  .cons (instr_b96_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b96 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b96 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 96) (instrs_b96 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe7a4 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b96 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 96 (b96 place_vfscanf) (instrs_b96 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b96_lockstep cm _, fun x hx => hcode x (code_b96 x hx)⟩

noncomputable def instrs_b97 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 97)) (π.pc code 283) [0x80, 0x7A, 0x01, 0x6C] (o_b97_0 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 284) [0x0F, 0x84, 0xD4, 0x00, 0x00, 0x00] 1 (t_b97 π))

theorem instrs_b97_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b97 place_vfscanf) :=
  .cons (instr_b97_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b97 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b97 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 97) (instrs_b97 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe7ad 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b97 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 97 (b97 place_vfscanf) (instrs_b97 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b97_lockstep cm _, fun x hx => hcode x (code_b97 x hx)⟩

noncomputable def instrs_b98 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 98)) (π.pc code 285) [0xC7, 0x44, 0x24, 0x14, 0x01, 0x00, 0x00, 0x00] (o_b98_0 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 286) [0x0F, 0xB6, 0x42, 0x01] 1 (t_b98 π))

theorem instrs_b98_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b98 place_vfscanf) :=
  .cons (instr_b98_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b98 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b98 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 98) (instrs_b98 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe7b7 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b98 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 98 (b98 place_vfscanf) (instrs_b98 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b98_lockstep cm _, fun x hx => hcode x (code_b98 x hx)⟩

noncomputable def instrs_b99 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 99)) (π.pc code 287) [0x89, 0xC2] (o_b99_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 288) [0x83, 0xE2, 0x2F] (o_b99_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 289) [0x80, 0xFA, 0x03] (o_b99_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 290) [0x0F, 0x84, 0xD2, 0x00, 0x00, 0x00] 1 (t_b99 π))))

theorem instrs_b99_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b99 place_vfscanf) :=
  .cons (instr_b99_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b99_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b99_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b99 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b99 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 99) (instrs_b99 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe7c3 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b99 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 99 (b99 place_vfscanf) (instrs_b99 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b99_lockstep cm _, fun x hx => hcode x (code_b99 x hx)⟩

noncomputable def instrs_b100 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 100)) (π.pc code 291) [0x0F, 0xB6, 0xC8] (o_b100_0 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 292) [0x89, 0x4C, 0x24, 0x0C] (o_b100_1 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 293) [0x3C, 0x63] (o_b100_2 π)
    (.last rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 294) [0x0F, 0x84, 0x8E, 0x01, 0x00, 0x00] 1 (t_b100 π))))

theorem instrs_b100_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b100 place_vfscanf) :=
  .cons (instr_b100_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b100_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b100_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b100 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b100 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 100) (instrs_b100 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe7d1 15 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b100 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 100 (b100 place_vfscanf) (instrs_b100 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b100_lockstep cm _, fun x hx => hcode x (code_b100 x hx)⟩

noncomputable def instrs_b101 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 101)) (π.pc code 295) [0x83, 0x7C, 0x24, 0x0C, 0x6E] (o_b101_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 296) [0x0F, 0x84, 0xB3, 0x01, 0x00, 0x00] 1 (t_b101 π))

theorem instrs_b101_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b101 place_vfscanf) :=
  .cons (instr_b101_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b101 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b101 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 101) (instrs_b101 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe7e0 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b101 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 101 (b101 place_vfscanf) (instrs_b101 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b101_lockstep cm _, fun x hx => hcode x (code_b101 x hx)⟩

noncomputable def instrs_b102 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 102)) (π.pc code 297) [0x83, 0x7C, 0x24, 0x0C, 0x5B] (o_b102_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 298) [0x0F, 0x85, 0xCF, 0x00, 0x00, 0x00] 1 (t_b102 π))

theorem instrs_b102_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b102 place_vfscanf) :=
  .cons (instr_b102_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b102 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b102 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 102) (instrs_b102 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe7eb 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b102 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 102 (b102 place_vfscanf) (instrs_b102 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b102_lockstep cm _, fun x hx => hcode x (code_b102 x hx)⟩

noncomputable def instrs_b103 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 103)) (π.pc code 299) [0x49, 0x63, 0xC4] (o_b103_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 300) [0x4C, 0x89, 0xFF] (o_b103_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 301) [0x48, 0x89, 0xC6] (o_b103_2 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 302) [0x48, 0x89, 0x44, 0x24, 0x28] (o_b103_3 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 303) [0xE8, 0x0E, 0xEB, 0xFF, 0xFF] 1 (t_b103 π)))))

theorem instrs_b103_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b103 place_vfscanf) :=
  .cons (instr_b103_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b103_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b103_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b103_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b103 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b103 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 103) (instrs_b103 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe7f6 19 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b103 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 103 (b103 place_vfscanf) (instrs_b103 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b103_lockstep cm _, fun x hx => hcode x (code_b103 x hx)⟩

noncomputable def instrs_b104 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 104)) (π.pc code 304) [0x49, 0x8B, 0x47, 0x08] (o_b104_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 305) [0x49, 0x3B, 0x87, 0xB8, 0x00, 0x00, 0x00] (o_b104_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 306) [0x0F, 0x84, 0xD5, 0x01, 0x00, 0x00] 1 (t_b104 π)))

theorem instrs_b104_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b104 place_vfscanf) :=
  .cons (instr_b104_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b104_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b104 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b104 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 104) (instrs_b104 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe809 17 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b104 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 104 (b104 place_vfscanf) (instrs_b104 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b104_lockstep cm _, fun x hx => hcode x (code_b104 x hx)⟩

noncomputable def instrs_b105 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 105)) (π.pc code 307) [0x48, 0x83, 0xC0, 0x01] (o_b105_0 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 308) [0x49, 0x89, 0x47, 0x08] 1 (t_b105 π))

theorem instrs_b105_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b105 place_vfscanf) :=
  .cons (instr_b105_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b105 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b105 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 105) (instrs_b105 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe81a 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b105 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 105 (b105 place_vfscanf) (instrs_b105 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b105_lockstep cm _, fun x hx => hcode x (code_b105 x hx)⟩

noncomputable def instrs_b106 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 106)) (π.pc code 309) [0x49, 0x83, 0xBF, 0xC0, 0x00, 0x00, 0x00, 0x00] (o_b106_0 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 310) [0x78, 0x05] 1 (t_b106 π))

theorem instrs_b106_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b106 place_vfscanf) :=
  .cons (instr_b106_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b106 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b106 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 106) (instrs_b106 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe822 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b106 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 106 (b106 place_vfscanf) (instrs_b106 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b106_lockstep cm _, fun x hx => hcode x (code_b106 x hx)⟩

noncomputable def instrs_b107 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 107)) (π.pc code 311) [0x49, 0x83, 0x6F, 0x08, 0x01] 1 (t_b107 π)

theorem instrs_b107_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b107 place_vfscanf) :=
  .last (last_b107 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b107 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 107) (instrs_b107 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe82c 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b107 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 107 (b107 place_vfscanf) (instrs_b107 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b107_lockstep cm _, fun x hx => hcode x (code_b107 x hx)⟩

noncomputable def instrs_b108 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 108)) (π.pc code 312) [0x8B, 0x44, 0x24, 0x0C] (o_b108_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 313) [0x83, 0xE8, 0x41] (o_b108_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 314) [0x83, 0xF8, 0x37] (o_b108_2 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 315) [0x0F, 0x87, 0x60, 0x08, 0x00, 0x00] 1 (t_b108 π))))

theorem instrs_b108_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b108 place_vfscanf) :=
  .cons (instr_b108_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b108_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b108_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b108 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b108 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 108) (instrs_b108 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe831 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b108 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 108 (b108 place_vfscanf) (instrs_b108 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b108_lockstep cm _, fun x hx => hcode x (code_b108 x hx)⟩

noncomputable def instrs_b109 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 109)) (π.pc code 316) [0x48, 0x8D, 0x15, 0x00, 0x50, 0x00, 0x00] (o_b109_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 317) [0x48, 0x63, 0x04, 0x82] (o_b109_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 318) [0x48, 0x01, 0xD0] (o_b109_2 π)
    (.last rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 319) [0xFF, 0xE0] 1 (t_b109 π))))

theorem instrs_b109_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b109 place_vfscanf) :=
  .cons (instr_b109_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b109_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b109_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b109 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b109 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 109) (instrs_b109 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe841 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b109 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 109 (b109 place_vfscanf) (instrs_b109 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b109_lockstep cm _, fun x hx => hcode x (code_b109 x hx)⟩

noncomputable def instrs_b110 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 110)) (π.pc code 320) [0xC7, 0x44, 0x24, 0x14, 0x03, 0x00, 0x00, 0x00] (o_b110_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 321) [0x0F, 0xB6, 0x42, 0x01] (o_b110_1 π)
    (.last rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 322) [0xE9, 0x61, 0xFF, 0xFF, 0xFF] 1 (t_b110 π)))

theorem instrs_b110_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b110 place_vfscanf) :=
  .cons (instr_b110_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b110_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b110 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b110 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 110) (instrs_b110 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe851 17 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b110 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 110 (b110 place_vfscanf) (instrs_b110 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b110_lockstep cm _, fun x hx => hcode x (code_b110 x hx)⟩

noncomputable def instrs_b111 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 111)) (π.pc code 323) [0x0F, 0xB6, 0x42, 0x01] (o_b111_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 324) [0xC7, 0x44, 0x24, 0x14, 0xFF, 0xFF, 0xFF, 0xFF] (o_b111_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 325) [0x3C, 0x68] (o_b111_2 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 326) [0x0F, 0x85, 0x4D, 0xFF, 0xFF, 0xFF] 1 (t_b111 π))))

theorem instrs_b111_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b111 place_vfscanf) :=
  .cons (instr_b111_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b111_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b111_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b111 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b111 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 111) (instrs_b111 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe862 20 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b111 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 111 (b111 place_vfscanf) (instrs_b111 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b111_lockstep cm _, fun x hx => hcode x (code_b111 x hx)⟩

noncomputable def instrs_b112 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 112)) (π.pc code 327) [0xC7, 0x44, 0x24, 0x14, 0xFE, 0xFF, 0xFF, 0xFF] (o_b112_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 328) [0x0F, 0xB6, 0x42, 0x02] (o_b112_1 π)
    (.cons rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 329) [0x4C, 0x8D, 0x72, 0x02] (o_b112_2 π)
    (.last rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 330) [0xE9, 0x38, 0xFF, 0xFF, 0xFF] 1 (t_b112 π))))

theorem instrs_b112_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b112 place_vfscanf) :=
  .cons (instr_b112_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b112_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b112_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b112 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b112 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 112) (instrs_b112 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe876 21 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b112 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 112 (b112 place_vfscanf) (instrs_b112 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b112_lockstep cm _, fun x hx => hcode x (code_b112 x hx)⟩

noncomputable def instrs_b113 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 113)) (π.pc code 331) [0xC7, 0x44, 0x24, 0x14, 0x03, 0x00, 0x00, 0x00] (o_b113_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 332) [0x0F, 0xB6, 0x42, 0x02] (o_b113_1 π)
    (.cons rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 333) [0x4C, 0x8D, 0x72, 0x02] (o_b113_2 π)
    (.last rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 334) [0xE9, 0x23, 0xFF, 0xFF, 0xFF] 1 (t_b113 π))))

theorem instrs_b113_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b113 place_vfscanf) :=
  .cons (instr_b113_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b113_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b113_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b113 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b113 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 113) (instrs_b113 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe88b 21 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b113 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 113 (b113 place_vfscanf) (instrs_b113 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b113_lockstep cm _, fun x hx => hcode x (code_b113 x hx)⟩

noncomputable def instrs_b114 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 114)) (π.pc code 335) [0x49, 0x89, 0xD6] 1 (t_b114 π)

theorem instrs_b114_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b114 place_vfscanf) :=
  .last (last_b114 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b114 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 114) (instrs_b114 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe8a0 3 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b114 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 114 (b114 place_vfscanf) (instrs_b114 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b114_lockstep cm _, fun x hx => hcode x (code_b114 x hx)⟩

noncomputable def instrs_b115 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 115)) (π.pc code 336) [0x83, 0xC8, 0x20] (o_b115_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 337) [0x3C, 0x63] (o_b115_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 338) [0x0F, 0x84, 0xB8, 0x00, 0x00, 0x00] 1 (t_b115 π)))

theorem instrs_b115_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b115 place_vfscanf) :=
  .cons (instr_b115_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b115_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b115 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b115 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 115) (instrs_b115 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe8a3 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b115 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 115 (b115 place_vfscanf) (instrs_b115 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b115_lockstep cm _, fun x hx => hcode x (code_b115 x hx)⟩

noncomputable def instrs_b116 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 116)) (π.pc code 339) [0x3C, 0x6E] (o_b116_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 340) [0x0F, 0x84, 0xD1, 0x00, 0x00, 0x00] 1 (t_b116 π))

theorem instrs_b116_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b116 place_vfscanf) :=
  .cons (instr_b116_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b116 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b116 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 116) (instrs_b116 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe8ae 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b116 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 116 (b116 place_vfscanf) (instrs_b116 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b116_lockstep cm _, fun x hx => hcode x (code_b116 x hx)⟩

noncomputable def instrs_b117 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 117)) (π.pc code 341) [0x0F, 0xB6, 0xC0] (o_b117_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 342) [0xC7, 0x44, 0x24, 0x14, 0x01, 0x00, 0x00, 0x00] (o_b117_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 343) [0x89, 0x44, 0x24, 0x0C] 1 (t_b117 π)))

theorem instrs_b117_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b117 place_vfscanf) :=
  .cons (instr_b117_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b117_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b117 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b117 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 117) (instrs_b117 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe8b6 15 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b117 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 117 (b117 place_vfscanf) (instrs_b117 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b117_lockstep cm _, fun x hx => hcode x (code_b117 x hx)⟩

noncomputable def instrs_b118 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 118)) (π.pc code 344) [0x31, 0xF6] (o_b118_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 345) [0x4C, 0x89, 0xFF] (o_b118_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 346) [0xE8, 0x48, 0xEA, 0xFF, 0xFF] 1 (t_b118 π)))

theorem instrs_b118_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b118 place_vfscanf) :=
  .cons (instr_b118_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b118_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b118 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b118 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 118) (instrs_b118 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe8c5 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b118 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 118 (b118 place_vfscanf) (instrs_b118 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b118_lockstep cm _, fun x hx => hcode x (code_b118 x hx)⟩

noncomputable def instrs_b119 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 119)) (π.pc code 347) [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b119_0 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 348) [0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00] 1 (t_b119 π))

theorem instrs_b119_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b119 place_vfscanf) :=
  .cons (instr_b119_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b119 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b119 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 119) (instrs_b119 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe8cf 17 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b119 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 119 (b119 place_vfscanf) (instrs_b119 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b119_lockstep cm _, fun x hx => hcode x (code_b119 x hx)⟩

noncomputable def instrs_b120 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 120)) (π.pc code 349) [0x49, 0x8B, 0x47, 0x08] (o_b120_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 350) [0x49, 0x3B, 0x87, 0xB8, 0x00, 0x00, 0x00] (o_b120_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 351) [0x0F, 0x84, 0xF1, 0x00, 0x00, 0x00] 1 (t_b120 π)))

theorem instrs_b120_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b120 place_vfscanf) :=
  .cons (instr_b120_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b120_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b120 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b120 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 120) (instrs_b120 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe8e0 17 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b120 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 120 (b120 place_vfscanf) (instrs_b120 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b120_lockstep cm _, fun x hx => hcode x (code_b120 x hx)⟩

noncomputable def instrs_b121 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 121)) (π.pc code 352) [0x48, 0x8D, 0x50, 0x01] (o_b121_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 353) [0x49, 0x89, 0x57, 0x08] (o_b121_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 354) [0x0F, 0xB6, 0x00] 1 (t_b121 π)))

theorem instrs_b121_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b121 place_vfscanf) :=
  .cons (instr_b121_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b121_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b121 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b121 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 121) (instrs_b121 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe8f1 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b121 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 121 (b121 place_vfscanf) (instrs_b121 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b121_lockstep cm _, fun x hx => hcode x (code_b121 x hx)⟩

noncomputable def instrs_b122 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 122)) (π.pc code 355) [0x8D, 0x50, 0xF7] (o_b122_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 356) [0x83, 0xFA, 0x04] (o_b122_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 357) [0x76, 0xDC] 1 (t_b122 π)))

theorem instrs_b122_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b122 place_vfscanf) :=
  .cons (instr_b122_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b122_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b122 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b122 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 122) (instrs_b122 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe8fc 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b122 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 122 (b122 place_vfscanf) (instrs_b122 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b122_lockstep cm _, fun x hx => hcode x (code_b122 x hx)⟩

noncomputable def instrs_b123 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 123)) (π.pc code 358) [0x83, 0xF8, 0x20] (o_b123_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 359) [0x74, 0xD7] 1 (t_b123 π))

theorem instrs_b123_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b123 place_vfscanf) :=
  .cons (instr_b123_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b123 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b123 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 123) (instrs_b123 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe904 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b123 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 123 (b123 place_vfscanf) (instrs_b123 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b123_lockstep cm _, fun x hx => hcode x (code_b123 x hx)⟩

noncomputable def instrs_b124 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 124)) (π.pc code 360) [0x49, 0x83, 0xBF, 0xC0, 0x00, 0x00, 0x00, 0x00] (o_b124_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 361) [0x49, 0x8B, 0x47, 0x08] (o_b124_1 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 362) [0x78, 0x08] 1 (t_b124 π)))

theorem instrs_b124_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b124 place_vfscanf) :=
  .cons (instr_b124_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b124_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b124 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b124 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 124) (instrs_b124 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe909 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b124 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 124 (b124 place_vfscanf) (instrs_b124 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b124_lockstep cm _, fun x hx => hcode x (code_b124 x hx)⟩

noncomputable def instrs_b125 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 125)) (π.pc code 363) [0x48, 0x83, 0xE8, 0x01] (o_b125_0 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 364) [0x49, 0x89, 0x47, 0x08] 1 (t_b125 π))

theorem instrs_b125_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b125 place_vfscanf) :=
  .cons (instr_b125_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b125 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b125 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 125) (instrs_b125 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe917 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b125 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 125 (b125 place_vfscanf) (instrs_b125 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b125_lockstep cm _, fun x hx => hcode x (code_b125 x hx)⟩

noncomputable def instrs_b126 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 126)) (π.pc code 365) [0x49, 0x2B, 0x47, 0x58] (o_b126_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 366) [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00] (o_b126_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 367) [0x49, 0x01, 0xC5] (o_b126_2 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 368) [0xE9, 0xC4, 0xFE, 0xFF, 0xFF] 1 (t_b126 π))))

theorem instrs_b126_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b126 place_vfscanf) :=
  .cons (instr_b126_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b126_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b126_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b126 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b126 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 126) (instrs_b126 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe91f 19 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b126 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 126 (b126 place_vfscanf) (instrs_b126 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b126_lockstep cm _, fun x hx => hcode x (code_b126 x hx)⟩

noncomputable def instrs_b127 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 127)) (π.pc code 369) [0x48, 0x83, 0x3C, 0x24, 0x00] (o_b127_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 370) [0x49, 0x89, 0xD6] (o_b127_1 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 57), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 371) [0x0F, 0x84, 0xC9, 0xFB, 0xFF, 0xFF] 1 (t_b127 π)))

theorem instrs_b127_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b127 place_vfscanf) :=
  .cons (instr_b127_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b127_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b127 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b127 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 127) (instrs_b127 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe932 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b127 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 127 (b127 place_vfscanf) (instrs_b127 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b127_lockstep cm _, fun x hx => hcode x (code_b127 x hx)⟩

noncomputable def instrs_b128 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 128)) (π.pc code 372) [0x48, 0x8B, 0x04, 0x24] (o_b128_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 373) [0x44, 0x89, 0x28] (o_b128_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 374) [0xE9, 0xBD, 0xFB, 0xFF, 0xFF] 1 (t_b128 π)))

theorem instrs_b128_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b128 place_vfscanf) :=
  .cons (instr_b128_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b128_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b128 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b128 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 128) (instrs_b128 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe940 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b128 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 128 (b128 place_vfscanf) (instrs_b128 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b128_lockstep cm _, fun x hx => hcode x (code_b128 x hx)⟩

noncomputable def instrs_b129 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 129)) (π.pc code 375) [0xC7, 0x44, 0x24, 0x14, 0x01, 0x00, 0x00, 0x00] (o_b129_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 376) [0x49, 0x89, 0xD6] (o_b129_1 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 56), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 377) [0xEB, 0x15] 1 (t_b129 π)))

theorem instrs_b129_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b129 place_vfscanf) :=
  .cons (instr_b129_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b129_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b129 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b129 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 129) (instrs_b129 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe94c 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b129 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 129 (b129 place_vfscanf) (instrs_b129 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b129_lockstep cm _, fun x hx => hcode x (code_b129 x hx)⟩

noncomputable def instrs_b130 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 130)) (π.pc code 378) [0xC7, 0x44, 0x24, 0x14, 0x00, 0x00, 0x00, 0x00] (o_b130_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 379) [0x49, 0x89, 0xD6] (o_b130_1 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 56), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 380) [0xEB, 0x08] 1 (t_b130 π)))

theorem instrs_b130_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b130 place_vfscanf) :=
  .cons (instr_b130_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b130_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b130 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b130 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 130) (instrs_b130 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe959 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b130 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 130 (b130 place_vfscanf) (instrs_b130 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b130_lockstep cm _, fun x hx => hcode x (code_b130 x hx)⟩

noncomputable def instrs_b131 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 131)) (π.pc code 381) [0xC7, 0x44, 0x24, 0x14, 0x01, 0x00, 0x00, 0x00] 1 (t_b131 π)

theorem instrs_b131_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b131 place_vfscanf) :=
  .last (last_b131 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b131 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 131) (instrs_b131 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe966 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b131 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 131 (b131 place_vfscanf) (instrs_b131 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b131_lockstep cm _, fun x hx => hcode x (code_b131 x hx)⟩

noncomputable def instrs_b132 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 132)) (π.pc code 382) [0x45, 0x85, 0xE4] (o_b132_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 383) [0xB8, 0x01, 0x00, 0x00, 0x00] (o_b132_1 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 384) [0xC7, 0x44, 0x24, 0x0C, 0x63, 0x00, 0x00, 0x00] (o_b132_2 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 385) [0x44, 0x0F, 0x4E, 0xE0] (o_b132_3 π)
    (.last rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 62), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 386) [0xE9, 0x6F, 0xFE, 0xFF, 0xFF] 1 (t_b132 π)))))

theorem instrs_b132_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b132 place_vfscanf) :=
  .cons (instr_b132_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b132_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b132_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b132_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b132 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b132 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 132) (instrs_b132 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe96e 25 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b132 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 132 (b132 place_vfscanf) (instrs_b132 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b132_lockstep cm _, fun x hx => hcode x (code_b132 x hx)⟩

noncomputable def instrs_b133 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 133)) (π.pc code 387) [0x48, 0x83, 0x3C, 0x24, 0x00] (o_b133_0 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 388) [0x0F, 0x84, 0x77, 0xFB, 0xFF, 0xFF] 1 (t_b133 π))

theorem instrs_b133_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b133 place_vfscanf) :=
  .cons (instr_b133_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b133 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b133 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 133) (instrs_b133 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe987 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b133 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 133 (b133 place_vfscanf) (instrs_b133 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b133_lockstep cm _, fun x hx => hcode x (code_b133 x hx)⟩

noncomputable def instrs_b134 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 134)) (π.pc code 389) [0x48, 0x8B, 0x04, 0x24] (o_b134_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 390) [0x4C, 0x89, 0x28] (o_b134_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 391) [0xE9, 0x6B, 0xFB, 0xFF, 0xFF] 1 (t_b134 π)))

theorem instrs_b134_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b134 place_vfscanf) :=
  .cons (instr_b134_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b134_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b134 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b134 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 134) (instrs_b134 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe992 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b134 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 134 (b134 place_vfscanf) (instrs_b134 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b134_lockstep cm _, fun x hx => hcode x (code_b134 x hx)⟩

noncomputable def instrs_b135 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 135)) (π.pc code 392) [0x48, 0x83, 0x3C, 0x24, 0x00] (o_b135_0 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 393) [0x0F, 0x84, 0x60, 0xFB, 0xFF, 0xFF] 1 (t_b135 π))

theorem instrs_b135_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b135 place_vfscanf) :=
  .cons (instr_b135_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b135 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b135 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 135) (instrs_b135 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe99e 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b135 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 135 (b135 place_vfscanf) (instrs_b135 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b135_lockstep cm _, fun x hx => hcode x (code_b135 x hx)⟩

noncomputable def instrs_b136 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 136)) (π.pc code 394) [0x8B, 0x44, 0x24, 0x14] (o_b136_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 395) [0x83, 0xC0, 0x02] (o_b136_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 396) [0x83, 0xF8, 0x05] (o_b136_2 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 397) [0x0F, 0x87, 0x50, 0xFB, 0xFF, 0xFF] 1 (t_b136 π))))

theorem instrs_b136_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b136 place_vfscanf) :=
  .cons (instr_b136_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b136_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b136_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b136 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b136 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 136) (instrs_b136 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe9a9 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b136 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 136 (b136 place_vfscanf) (instrs_b136 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b136_lockstep cm _, fun x hx => hcode x (code_b136 x hx)⟩

noncomputable def instrs_b137 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 137)) (π.pc code 398) [0x48, 0x8D, 0x15, 0x68, 0x4F, 0x00, 0x00] (o_b137_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 399) [0x48, 0x63, 0x04, 0x82] (o_b137_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 400) [0x48, 0x01, 0xD0] (o_b137_2 π)
    (.last rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 401) [0xFF, 0xE0] 1 (t_b137 π))))

theorem instrs_b137_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b137 place_vfscanf) :=
  .cons (instr_b137_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b137_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b137_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b137 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b137 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 137) (instrs_b137 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe9b9 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b137 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 137 (b137 place_vfscanf) (instrs_b137 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b137_lockstep cm _, fun x hx => hcode x (code_b137 x hx)⟩

noncomputable def instrs_b138 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 138)) (π.pc code 402) [0x48, 0x8B, 0x04, 0x24] (o_b138_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 403) [0x44, 0x88, 0x28] (o_b138_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 404) [0xE9, 0x34, 0xFB, 0xFF, 0xFF] 1 (t_b138 π)))

theorem instrs_b138_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b138 place_vfscanf) :=
  .cons (instr_b138_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b138_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b138 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b138 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 138) (instrs_b138 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe9c9 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b138 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 138 (b138 place_vfscanf) (instrs_b138 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b138_lockstep cm _, fun x hx => hcode x (code_b138 x hx)⟩

noncomputable def instrs_b139 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 139)) (π.pc code 405) [0x48, 0x8B, 0x04, 0x24] (o_b139_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 406) [0x66, 0x44, 0x89, 0x28] (o_b139_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 407) [0xE9, 0x27, 0xFB, 0xFF, 0xFF] 1 (t_b139 π)))

theorem instrs_b139_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b139 place_vfscanf) :=
  .cons (instr_b139_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b139_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b139 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b139 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 139) (instrs_b139 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe9d5 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b139 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 139 (b139 place_vfscanf) (instrs_b139 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b139_lockstep cm _, fun x hx => hcode x (code_b139 x hx)⟩

noncomputable def instrs_b140 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 140)) (π.pc code 408) [0x4C, 0x89, 0xFF] (o_b140_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 409) [0xE8, 0x67, 0xE9, 0xFF, 0xFF] 1 (t_b140 π))

theorem instrs_b140_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b140 place_vfscanf) :=
  .cons (instr_b140_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b140 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b140 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 140) (instrs_b140 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe9e2 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b140 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 140 (b140 place_vfscanf) (instrs_b140 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b140_lockstep cm _, fun x hx => hcode x (code_b140 x hx)⟩

noncomputable def instrs_b141 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 141)) (π.pc code 410) [0xE9, 0x0D, 0xFF, 0xFF, 0xFF] 1 (t_b141 π)

theorem instrs_b141_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b141 place_vfscanf) :=
  .last (last_b141 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b141 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 141) (instrs_b141 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe9ea 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b141 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 141 (b141 place_vfscanf) (instrs_b141 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b141_lockstep cm _, fun x hx => hcode x (code_b141 x hx)⟩

noncomputable def instrs_b142 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 142)) (π.pc code 411) [0x4C, 0x89, 0xFF] (o_b142_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 412) [0xE8, 0x5A, 0xE9, 0xFF, 0xFF] 1 (t_b142 π))

theorem instrs_b142_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b142 place_vfscanf) :=
  .cons (instr_b142_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b142 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b142 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 142) (instrs_b142 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe9ef 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b142 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 142 (b142 place_vfscanf) (instrs_b142 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b142_lockstep cm _, fun x hx => hcode x (code_b142 x hx)⟩

noncomputable def instrs_b143 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 143)) (π.pc code 413) [0x85, 0xC0] (o_b143_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 414) [0x0F, 0x89, 0x23, 0xFE, 0xFF, 0xFF] 1 (t_b143 π))

theorem instrs_b143_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b143 place_vfscanf) :=
  .cons (instr_b143_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b143 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b143 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 143) (instrs_b143 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe9f7 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b143 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 143 (b143 place_vfscanf) (instrs_b143 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b143_lockstep cm _, fun x hx => hcode x (code_b143 x hx)⟩

noncomputable def instrs_b144 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 144)) (π.pc code 415) [0xE9, 0x80, 0xFC, 0xFF, 0xFF] 1 (t_b144 π)

theorem instrs_b144_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b144 place_vfscanf) :=
  .last (last_b144 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b144 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 144) (instrs_b144 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xe9ff 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b144 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 144 (b144 place_vfscanf) (instrs_b144 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b144_lockstep cm _, fun x hx => hcode x (code_b144 x hx)⟩

noncomputable def instrs_b145 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 145)) (π.pc code 416) [0x8B, 0x44, 0x24, 0x0C] (o_b145_0 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 417) [0x83, 0xE0, 0xEF] (o_b145_1 π)
    (.cons rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 418) [0x83, 0xF8, 0x63] (o_b145_2 π)
    (.last rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 419) [0x75, 0x73] 1 (t_b145 π))))

theorem instrs_b145_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b145 place_vfscanf) :=
  .cons (instr_b145_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b145_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b145_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b145 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b145 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 145) (instrs_b145 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xea04 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b145 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 145 (b145 place_vfscanf) (instrs_b145 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b145_lockstep cm _, fun x hx => hcode x (code_b145 x hx)⟩

noncomputable def instrs_b146 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 146)) (π.pc code 420) [0x48, 0x8D, 0x7C, 0x24, 0x50] (o_b146_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 421) [0xBA, 0x01, 0x01, 0x00, 0x00] (o_b146_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 422) [0xBE, 0xFF, 0xFF, 0xFF, 0xFF] (o_b146_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 423) [0xE8, 0xA8, 0xCA, 0xFF, 0xFF] 1 (t_b146 π))))

theorem instrs_b146_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b146 place_vfscanf) :=
  .cons (instr_b146_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b146_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b146_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b146 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b146 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 146) (instrs_b146 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xea10 20 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b146 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 146 (b146 place_vfscanf) (instrs_b146 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b146_lockstep cm _, fun x hx => hcode x (code_b146 x hx)⟩

noncomputable def instrs_b147 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 147)) (π.pc code 424) [0x83, 0x7C, 0x24, 0x0C, 0x73] (o_b147_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 425) [0xC6, 0x44, 0x24, 0x50, 0x00] (o_b147_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 426) [0x74, 0x36] 1 (t_b147 π)))

theorem instrs_b147_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b147 place_vfscanf) :=
  .cons (instr_b147_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b147_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b147 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b147 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 147) (instrs_b147 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xea24 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b147 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 147 (b147 place_vfscanf) (instrs_b147 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b147_lockstep cm _, fun x hx => hcode x (code_b147 x hx)⟩

noncomputable def instrs_b148 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 148)) (π.pc code 427) [0x41, 0x8D, 0x44, 0x24, 0x01] (o_b148_0 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 428) [0x48, 0x89, 0x44, 0x24, 0x30] 1 (t_b148 π))

theorem instrs_b148_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b148 place_vfscanf) :=
  .cons (instr_b148_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b148 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b148 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 148) (instrs_b148 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xea30 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b148 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 148 (b148 place_vfscanf) (instrs_b148 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b148_lockstep cm _, fun x hx => hcode x (code_b148 x hx)⟩

noncomputable def instrs_b149 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 149)) (π.pc code 429) [0x83, 0x7C, 0x24, 0x14, 0x01] (o_b149_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 430) [0x0F, 0x84, 0x3C, 0x01, 0x00, 0x00] 1 (t_b149 π))

theorem instrs_b149_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b149 place_vfscanf) :=
  .cons (instr_b149_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b149 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b149 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 149) (instrs_b149 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xea3a 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b149 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 149 (b149 place_vfscanf) (instrs_b149 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b149_lockstep cm _, fun x hx => hcode x (code_b149 x hx)⟩

noncomputable def instrs_b150 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 150)) (π.pc code 431) [0x44, 0x8B, 0x44, 0x24, 0x10] (o_b150_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 432) [0x45, 0x85, 0xC0] (o_b150_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 433) [0x0F, 0x85, 0xA3, 0x02, 0x00, 0x00] 1 (t_b150 π)))

theorem instrs_b150_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b150 place_vfscanf) :=
  .cons (instr_b150_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b150_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b150 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b150 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 150) (instrs_b150 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xea45 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b150 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 150 (b150 place_vfscanf) (instrs_b150 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b150_lockstep cm _, fun x hx => hcode x (code_b150 x hx)⟩

noncomputable def instrs_b151 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 151)) (π.pc code 434) [0x45, 0x31, 0xD2] (o_b151_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 435) [0x48, 0x83, 0x3C, 0x24, 0x00] (o_b151_1 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 436) [0x0F, 0x85, 0x67, 0x03, 0x00, 0x00] 1 (t_b151 π)))

theorem instrs_b151_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b151 place_vfscanf) :=
  .cons (instr_b151_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b151_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b151 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b151 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 151) (instrs_b151 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xea53 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b151 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 151 (b151 place_vfscanf) (instrs_b151 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b151_lockstep cm _, fun x hx => hcode x (code_b151 x hx)⟩

noncomputable def instrs_b152 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 152)) (π.pc code 437) [0xE9, 0x2F, 0x04, 0x00, 0x00] 1 (t_b152 π)

theorem instrs_b152_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b152 place_vfscanf) :=
  .last (last_b152 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b152 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 152) (instrs_b152 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xea61 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b152 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 152 (b152 place_vfscanf) (instrs_b152 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b152_lockstep cm _, fun x hx => hcode x (code_b152 x hx)⟩

noncomputable def instrs_b153 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 153)) (π.pc code 438) [0xC7, 0x44, 0x24, 0x5A, 0x00, 0x00, 0x00, 0x00] (o_b153_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 439) [0xC6, 0x44, 0x24, 0x5E, 0x00] (o_b153_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 440) [0xC6, 0x44, 0x24, 0x71, 0x00] (o_b153_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 441) [0x48, 0xC7, 0x44, 0x24, 0x30, 0x1F, 0x00, 0x00, 0x00] (o_b153_3 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 442) [0xEB, 0xB7] 1 (t_b153 π)))))

theorem instrs_b153_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b153 place_vfscanf) :=
  .cons (instr_b153_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b153_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b153_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b153_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b153 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b153 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 153) (instrs_b153 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xea66 29 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b153 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 153 (b153 place_vfscanf) (instrs_b153 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b153_lockstep cm _, fun x hx => hcode x (code_b153 x hx)⟩

noncomputable def instrs_b154 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 154)) (π.pc code 443) [0x41, 0x80, 0x7E, 0x01, 0x5E] (o_b154_0 π)
    (.last rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 444) [0x74, 0x38] 1 (t_b154 π))

theorem instrs_b154_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b154 place_vfscanf) :=
  .cons (instr_b154_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b154 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b154 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 154) (instrs_b154 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xea83 7 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b154 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 154 (b154 place_vfscanf) (instrs_b154 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b154_lockstep cm _, fun x hx => hcode x (code_b154 x hx)⟩

noncomputable def instrs_b155 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 155)) (π.pc code 445) [0x49, 0x83, 0xC6, 0x01] (o_b155_0 π)
    (.last rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 446) [0x31, 0xF6] 1 (t_b155 π))

theorem instrs_b155_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b155 place_vfscanf) :=
  .cons (instr_b155_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b155 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b155 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 155) (instrs_b155 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xea8a 6 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b155 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 155 (b155 place_vfscanf) (instrs_b155 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b155_lockstep cm _, fun x hx => hcode x (code_b155 x hx)⟩

noncomputable def instrs_b156 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 156)) (π.pc code 447) [0xBA, 0x01, 0x01, 0x00, 0x00] (o_b156_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 448) [0x48, 0x8D, 0x7C, 0x24, 0x50] (o_b156_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 449) [0x89, 0x74, 0x24, 0x30] (o_b156_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 450) [0xE8, 0x29, 0xCA, 0xFF, 0xFF] 1 (t_b156 π))))

theorem instrs_b156_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b156 place_vfscanf) :=
  .cons (instr_b156_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b156_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b156_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b156 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b156 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 156) (instrs_b156 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xea90 19 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b156 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 156 (b156 place_vfscanf) (instrs_b156 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b156_lockstep cm _, fun x hx => hcode x (code_b156 x hx)⟩

noncomputable def instrs_b157 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 157)) (π.pc code 451) [0x41, 0x0F, 0xB6, 0x16] (o_b157_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 452) [0xC6, 0x44, 0x24, 0x50, 0x00] (o_b157_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 453) [0x8B, 0x74, 0x24, 0x30] (o_b157_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 454) [0x80, 0xFA, 0x2D] (o_b157_3 π)
    (.last rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 455) [0x74, 0x18] 1 (t_b157 π)))))

theorem instrs_b157_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b157 place_vfscanf) :=
  .cons (instr_b157_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b157_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b157_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b157_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b157 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b157 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 157) (instrs_b157 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeaa3 18 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b157 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 157 (b157 place_vfscanf) (instrs_b157 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b157_lockstep cm _, fun x hx => hcode x (code_b157 x hx)⟩

noncomputable def instrs_b158 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 158)) (π.pc code 456) [0x80, 0xFA, 0x5D] (o_b158_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 457) [0x74, 0x27] 1 (t_b158 π))

theorem instrs_b158_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b158 place_vfscanf) :=
  .cons (instr_b158_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b158 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b158 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 158) (instrs_b158 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeab5 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b158 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 158 (b158 place_vfscanf) (instrs_b158 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b158_lockstep cm _, fun x hx => hcode x (code_b158 x hx)⟩

noncomputable def instrs_b159 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 159)) (π.pc code 458) [0x83, 0xF6, 0x01] (o_b159_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 459) [0xE9, 0x93, 0x00, 0x00, 0x00] 1 (t_b159 π))

theorem instrs_b159_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b159 place_vfscanf) :=
  .cons (instr_b159_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b159 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b159 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 159) (instrs_b159 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeaba 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b159 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 159 (b159 place_vfscanf) (instrs_b159 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b159_lockstep cm _, fun x hx => hcode x (code_b159 x hx)⟩

noncomputable def instrs_b160 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 160)) (π.pc code 460) [0x49, 0x83, 0xC6, 0x02] (o_b160_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 461) [0xBE, 0x01, 0x00, 0x00, 0x00] (o_b160_1 π)
    (.last rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 462) [0xEB, 0xC3] 1 (t_b160 π)))

theorem instrs_b160_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b160 place_vfscanf) :=
  .cons (instr_b160_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b160_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b160 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b160 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 160) (instrs_b160 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeac2 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b160 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 160 (b160 place_vfscanf) (instrs_b160 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b160_lockstep cm _, fun x hx => hcode x (code_b160 x hx)⟩

noncomputable def instrs_b161 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 161)) (π.pc code 463) [0x89, 0xF0] (o_b161_0 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 464) [0x41, 0x0F, 0xB6, 0x56, 0x01] (o_b161_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 465) [0x49, 0x83, 0xC6, 0x01] (o_b161_2 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 466) [0x83, 0xF0, 0x01] (o_b161_3 π)
    (.cons rmap%[(0, 61), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 467) [0x88, 0x44, 0x24, 0x7E] (o_b161_4 π)
    (.last rmap%[(0, 61), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 468) [0xEB, 0xD9] 1 (t_b161 π))))))

theorem instrs_b161_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b161 place_vfscanf) :=
  .cons (instr_b161_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b161_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b161_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b161_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b161_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b161 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b161 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 161) (instrs_b161 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeacd 20 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b161 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 161 (b161 place_vfscanf) (instrs_b161 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b161_lockstep cm _, fun x hx => hcode x (code_b161 x hx)⟩

noncomputable def instrs_b162 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 162)) (π.pc code 469) [0x89, 0xF0] (o_b162_0 π)
    (.cons rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 470) [0x41, 0x0F, 0xB6, 0x56, 0x01] (o_b162_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 471) [0x49, 0x83, 0xC6, 0x01] (o_b162_2 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 472) [0x83, 0xF0, 0x01] (o_b162_3 π)
    (.cons rmap%[(0, 61), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 473) [0x88, 0x84, 0x24, 0xAE, 0x00, 0x00, 0x00] (o_b162_4 π)
    (.last rmap%[(0, 61), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 474) [0xEB, 0xC2] 1 (t_b162 π))))))

theorem instrs_b162_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b162 place_vfscanf) :=
  .cons (instr_b162_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b162_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b162_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b162_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b162_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b162 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b162 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 162) (instrs_b162 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeae1 23 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b162 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 162 (b162 place_vfscanf) (instrs_b162 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b162_lockstep cm _, fun x hx => hcode x (code_b162 x hx)⟩

noncomputable def instrs_b163 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 163)) (π.pc code 475) [0x84, 0xC9] (o_b163_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 476) [0x74, 0x05] 1 (t_b163 π))

theorem instrs_b163_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b163 place_vfscanf) :=
  .cons (instr_b163_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b163 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b163 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 163) (instrs_b163 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeaf8 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b163 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 163 (b163 place_vfscanf) (instrs_b163 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b163_lockstep cm _, fun x hx => hcode x (code_b163 x hx)⟩

noncomputable def instrs_b164 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 164)) (π.pc code 477) [0x80, 0xF9, 0x5D] (o_b164_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 478) [0x75, 0x20] 1 (t_b164 π))

theorem instrs_b164_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b164 place_vfscanf) :=
  .cons (instr_b164_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b164 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b164 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 164) (instrs_b164 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeafc 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b164 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 164 (b164 place_vfscanf) (instrs_b164 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b164_lockstep cm _, fun x hx => hcode x (code_b164 x hx)⟩

noncomputable def instrs_b165 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 165)) (π.pc code 479) [0x40, 0x88, 0x74, 0x24, 0x7E] (o_b165_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 480) [0x80, 0xF9, 0x5D] (o_b165_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 481) [0x0F, 0x85, 0x75, 0xFB, 0xFF, 0xFF] 1 (t_b165 π)))

theorem instrs_b165_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b165 place_vfscanf) :=
  .cons (instr_b165_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b165_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b165 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b165 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 165) (instrs_b165 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeb01 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b165 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 165 (b165 place_vfscanf) (instrs_b165 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b165_lockstep cm _, fun x hx => hcode x (code_b165 x hx)⟩

noncomputable def instrs_b166 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 166)) (π.pc code 482) [0x48, 0xC7, 0x44, 0x24, 0x30, 0x1F, 0x00, 0x00, 0x00] (o_b166_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 483) [0x49, 0x83, 0xC6, 0x01] (o_b166_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 56), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 484) [0xE9, 0x19, 0xFF, 0xFF, 0xFF] 1 (t_b166 π)))

theorem instrs_b166_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b166 place_vfscanf) :=
  .cons (instr_b166_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b166_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b166 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b166 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 166) (instrs_b166 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeb0f 18 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b166 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 166 (b166 place_vfscanf) (instrs_b166 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b166_lockstep cm _, fun x hx => hcode x (code_b166 x hx)⟩

noncomputable def instrs_b167 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 167)) (π.pc code 485) [0x41, 0x0F, 0xB6, 0x56, 0xFF] (o_b167_0 π)
    (.cons rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 486) [0x0F, 0xB6, 0xC1] (o_b167_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 487) [0x48, 0x8D, 0x4C, 0x24, 0x51] (o_b167_2 π)
    (.last rmap%[(0, 57), (1, 59), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 488) [0x66, 0x90] 1 (t_b167 π))))

theorem instrs_b167_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b167 place_vfscanf) :=
  .cons (instr_b167_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b167_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b167_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b167 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b167 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 167) (instrs_b167 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeb21 15 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b167 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 167 (b167 place_vfscanf) (instrs_b167 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b167_lockstep cm _, fun x hx => hcode x (code_b167 x hx)⟩

noncomputable def instrs_b168 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 168)) (π.pc code 489) [0x39, 0xD0] (o_b168_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 490) [0x7E, 0x0A] 1 (t_b168 π))

theorem instrs_b168_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b168 place_vfscanf) :=
  .cons (instr_b168_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b168 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b168 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 168) (instrs_b168 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeb30 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b168 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 168 (b168 place_vfscanf) (instrs_b168 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b168_lockstep cm _, fun x hx => hcode x (code_b168 x hx)⟩

noncomputable def instrs_b169 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 169)) (π.pc code 491) [0x40, 0x88, 0x34, 0x11] (o_b169_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 492) [0x48, 0x83, 0xC2, 0x01] (o_b169_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 56), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 493) [0xEB, 0xF2] 1 (t_b169 π)))

theorem instrs_b169_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b169 place_vfscanf) :=
  .cons (instr_b169_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b169_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b169 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b169 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 169) (instrs_b169 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeb34 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b169 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 169 (b169 place_vfscanf) (instrs_b169 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b169_lockstep cm _, fun x hx => hcode x (code_b169 x hx)⟩

noncomputable def instrs_b170 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 170)) (π.pc code 494) [0x41, 0x0F, 0xB6, 0x56, 0x02] (o_b170_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 495) [0x49, 0x83, 0xC6, 0x01] 1 (t_b170 π))

theorem instrs_b170_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b170 place_vfscanf) :=
  .cons (instr_b170_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b170 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b170 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 170) (instrs_b170 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeb3e 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b170 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 170 (b170 place_vfscanf) (instrs_b170 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b170_lockstep cm _, fun x hx => hcode x (code_b170 x hx)⟩

noncomputable def instrs_b171 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 171)) (π.pc code 496) [0x83, 0xC0, 0x01] (o_b171_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 497) [0x49, 0x83, 0xC6, 0x01] (o_b171_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 498) [0x48, 0x98] (o_b171_2 π)
    (.last rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 499) [0x40, 0x88, 0x74, 0x04, 0x50] 1 (t_b171 π))))

theorem instrs_b171_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b171 place_vfscanf) :=
  .cons (instr_b171_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b171_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b171_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b171 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b171 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 171) (instrs_b171 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeb47 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b171 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 171 (b171 place_vfscanf) (instrs_b171 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b171_lockstep cm _, fun x hx => hcode x (code_b171 x hx)⟩

noncomputable def instrs_b172 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 172)) (π.pc code 500) [0x80, 0xFA, 0x5D] (o_b172_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 501) [0x74, 0x19] 1 (t_b172 π))

theorem instrs_b172_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b172 place_vfscanf) :=
  .cons (instr_b172_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b172 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b172 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 172) (instrs_b172 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeb55 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b172 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 172 (b172 place_vfscanf) (instrs_b172 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b172_lockstep cm _, fun x hx => hcode x (code_b172 x hx)⟩

noncomputable def instrs_b173 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 173)) (π.pc code 502) [0x84, 0xD2] (o_b173_0 π)
    (.last rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 503) [0x0F, 0x84, 0x22, 0xFB, 0xFF, 0xFF] 1 (t_b173 π))

theorem instrs_b173_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b173 place_vfscanf) :=
  .cons (instr_b173_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b173 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b173 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 173) (instrs_b173 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeb5a 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b173 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 173 (b173 place_vfscanf) (instrs_b173 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b173_lockstep cm _, fun x hx => hcode x (code_b173 x hx)⟩

noncomputable def instrs_b174 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 174)) (π.pc code 504) [0x41, 0x0F, 0xB6, 0x4E, 0x01] (o_b174_0 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 505) [0x80, 0xFA, 0x2D] (o_b174_1 π)
    (.last rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 506) [0x74, 0x8C] 1 (t_b174 π)))

theorem instrs_b174_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b174 place_vfscanf) :=
  .cons (instr_b174_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b174_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b174 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b174 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 174) (instrs_b174 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeb62 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b174 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 174 (b174 place_vfscanf) (instrs_b174 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b174_lockstep cm _, fun x hx => hcode x (code_b174 x hx)⟩

noncomputable def instrs_b175 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 175)) (π.pc code 507) [0x0F, 0xB6, 0xC2] (o_b175_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 508) [0x89, 0xCA] (o_b175_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 509) [0xEB, 0xD4] 1 (t_b175 π)))

theorem instrs_b175_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b175 place_vfscanf) :=
  .cons (instr_b175_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b175_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b175 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b175 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 175) (instrs_b175 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeb6c 7 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b175 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 175 (b175 place_vfscanf) (instrs_b175 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b175_lockstep cm _, fun x hx => hcode x (code_b175 x hx)⟩

noncomputable def instrs_b176 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 176)) (π.pc code 510) [0x48, 0xC7, 0x44, 0x24, 0x30, 0x1F, 0x00, 0x00, 0x00] (o_b176_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 511) [0xE9, 0xB9, 0xFE, 0xFF, 0xFF] 1 (t_b176 π))

theorem instrs_b176_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b176 place_vfscanf) :=
  .cons (instr_b176_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b176 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b176 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 176) (instrs_b176 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeb73 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b176 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 176 (b176 place_vfscanf) (instrs_b176 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b176_lockstep cm _, fun x hx => hcode x (code_b176 x hx)⟩

noncomputable def instrs_b177 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 177)) (π.pc code 512) [0x48, 0x8B, 0x04, 0x24] (o_b177_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 513) [0x44, 0x8B, 0x64, 0x24, 0x10] (o_b177_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 514) [0x48, 0x89, 0x44, 0x24, 0x20] (o_b177_2 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 515) [0x45, 0x85, 0xE4] (o_b177_3 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 516) [0x0F, 0x85, 0xE3, 0x00, 0x00, 0x00] 1 (t_b177 π)))))

theorem instrs_b177_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b177 place_vfscanf) :=
  .cons (instr_b177_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b177_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b177_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b177_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b177 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b177 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 177) (instrs_b177 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeb81 23 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b177 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 177 (b177 place_vfscanf) (instrs_b177 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b177_lockstep cm _, fun x hx => hcode x (code_b177 x hx)⟩

noncomputable def instrs_b178 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 178)) (π.pc code 517) [0x48, 0x8D, 0x44, 0x24, 0x43] (o_b178_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 518) [0x45, 0x31, 0xD2] (o_b178_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 57), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 519) [0x4C, 0x8D, 0x64, 0x24, 0x48] (o_b178_2 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 57), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 520) [0x48, 0xC7, 0x44, 0x24, 0x48, 0x00, 0x00, 0x00, 0x00] (o_b178_3 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 57), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 521) [0x48, 0x89, 0x44, 0x24, 0x38] 1 (t_b178 π)))))

theorem instrs_b178_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b178 place_vfscanf) :=
  .cons (instr_b178_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b178_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b178_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b178_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b178 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b178 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 178) (instrs_b178 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeb98 27 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b178 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 178 (b178 place_vfscanf) (instrs_b178 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b178_lockstep cm _, fun x hx => hcode x (code_b178 x hx)⟩

noncomputable def instrs_b179 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 179)) (π.pc code 522) [0x49, 0x8B, 0x47, 0x08] (o_b179_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 523) [0x49, 0x3B, 0x87, 0xB8, 0x00, 0x00, 0x00] (o_b179_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 524) [0x0F, 0x84, 0xF2, 0x00, 0x00, 0x00] 1 (t_b179 π)))

theorem instrs_b179_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b179 place_vfscanf) :=
  .cons (instr_b179_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b179_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b179 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b179 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 179) (instrs_b179 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xebb3 17 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b179 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 179 (b179 place_vfscanf) (instrs_b179 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b179_lockstep cm _, fun x hx => hcode x (code_b179 x hx)⟩

noncomputable def instrs_b180 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 180)) (π.pc code 525) [0x48, 0x8D, 0x50, 0x01] (o_b180_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 526) [0x49, 0x89, 0x57, 0x08] (o_b180_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 527) [0x0F, 0xB6, 0x10] 1 (t_b180 π)))

theorem instrs_b180_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b180 place_vfscanf) :=
  .cons (instr_b180_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b180_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b180 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b180 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 180) (instrs_b180 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xebc4 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b180 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 180 (b180 place_vfscanf) (instrs_b180 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b180_lockstep cm _, fun x hx => hcode x (code_b180 x hx)⟩

noncomputable def instrs_b181 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 181)) (π.pc code 528) [0x8D, 0x42, 0x01] (o_b181_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 529) [0x48, 0x98] (o_b181_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 530) [0x80, 0x7C, 0x04, 0x50, 0x00] (o_b181_2 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 531) [0x0F, 0x84, 0xF0, 0x00, 0x00, 0x00] 1 (t_b181 π))))

theorem instrs_b181_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b181 place_vfscanf) :=
  .cons (instr_b181_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b181_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b181_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b181 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b181 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 181) (instrs_b181 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xebcf 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b181 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 181 (b181 place_vfscanf) (instrs_b181 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b181_lockstep cm _, fun x hx => hcode x (code_b181 x hx)⟩

noncomputable def instrs_b182 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 182)) (π.pc code 532) [0x48, 0x8B, 0x74, 0x24, 0x38] (o_b182_0 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 533) [0x88, 0x54, 0x24, 0x43] (o_b182_1 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 534) [0x48, 0x8D, 0x7C, 0x24, 0x44] (o_b182_2 π)
    (.cons rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 535) [0x4C, 0x89, 0xE1] (o_b182_3 π)
    (.cons rmap%[(0, 0), (1, 60), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 536) [0xBA, 0x01, 0x00, 0x00, 0x00] (o_b182_4 π)
    (.cons rmap%[(0, 0), (1, 60), (2, 62), (3, 3), (4, 4), (5, 5), (6, 55), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 537) [0x4C, 0x89, 0x54, 0x24, 0x18] (o_b182_5 π)
    (.last rmap%[(0, 0), (1, 60), (2, 62), (3, 3), (4, 4), (5, 5), (6, 55), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 538) [0xE8, 0x7E, 0x1C, 0x00, 0x00] 1 (t_b182 π)))))))

theorem instrs_b182_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b182 place_vfscanf) :=
  .cons (instr_b182_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b182_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b182_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b182_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b182_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b182_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b182 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b182 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 182) (instrs_b182 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xebdf 32 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b182 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 182 (b182 place_vfscanf) (instrs_b182 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b182_lockstep cm _, fun x hx => hcode x (code_b182 x hx)⟩

noncomputable def instrs_b183 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 183)) (π.pc code 539) [0x4C, 0x8B, 0x54, 0x24, 0x18] (o_b183_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 540) [0x48, 0x83, 0xF8, 0xFE] (o_b183_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 541) [0x74, 0xA9] 1 (t_b183 π)))

theorem instrs_b183_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b183 place_vfscanf) :=
  .cons (instr_b183_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b183_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b183 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b183 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 183) (instrs_b183 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xebff 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b183 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 183 (b183 place_vfscanf) (instrs_b183 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b183_lockstep cm _, fun x hx => hcode x (code_b183 x hx)⟩

noncomputable def instrs_b184 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 184)) (π.pc code 542) [0x48, 0x83, 0xF8, 0xFF] (o_b184_0 π)
    (.last rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 543) [0x0F, 0x84, 0xBE, 0x04, 0x00, 0x00] 1 (t_b184 π))

theorem instrs_b184_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b184 place_vfscanf) :=
  .cons (instr_b184_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b184 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b184 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 184) (instrs_b184 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xec0a 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b184 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 184 (b184 place_vfscanf) (instrs_b184 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b184_lockstep cm _, fun x hx => hcode x (code_b184 x hx)⟩

noncomputable def instrs_b185 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 185)) (π.pc code 544) [0x48, 0x8B, 0x4C, 0x24, 0x20] (o_b185_0 π)
    (.cons rmap%[(1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 545) [0x48, 0x85, 0xC9] (o_b185_1 π)
    (.last rmap%[(1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 546) [0x74, 0x0C] 1 (t_b185 π)))

theorem instrs_b185_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b185 place_vfscanf) :=
  .cons (instr_b185_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b185_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b185 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b185 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 185) (instrs_b185 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xec14 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b185 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 185 (b185 place_vfscanf) (instrs_b185 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b185_lockstep cm _, fun x hx => hcode x (code_b185 x hx)⟩

noncomputable def instrs_b186 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 186)) (π.pc code 547) [0x8B, 0x44, 0x24, 0x44] (o_b186_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 548) [0x42, 0x89, 0x04, 0x91] (o_b186_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 549) [0x49, 0x83, 0xC2, 0x01] 1 (t_b186 π)))

theorem instrs_b186_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b186 place_vfscanf) :=
  .cons (instr_b186_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b186_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b186 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b186 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 186) (instrs_b186 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xec1e 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b186 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 186 (b186 place_vfscanf) (instrs_b186 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b186_lockstep cm _, fun x hx => hcode x (code_b186 x hx)⟩

noncomputable def instrs_b187 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 187)) (π.pc code 550) [0x48, 0x8B, 0x44, 0x24, 0x30] (o_b187_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 551) [0x49, 0x39, 0xC2] (o_b187_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 552) [0x0F, 0x85, 0x7B, 0xFF, 0xFF, 0xFF] 1 (t_b187 π)))

theorem instrs_b187_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b187 place_vfscanf) :=
  .cons (instr_b187_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b187_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b187 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b187 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 187) (instrs_b187 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xec2a 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b187 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 187 (b187 place_vfscanf) (instrs_b187 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b187_lockstep cm _, fun x hx => hcode x (code_b187 x hx)⟩

noncomputable def instrs_b188 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 188)) (π.pc code 553) [0x44, 0x8B, 0x5C, 0x24, 0x10] (o_b188_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 554) [0x45, 0x85, 0xDB] (o_b188_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 555) [0x0F, 0x84, 0x6D, 0xFF, 0xFF, 0xFF] 1 (t_b188 π)))

theorem instrs_b188_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b188 place_vfscanf) :=
  .cons (instr_b188_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b188_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b188 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b188 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 188) (instrs_b188 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xec38 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b188 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 188 (b188 place_vfscanf) (instrs_b188 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b188_lockstep cm _, fun x hx => hcode x (code_b188 x hx)⟩

noncomputable def instrs_b189 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 189)) (π.pc code 556) [0x48, 0x8D, 0x44, 0x00, 0x01] (o_b189_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 557) [0x48, 0x8B, 0x7C, 0x24, 0x20] (o_b189_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 558) [0x4C, 0x89, 0x54, 0x24, 0x18] (o_b189_2 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 559) [0x48, 0x8D, 0x34, 0x85, 0x00, 0x00, 0x00, 0x00] (o_b189_3 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 60), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 560) [0x48, 0x89, 0x44, 0x24, 0x30] (o_b189_4 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 60), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 561) [0xE8, 0x44, 0x13, 0x00, 0x00] 1 (t_b189 π))))))

theorem instrs_b189_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b189 place_vfscanf) :=
  .cons (instr_b189_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b189_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b189_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b189_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b189_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b189 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b189 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 189) (instrs_b189 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xec46 33 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b189 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 189 (b189 place_vfscanf) (instrs_b189 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b189_lockstep cm _, fun x hx => hcode x (code_b189 x hx)⟩

noncomputable def instrs_b190 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 190)) (π.pc code 562) [0x48, 0x85, 0xC0] (o_b190_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 563) [0x74, 0x36] 1 (t_b190 π))

theorem instrs_b190_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b190 place_vfscanf) :=
  .cons (instr_b190_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b190 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b190 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 190) (instrs_b190 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xec67 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b190 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 190 (b190 place_vfscanf) (instrs_b190 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b190_lockstep cm _, fun x hx => hcode x (code_b190 x hx)⟩

noncomputable def instrs_b191 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 191)) (π.pc code 564) [0x48, 0x89, 0x44, 0x24, 0x20] (o_b191_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 565) [0x4C, 0x8B, 0x54, 0x24, 0x18] (o_b191_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 56), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 566) [0xE9, 0x38, 0xFF, 0xFF, 0xFF] 1 (t_b191 π)))

theorem instrs_b191_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b191 place_vfscanf) :=
  .cons (instr_b191_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b191_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b191 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b191 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 191) (instrs_b191 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xec6c 15 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b191 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 191 (b191 place_vfscanf) (instrs_b191 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b191_lockstep cm _, fun x hx => hcode x (code_b191 x hx)⟩

noncomputable def instrs_b192 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 192)) (π.pc code 567) [0x48, 0x8B, 0x44, 0x24, 0x30] (o_b192_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 568) [0x48, 0x8D, 0x3C, 0x85, 0x00, 0x00, 0x00, 0x00] (o_b192_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 569) [0xE8, 0x10, 0x67, 0xFF, 0xFF] 1 (t_b192 π)))

theorem instrs_b192_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b192 place_vfscanf) :=
  .cons (instr_b192_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b192_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b192 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b192 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 192) (instrs_b192 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xec7b 18 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b192 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 192 (b192 place_vfscanf) (instrs_b192 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b192_lockstep cm _, fun x hx => hcode x (code_b192 x hx)⟩

noncomputable def instrs_b193 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 193)) (π.pc code 570) [0x48, 0x89, 0x44, 0x24, 0x20] (o_b193_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 571) [0x48, 0x85, 0xC0] (o_b193_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 572) [0x0F, 0x85, 0xFD, 0xFE, 0xFF, 0xFF] 1 (t_b193 π)))

theorem instrs_b193_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b193 place_vfscanf) :=
  .cons (instr_b193_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b193_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b193 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b193 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 193) (instrs_b193 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xec8d 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b193 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 193 (b193 place_vfscanf) (instrs_b193 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b193_lockstep cm _, fun x hx => hcode x (code_b193 x hx)⟩

noncomputable def instrs_b194 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 194)) (π.pc code 573) [0x31, 0xDB] (o_b194_0 π)
    (.last rmap%[(0, 0), (1, 1), (3, 55), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 574) [0x48, 0x89, 0x5C, 0x24, 0x20] 1 (t_b194 π))

theorem instrs_b194_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b194 place_vfscanf) :=
  .cons (instr_b194_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b194 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b194 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 194) (instrs_b194 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xec9b 7 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b194 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 194 (b194 place_vfscanf) (instrs_b194 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b194_lockstep cm _, fun x hx => hcode x (code_b194 x hx)⟩

noncomputable def instrs_b195 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 195)) (π.pc code 575) [0x85, 0xED] (o_b195_0 π)
    (.last rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 576) [0x0F, 0x84, 0x36, 0x04, 0x00, 0x00] 1 (t_b195 π))

theorem instrs_b195_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b195 place_vfscanf) :=
  .cons (instr_b195_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b195 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b195 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 195) (instrs_b195 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeca2 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b195 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 195 (b195 place_vfscanf) (instrs_b195 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b195_lockstep cm _, fun x hx => hcode x (code_b195 x hx)⟩

noncomputable def instrs_b196 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 196)) (π.pc code 577) [0x31, 0xD2] (o_b196_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 578) [0x48, 0x89, 0x54, 0x24, 0x18] (o_b196_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 579) [0xE9, 0xE8, 0xF9, 0xFF, 0xFF] 1 (t_b196 π)))

theorem instrs_b196_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b196 place_vfscanf) :=
  .cons (instr_b196_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b196_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b196 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b196 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 196) (instrs_b196 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xecaa 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b196 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 196 (b196 place_vfscanf) (instrs_b196 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b196_lockstep cm _, fun x hx => hcode x (code_b196 x hx)⟩

noncomputable def instrs_b197 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 197)) (π.pc code 580) [0x4C, 0x89, 0xFF] (o_b197_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 581) [0x4C, 0x89, 0x54, 0x24, 0x18] (o_b197_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 582) [0xE8, 0x8E, 0xE6, 0xFF, 0xFF] 1 (t_b197 π)))

theorem instrs_b197_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b197 place_vfscanf) :=
  .cons (instr_b197_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b197_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b197 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b197 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 197) (instrs_b197 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xecb6 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b197 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 197 (b197 place_vfscanf) (instrs_b197 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b197_lockstep cm _, fun x hx => hcode x (code_b197 x hx)⟩

noncomputable def instrs_b198 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 198)) (π.pc code 583) [0x4C, 0x8B, 0x54, 0x24, 0x18] (o_b198_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 584) [0x89, 0xC2] (o_b198_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 585) [0xE9, 0x00, 0xFF, 0xFF, 0xFF] 1 (t_b198 π)))

theorem instrs_b198_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b198 place_vfscanf) :=
  .cons (instr_b198_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b198_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b198 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b198 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 198) (instrs_b198 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xecc3 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b198 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 198 (b198 place_vfscanf) (instrs_b198 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b198_lockstep cm _, fun x hx => hcode x (code_b198 x hx)⟩

noncomputable def instrs_b199 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 199)) (π.pc code 586) [0x4C, 0x89, 0xE7] (o_b199_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 587) [0x4C, 0x89, 0x54, 0x24, 0x30] (o_b199_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 588) [0xE8, 0xCA, 0x1C, 0x00, 0x00] 1 (t_b199 π)))

theorem instrs_b199_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b199 place_vfscanf) :=
  .cons (instr_b199_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b199_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b199 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b199 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 199) (instrs_b199 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeccf 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b199 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 199 (b199 place_vfscanf) (instrs_b199 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b199_lockstep cm _, fun x hx => hcode x (code_b199 x hx)⟩

noncomputable def instrs_b200 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 200)) (π.pc code 589) [0x85, 0xC0] (o_b200_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 590) [0x0F, 0x84, 0xEE, 0x03, 0x00, 0x00] 1 (t_b200 π))

theorem instrs_b200_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b200 place_vfscanf) :=
  .cons (instr_b200_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b200 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b200 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 200) (instrs_b200 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xecdc 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b200 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 200 (b200 place_vfscanf) (instrs_b200 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b200_lockstep cm _, fun x hx => hcode x (code_b200 x hx)⟩

noncomputable def instrs_b201 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 201)) (π.pc code 591) [0x45, 0x31, 0xC9] (o_b201_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 592) [0x4C, 0x8B, 0x54, 0x24, 0x30] (o_b201_1 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 593) [0x4C, 0x89, 0x4C, 0x24, 0x18] (o_b201_2 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 594) [0xE9, 0xFE, 0x00, 0x00, 0x00] 1 (t_b201 π))))

theorem instrs_b201_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b201 place_vfscanf) :=
  .cons (instr_b201_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b201_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b201_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b201 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b201 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 201) (instrs_b201 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xece4 18 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b201 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 201 (b201 place_vfscanf) (instrs_b201 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b201_lockstep cm _, fun x hx => hcode x (code_b201 x hx)⟩

noncomputable def instrs_b202 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 202)) (π.pc code 595) [0x48, 0x8B, 0x7C, 0x24, 0x30] (o_b202_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 596) [0xE8, 0x9D, 0x66, 0xFF, 0xFF] 1 (t_b202 π))

theorem instrs_b202_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b202 place_vfscanf) :=
  .cons (instr_b202_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b202 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b202 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 202) (instrs_b202 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xecf6 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b202 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 202 (b202 place_vfscanf) (instrs_b202 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b202_lockstep cm _, fun x hx => hcode x (code_b202 x hx)⟩

noncomputable def instrs_b203 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 203)) (π.pc code 597) [0x48, 0x89, 0x44, 0x24, 0x18] (o_b203_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 598) [0x48, 0x85, 0xC0] (o_b203_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 599) [0x74, 0x91] 1 (t_b203 π)))

theorem instrs_b203_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b203 place_vfscanf) :=
  .cons (instr_b203_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b203_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b203 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b203 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 203) (instrs_b203 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xed00 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b203 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 203 (b203 place_vfscanf) (instrs_b203 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b203_lockstep cm _, fun x hx => hcode x (code_b203 x hx)⟩

noncomputable def instrs_b204 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 204)) (π.pc code 600) [0x45, 0x31, 0xD2] (o_b204_0 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 601) [0xEB, 0x03] 1 (t_b204 π))

theorem instrs_b204_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b204 place_vfscanf) :=
  .cons (instr_b204_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b204 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b204 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 204) (instrs_b204 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xed0a 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b204 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 204 (b204 place_vfscanf) (instrs_b204 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b204_lockstep cm _, fun x hx => hcode x (code_b204 x hx)⟩

noncomputable def instrs_b205 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 205)) (π.pc code 602) [0x49, 0x89, 0xD2] 1 (t_b205 π)

theorem instrs_b205_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b205 place_vfscanf) :=
  .last (last_b205 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b205 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 205) (instrs_b205 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xed0f 3 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b205 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 205 (b205 place_vfscanf) (instrs_b205 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b205_lockstep cm _, fun x hx => hcode x (code_b205 x hx)⟩

noncomputable def instrs_b206 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 206)) (π.pc code 603) [0x49, 0x8B, 0x47, 0x08] (o_b206_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 604) [0x49, 0x3B, 0x87, 0xB8, 0x00, 0x00, 0x00] (o_b206_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 605) [0x74, 0x69] 1 (t_b206 π)))

theorem instrs_b206_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b206 place_vfscanf) :=
  .cons (instr_b206_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b206_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b206 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b206 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 206) (instrs_b206 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xed12 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b206 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 206 (b206 place_vfscanf) (instrs_b206 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b206_lockstep cm _, fun x hx => hcode x (code_b206 x hx)⟩

noncomputable def instrs_b207 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 207)) (π.pc code 606) [0x48, 0x8D, 0x50, 0x01] (o_b207_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 607) [0x49, 0x89, 0x57, 0x08] (o_b207_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 608) [0x0F, 0xB6, 0x00] 1 (t_b207 π)))

theorem instrs_b207_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b207 place_vfscanf) :=
  .cons (instr_b207_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b207_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b207 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b207 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 207) (instrs_b207 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xed1f 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b207 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 207 (b207 place_vfscanf) (instrs_b207 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b207_lockstep cm _, fun x hx => hcode x (code_b207 x hx)⟩

noncomputable def instrs_b208 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 208)) (π.pc code 609) [0x8D, 0x50, 0x01] (o_b208_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 610) [0x48, 0x63, 0xD2] (o_b208_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 611) [0x80, 0x7C, 0x14, 0x50, 0x00] (o_b208_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 612) [0x0F, 0x84, 0xB0, 0x00, 0x00, 0x00] 1 (t_b208 π))))

theorem instrs_b208_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b208 place_vfscanf) :=
  .cons (instr_b208_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b208_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b208_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b208 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b208 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 208) (instrs_b208 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xed2a 17 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b208 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 208 (b208 place_vfscanf) (instrs_b208 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b208_lockstep cm _, fun x hx => hcode x (code_b208 x hx)⟩

noncomputable def instrs_b209 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 209)) (π.pc code 613) [0x48, 0x8B, 0x4C, 0x24, 0x18] (o_b209_0 π)
    (.cons rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 614) [0x49, 0x8D, 0x52, 0x01] (o_b209_1 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 615) [0x42, 0x88, 0x04, 0x11] (o_b209_2 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 616) [0x48, 0x39, 0x54, 0x24, 0x30] (o_b209_3 π)
    (.last rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 617) [0x75, 0xC0] 1 (t_b209 π)))))

theorem instrs_b209_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b209 place_vfscanf) :=
  .cons (instr_b209_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b209_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b209_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b209_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b209 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b209 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 209) (instrs_b209 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xed3b 20 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b209 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 209 (b209 place_vfscanf) (instrs_b209 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b209_lockstep cm _, fun x hx => hcode x (code_b209 x hx)⟩

noncomputable def instrs_b210 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 210)) (π.pc code 618) [0x48, 0x8B, 0x44, 0x24, 0x30] (o_b210_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 619) [0x48, 0x89, 0xCF] (o_b210_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 620) [0x48, 0x89, 0x54, 0x24, 0x38] (o_b210_2 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 621) [0x48, 0x8D, 0x44, 0x00, 0x01] (o_b210_3 π)
    (.cons rmap%[(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 622) [0x48, 0x89, 0xC6] (o_b210_4 π)
    (.cons rmap%[(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 62), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 623) [0x48, 0x89, 0x44, 0x24, 0x30] (o_b210_5 π)
    (.last rmap%[(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 62), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 624) [0xE8, 0x3D, 0x12, 0x00, 0x00] 1 (t_b210 π)))))))

theorem instrs_b210_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b210 place_vfscanf) :=
  .cons (instr_b210_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b210_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b210_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b210_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b210_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b210_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b210 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b210 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 210) (instrs_b210 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xed4f 31 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b210 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 210 (b210 place_vfscanf) (instrs_b210 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b210_lockstep cm _, fun x hx => hcode x (code_b210 x hx)⟩

noncomputable def instrs_b211 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 211)) (π.pc code 625) [0x48, 0x89, 0x44, 0x24, 0x20] (o_b211_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 626) [0x48, 0x85, 0xC0] (o_b211_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 627) [0x0F, 0x84, 0xD9, 0x03, 0x00, 0x00] 1 (t_b211 π)))

theorem instrs_b211_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b211 place_vfscanf) :=
  .cons (instr_b211_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b211_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b211 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b211 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 211) (instrs_b211 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xed6e 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b211 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 211 (b211 place_vfscanf) (instrs_b211 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b211_lockstep cm _, fun x hx => hcode x (code_b211 x hx)⟩

noncomputable def instrs_b212 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 212)) (π.pc code 628) [0x48, 0x89, 0x44, 0x24, 0x18] (o_b212_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 629) [0x48, 0x8B, 0x54, 0x24, 0x38] (o_b212_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 56), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 630) [0xEB, 0x87] 1 (t_b212 π)))

theorem instrs_b212_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b212 place_vfscanf) :=
  .cons (instr_b212_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b212_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b212 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b212 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 212) (instrs_b212 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xed7c 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b212 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 212 (b212 place_vfscanf) (instrs_b212 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b212_lockstep cm _, fun x hx => hcode x (code_b212 x hx)⟩

noncomputable def instrs_b213 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 213)) (π.pc code 631) [0x4C, 0x89, 0xFF] (o_b213_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 632) [0x4C, 0x89, 0x54, 0x24, 0x20] (o_b213_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 633) [0xE8, 0xBC, 0xE5, 0xFF, 0xFF] 1 (t_b213 π)))

theorem instrs_b213_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b213 place_vfscanf) :=
  .cons (instr_b213_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b213_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b213 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b213 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 213) (instrs_b213 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xed88 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b213 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 213 (b213 place_vfscanf) (instrs_b213 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b213_lockstep cm _, fun x hx => hcode x (code_b213 x hx)⟩

noncomputable def instrs_b214 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 214)) (π.pc code 634) [0x4C, 0x8B, 0x54, 0x24, 0x20] (o_b214_0 π)
    (.last rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 635) [0xEB, 0x8E] 1 (t_b214 π))

theorem instrs_b214_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b214 place_vfscanf) :=
  .cons (instr_b214_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b214 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b214 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 214) (instrs_b214 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xed95 7 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b214 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 214 (b214 place_vfscanf) (instrs_b214 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b214_lockstep cm _, fun x hx => hcode x (code_b214 x hx)⟩

noncomputable def instrs_b215 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 215)) (π.pc code 636) [0x4C, 0x89, 0xFF] (o_b215_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 637) [0x4C, 0x89, 0x54, 0x24, 0x18] (o_b215_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 638) [0xE8, 0xA8, 0xE5, 0xFF, 0xFF] 1 (t_b215 π)))

theorem instrs_b215_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b215 place_vfscanf) :=
  .cons (instr_b215_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b215_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b215 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b215 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 215) (instrs_b215 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xed9c 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b215 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 215 (b215 place_vfscanf) (instrs_b215 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b215_lockstep cm _, fun x hx => hcode x (code_b215 x hx)⟩

noncomputable def instrs_b216 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 216)) (π.pc code 639) [0x4C, 0x8B, 0x54, 0x24, 0x18] 1 (t_b216 π)

theorem instrs_b216_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b216 place_vfscanf) :=
  .last (last_b216 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b216 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 216) (instrs_b216 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeda9 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b216 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 216 (b216 place_vfscanf) (instrs_b216 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b216_lockstep cm _, fun x hx => hcode x (code_b216 x hx)⟩

noncomputable def instrs_b217 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 217)) (π.pc code 640) [0x8D, 0x50, 0x01] (o_b217_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 641) [0x48, 0x63, 0xD2] (o_b217_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 642) [0x80, 0x7C, 0x14, 0x50, 0x00] (o_b217_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 643) [0x74, 0x27] 1 (t_b217 π))))

theorem instrs_b217_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b217 place_vfscanf) :=
  .cons (instr_b217_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b217_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b217_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b217 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b217 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 217) (instrs_b217 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xedae 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b217 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 217 (b217 place_vfscanf) (instrs_b217 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b217_lockstep cm _, fun x hx => hcode x (code_b217 x hx)⟩

noncomputable def instrs_b218 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 218)) (π.pc code 644) [0x48, 0x8B, 0x0C, 0x24] (o_b218_0 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 645) [0x49, 0x83, 0xC2, 0x01] (o_b218_1 π)
    (.last rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 646) [0x42, 0x88, 0x44, 0x11, 0xFF] 1 (t_b218 π)))

theorem instrs_b218_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b218 place_vfscanf) :=
  .cons (instr_b218_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b218_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b218 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b218 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 218) (instrs_b218 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xedbb 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b218 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 218 (b218 place_vfscanf) (instrs_b218 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b218_lockstep cm _, fun x hx => hcode x (code_b218 x hx)⟩

noncomputable def instrs_b219 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 219)) (π.pc code 647) [0x49, 0x8B, 0x47, 0x08] (o_b219_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 648) [0x49, 0x3B, 0x87, 0xB8, 0x00, 0x00, 0x00] (o_b219_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 649) [0x74, 0xC7] 1 (t_b219 π)))

theorem instrs_b219_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b219 place_vfscanf) :=
  .cons (instr_b219_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b219_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b219 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b219 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 219) (instrs_b219 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xedc8 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b219 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 219 (b219 place_vfscanf) (instrs_b219 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b219_lockstep cm _, fun x hx => hcode x (code_b219 x hx)⟩

noncomputable def instrs_b220 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 220)) (π.pc code 650) [0x48, 0x8D, 0x50, 0x01] (o_b220_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 651) [0x49, 0x89, 0x57, 0x08] (o_b220_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 652) [0x0F, 0xB6, 0x00] (o_b220_2 π)
    (.last rmap%[(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 653) [0xEB, 0xCC] 1 (t_b220 π))))

theorem instrs_b220_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b220 place_vfscanf) :=
  .cons (instr_b220_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b220_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b220_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b220 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b220 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 220) (instrs_b220 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xedd5 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b220 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 220 (b220 place_vfscanf) (instrs_b220 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b220_lockstep cm _, fun x hx => hcode x (code_b220 x hx)⟩

noncomputable def instrs_b221 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 221)) (π.pc code 654) [0x48, 0x8B, 0x04, 0x24] (o_b221_0 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 655) [0x48, 0x89, 0x44, 0x24, 0x18] 1 (t_b221 π))

theorem instrs_b221_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b221 place_vfscanf) :=
  .cons (instr_b221_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b221 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b221 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 221) (instrs_b221 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xede2 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b221 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 221 (b221 place_vfscanf) (instrs_b221 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b221_lockstep cm _, fun x hx => hcode x (code_b221 x hx)⟩

noncomputable def instrs_b222 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 222)) (π.pc code 656) [0x48, 0xC7, 0x44, 0x24, 0x20, 0x00, 0x00, 0x00, 0x00] 1 (t_b222 π)

theorem instrs_b222_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b222 place_vfscanf) :=
  .last (last_b222 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b222 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 222) (instrs_b222 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xedeb 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b222 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 222 (b222 place_vfscanf) (instrs_b222 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b222_lockstep cm _, fun x hx => hcode x (code_b222 x hx)⟩

noncomputable def instrs_b223 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 223)) (π.pc code 657) [0x49, 0x83, 0xBF, 0xC0, 0x00, 0x00, 0x00, 0x00] (o_b223_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 658) [0x49, 0x8B, 0x47, 0x08] (o_b223_1 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 659) [0x78, 0x08] 1 (t_b223 π)))

theorem instrs_b223_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b223 place_vfscanf) :=
  .cons (instr_b223_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b223_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b223 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b223 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 223) (instrs_b223 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xedf4 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b223 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 223 (b223 place_vfscanf) (instrs_b223 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b223_lockstep cm _, fun x hx => hcode x (code_b223 x hx)⟩

noncomputable def instrs_b224 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 224)) (π.pc code 660) [0x48, 0x83, 0xE8, 0x01] (o_b224_0 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 661) [0x49, 0x89, 0x47, 0x08] 1 (t_b224 π))

theorem instrs_b224_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b224 place_vfscanf) :=
  .cons (instr_b224_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b224 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b224 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 224) (instrs_b224 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xee02 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b224 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 224 (b224 place_vfscanf) (instrs_b224 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b224_lockstep cm _, fun x hx => hcode x (code_b224 x hx)⟩

noncomputable def instrs_b225 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 225)) (π.pc code 662) [0x49, 0x2B, 0x47, 0x58] (o_b225_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 663) [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00] (o_b225_1 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 664) [0x0F, 0x84, 0x77, 0xF8, 0xFF, 0xFF] 1 (t_b225 π)))

theorem instrs_b225_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b225 place_vfscanf) :=
  .cons (instr_b225_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b225_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b225 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b225 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 225) (instrs_b225 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xee0a 17 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b225 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 225 (b225 place_vfscanf) (instrs_b225 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b225_lockstep cm _, fun x hx => hcode x (code_b225 x hx)⟩

noncomputable def instrs_b226 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 226)) (π.pc code 665) [0x83, 0x7C, 0x24, 0x0C, 0x63] (o_b226_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 666) [0x0F, 0x84, 0xA3, 0x00, 0x00, 0x00] 1 (t_b226 π))

theorem instrs_b226_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b226 place_vfscanf) :=
  .cons (instr_b226_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b226 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b226 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 226) (instrs_b226 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xee1b 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b226 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 226 (b226 place_vfscanf) (instrs_b226 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b226_lockstep cm _, fun x hx => hcode x (code_b226 x hx)⟩

noncomputable def instrs_b227 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 227)) (π.pc code 667) [0x8B, 0x74, 0x24, 0x10] (o_b227_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 668) [0x85, 0xF6] (o_b227_1 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 669) [0x74, 0x17] 1 (t_b227 π)))

theorem instrs_b227_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b227 place_vfscanf) :=
  .cons (instr_b227_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b227_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b227 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b227 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 227) (instrs_b227 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xee26 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b227 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 227 (b227 place_vfscanf) (instrs_b227 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b227_lockstep cm _, fun x hx => hcode x (code_b227 x hx)⟩

noncomputable def instrs_b228 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 228)) (π.pc code 670) [0x83, 0x7C, 0x24, 0x14, 0x01] (o_b228_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 671) [0x48, 0x8B, 0x04, 0x24] (o_b228_1 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 672) [0x0F, 0x84, 0xE9, 0x00, 0x00, 0x00] 1 (t_b228 π)))

theorem instrs_b228_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b228 place_vfscanf) :=
  .cons (instr_b228_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b228_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b228 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b228 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 228) (instrs_b228 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xee2e 15 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b228 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 228 (b228 place_vfscanf) (instrs_b228 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b228_lockstep cm _, fun x hx => hcode x (code_b228 x hx)⟩

noncomputable def instrs_b229 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 229)) (π.pc code 673) [0x48, 0x8B, 0x7C, 0x24, 0x18] (o_b229_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 674) [0x48, 0x89, 0x38] 1 (t_b229 π))

theorem instrs_b229_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b229 place_vfscanf) :=
  .cons (instr_b229_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b229 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b229 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 229) (instrs_b229 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xee3d 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b229 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 229 (b229 place_vfscanf) (instrs_b229 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b229_lockstep cm _, fun x hx => hcode x (code_b229 x hx)⟩

noncomputable def instrs_b230 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 230)) (π.pc code 675) [0x48, 0x8B, 0x44, 0x24, 0x20] (o_b230_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 676) [0x48, 0x85, 0xC0] (o_b230_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 677) [0x74, 0x08] 1 (t_b230 π)))

theorem instrs_b230_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b230 place_vfscanf) :=
  .cons (instr_b230_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b230_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b230 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b230 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 230) (instrs_b230 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xee45 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b230 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 230 (b230 place_vfscanf) (instrs_b230 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b230_lockstep cm _, fun x hx => hcode x (code_b230 x hx)⟩

noncomputable def instrs_b231 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 231)) (π.pc code 678) [0x42, 0xC7, 0x04, 0x90, 0x00, 0x00, 0x00, 0x00] 1 (t_b231 π)

theorem instrs_b231_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b231 place_vfscanf) :=
  .last (last_b231 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b231 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 231) (instrs_b231 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xee4f 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b231 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 231 (b231 place_vfscanf) (instrs_b231 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b231_lockstep cm _, fun x hx => hcode x (code_b231 x hx)⟩

noncomputable def instrs_b232 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 232)) (π.pc code 679) [0x48, 0x83, 0x7C, 0x24, 0x18, 0x00] (o_b232_0 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 680) [0x0F, 0x84, 0x3E, 0x02, 0x00, 0x00] 1 (t_b232 π))

theorem instrs_b232_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b232 place_vfscanf) :=
  .cons (instr_b232_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b232 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b232 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 232) (instrs_b232 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xee57 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b232 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 232 (b232 place_vfscanf) (instrs_b232 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b232_lockstep cm _, fun x hx => hcode x (code_b232 x hx)⟩

noncomputable def instrs_b233 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 233)) (π.pc code 681) [0x48, 0x8B, 0x44, 0x24, 0x18] (o_b233_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 682) [0x42, 0xC6, 0x04, 0x10, 0x00] (o_b233_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 683) [0x49, 0x8B, 0x47, 0x08] (o_b233_2 π)
    (.cons rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 684) [0x49, 0x2B, 0x47, 0x58] (o_b233_3 π)
    (.cons rmap%[(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 685) [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00] (o_b233_4 π)
    (.last rmap%[(0, 62), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 686) [0xE9, 0x2F, 0x02, 0x00, 0x00] 1 (t_b233 π))))))

theorem instrs_b233_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b233 place_vfscanf) :=
  .cons (instr_b233_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b233_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b233_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b233_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b233_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b233 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b233 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 233) (instrs_b233 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xee63 30 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b233 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 233 (b233 place_vfscanf) (instrs_b233 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b233_lockstep cm _, fun x hx => hcode x (code_b233 x hx)⟩

noncomputable def instrs_b234 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 234)) (π.pc code 687) [0x4C, 0x89, 0xFF] (o_b234_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 688) [0xE8, 0xC8, 0xE4, 0xFF, 0xFF] 1 (t_b234 π))

theorem instrs_b234_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b234 place_vfscanf) :=
  .cons (instr_b234_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b234 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b234 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 234) (instrs_b234 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xee81 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b234 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 234 (b234 place_vfscanf) (instrs_b234 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b234_lockstep cm _, fun x hx => hcode x (code_b234 x hx)⟩

noncomputable def instrs_b235 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 235)) (π.pc code 689) [0x83, 0xC0, 0x01] (o_b235_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 690) [0x48, 0x98] (o_b235_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 691) [0x80, 0x7C, 0x04, 0x50, 0x00] (o_b235_2 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 692) [0x74, 0x1A] 1 (t_b235 π))))

theorem instrs_b235_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b235 place_vfscanf) :=
  .cons (instr_b235_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b235_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b235_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b235 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b235 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 235) (instrs_b235 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xee89 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b235 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 235 (b235 place_vfscanf) (instrs_b235 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b235_lockstep cm _, fun x hx => hcode x (code_b235 x hx)⟩

noncomputable def instrs_b236 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 236)) (π.pc code 693) [0x49, 0x8B, 0x47, 0x08] (o_b236_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 694) [0x49, 0x3B, 0x87, 0xB8, 0x00, 0x00, 0x00] (o_b236_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 695) [0x74, 0xDF] 1 (t_b236 π)))

theorem instrs_b236_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b236 place_vfscanf) :=
  .cons (instr_b236_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b236_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b236 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b236 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 236) (instrs_b236 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xee95 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b236 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 236 (b236 place_vfscanf) (instrs_b236 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b236_lockstep cm _, fun x hx => hcode x (code_b236 x hx)⟩

noncomputable def instrs_b237 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 237)) (π.pc code 696) [0x48, 0x8D, 0x50, 0x01] (o_b237_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 697) [0x49, 0x89, 0x57, 0x08] (o_b237_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 698) [0x0F, 0xB6, 0x00] (o_b237_2 π)
    (.last rmap%[(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 699) [0xEB, 0xDA] 1 (t_b237 π))))

theorem instrs_b237_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b237 place_vfscanf) :=
  .cons (instr_b237_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b237_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b237_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b237 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b237 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 237) (instrs_b237 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeea2 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b237 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 237 (b237 place_vfscanf) (instrs_b237 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b237_lockstep cm _, fun x hx => hcode x (code_b237 x hx)⟩

noncomputable def instrs_b238 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 238)) (π.pc code 700) [0x48, 0xC7, 0x44, 0x24, 0x20, 0x00, 0x00, 0x00, 0x00] (o_b238_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 701) [0x45, 0x31, 0xD2] (o_b238_1 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 56), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 702) [0x48, 0xC7, 0x44, 0x24, 0x18, 0x00, 0x00, 0x00, 0x00] (o_b238_2 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 56), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 703) [0xE9, 0x2B, 0xFF, 0xFF, 0xFF] 1 (t_b238 π))))

theorem instrs_b238_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b238 place_vfscanf) :=
  .cons (instr_b238_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b238_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b238_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b238 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b238 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 238) (instrs_b238 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeeaf 26 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b238 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 238 (b238 place_vfscanf) (instrs_b238 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b238_lockstep cm _, fun x hx => hcode x (code_b238 x hx)⟩

noncomputable def instrs_b239 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 239)) (π.pc code 704) [0x48, 0x39, 0x44, 0x24, 0x28] (o_b239_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 705) [0x0F, 0x85, 0xBE, 0xF7, 0xFF, 0xFF] 1 (t_b239 π))

theorem instrs_b239_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b239 place_vfscanf) :=
  .cons (instr_b239_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b239 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b239 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 239) (instrs_b239 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeec9 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b239 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 239 (b239 place_vfscanf) (instrs_b239 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b239_lockstep cm _, fun x hx => hcode x (code_b239 x hx)⟩

noncomputable def instrs_b240 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 240)) (π.pc code 706) [0x8B, 0x7C, 0x24, 0x10] (o_b240_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 707) [0x85, 0xFF] (o_b240_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 708) [0x0F, 0x84, 0xD0, 0x01, 0x00, 0x00] 1 (t_b240 π)))

theorem instrs_b240_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b240 place_vfscanf) :=
  .cons (instr_b240_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b240_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b240 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b240 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 240) (instrs_b240 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeed4 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b240 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 240 (b240 place_vfscanf) (instrs_b240 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b240_lockstep cm _, fun x hx => hcode x (code_b240 x hx)⟩

noncomputable def instrs_b241 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 241)) (π.pc code 709) [0x83, 0x7C, 0x24, 0x14, 0x01] (o_b241_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 710) [0x48, 0x8B, 0x04, 0x24] (o_b241_1 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 711) [0x74, 0x1F] 1 (t_b241 π)))

theorem instrs_b241_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b241 place_vfscanf) :=
  .cons (instr_b241_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b241_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b241 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b241 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 241) (instrs_b241 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeee0 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b241 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 241 (b241 place_vfscanf) (instrs_b241 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b241_lockstep cm _, fun x hx => hcode x (code_b241 x hx)⟩

noncomputable def instrs_b242 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 242)) (π.pc code 712) [0x48, 0x8B, 0x7C, 0x24, 0x18] (o_b242_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 713) [0x48, 0x89, 0x38] (o_b242_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 714) [0x49, 0x8B, 0x47, 0x08] (o_b242_2 π)
    (.cons rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 715) [0x49, 0x2B, 0x47, 0x58] (o_b242_3 π)
    (.cons rmap%[(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 716) [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00] (o_b242_4 π)
    (.cons rmap%[(0, 62), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 717) [0x49, 0x01, 0xC5] (o_b242_5 π)
    (.last rmap%[(0, 62), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 64), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 718) [0xE9, 0x84, 0x00, 0x00, 0x00] 1 (t_b242 π)))))))

theorem instrs_b242_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b242 place_vfscanf) :=
  .cons (instr_b242_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b242_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b242_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b242_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b242_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b242_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b242 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b242 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 242) (instrs_b242 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xeeeb 31 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b242 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 242 (b242 place_vfscanf) (instrs_b242 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b242_lockstep cm _, fun x hx => hcode x (code_b242 x hx)⟩

noncomputable def instrs_b243 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 243)) (π.pc code 719) [0x48, 0x8B, 0x4C, 0x24, 0x20] (o_b243_0 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 720) [0x48, 0x89, 0x08] (o_b243_1 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 721) [0x49, 0x8B, 0x47, 0x08] (o_b243_2 π)
    (.cons rmap%[(0, 58), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 722) [0x49, 0x2B, 0x47, 0x58] (o_b243_3 π)
    (.cons rmap%[(0, 60), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 723) [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00] (o_b243_4 π)
    (.cons rmap%[(0, 62), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 724) [0x49, 0x01, 0xC5] (o_b243_5 π)
    (.last rmap%[(0, 62), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 64), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 725) [0xEB, 0x68] 1 (t_b243 π)))))))

theorem instrs_b243_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b243 place_vfscanf) :=
  .cons (instr_b243_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b243_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b243_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b243_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b243_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b243_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b243 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b243 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 243) (instrs_b243 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xef0a 28 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b243 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 243 (b243 place_vfscanf) (instrs_b243 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b243_lockstep cm _, fun x hx => hcode x (code_b243 x hx)⟩

noncomputable def instrs_b244 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 244)) (π.pc code 726) [0x48, 0x8B, 0x4C, 0x24, 0x20] (o_b244_0 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 727) [0x48, 0x89, 0x08] (o_b244_1 π)
    (.last rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 728) [0xE9, 0x12, 0xFF, 0xFF, 0xFF] 1 (t_b244 π)))

theorem instrs_b244_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b244 place_vfscanf) :=
  .cons (instr_b244_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b244_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b244 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b244 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 244) (instrs_b244 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xef26 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b244 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 244 (b244 place_vfscanf) (instrs_b244 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b244_lockstep cm _, fun x hx => hcode x (code_b244 x hx)⟩

noncomputable def instrs_b245 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 245)) (π.pc code 729) [0x31, 0xD2] (o_b245_0 π)
    (.cons rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 730) [0x48, 0xC7, 0xC1, 0xFF, 0xFF, 0xFF, 0xFF] (o_b245_1 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 731) [0xBE, 0x10, 0x00, 0x00, 0x00] (o_b245_2 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 732) [0x4C, 0x89, 0xFF] (o_b245_3 π)
    (.last rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 733) [0xE8, 0x37, 0x0B, 0x00, 0x00] 1 (t_b245 π)))))

theorem instrs_b245_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b245 place_vfscanf) :=
  .cons (instr_b245_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b245_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b245_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b245_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b245 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b245 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 245) (instrs_b245 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xef33 22 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b245 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 245 (b245 place_vfscanf) (instrs_b245 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b245_lockstep cm _, fun x hx => hcode x (code_b245 x hx)⟩

noncomputable def instrs_b246 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 246)) (π.pc code 734) [0x48, 0x89, 0xC2] (o_b246_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 735) [0x49, 0x8B, 0x47, 0x08] (o_b246_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 736) [0x49, 0x2B, 0x47, 0x58] (o_b246_2 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 737) [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00] (o_b246_3 π)
    (.last rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 738) [0x0F, 0x84, 0x31, 0xF7, 0xFF, 0xFF] 1 (t_b246 π)))))

theorem instrs_b246_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b246 place_vfscanf) :=
  .cons (instr_b246_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b246_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b246_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b246_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b246 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b246 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 246) (instrs_b246 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xef49 24 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b246 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 246 (b246 place_vfscanf) (instrs_b246 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b246_lockstep cm _, fun x hx => hcode x (code_b246 x hx)⟩

noncomputable def instrs_b247 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 247)) (π.pc code 739) [0x83, 0x7C, 0x24, 0x0C, 0x70] (o_b247_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 740) [0x0F, 0x85, 0xBE, 0x01, 0x00, 0x00] 1 (t_b247 π))

theorem instrs_b247_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b247 place_vfscanf) :=
  .cons (instr_b247_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b247 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b247 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 247) (instrs_b247 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xef61 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b247 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 247 (b247 place_vfscanf) (instrs_b247 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b247_lockstep cm _, fun x hx => hcode x (code_b247 x hx)⟩

noncomputable def instrs_b248 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 248)) (π.pc code 741) [0x48, 0x8B, 0x0C, 0x24] (o_b248_0 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 742) [0x48, 0x85, 0xC9] (o_b248_1 π)
    (.last rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 743) [0x0F, 0x84, 0x20, 0x01, 0x00, 0x00] 1 (t_b248 π)))

theorem instrs_b248_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b248 place_vfscanf) :=
  .cons (instr_b248_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b248_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b248 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b248 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 248) (instrs_b248 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xef6c 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b248 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 248 (b248 place_vfscanf) (instrs_b248 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b248_lockstep cm _, fun x hx => hcode x (code_b248 x hx)⟩

noncomputable def instrs_b249 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 249)) (π.pc code 744) [0x48, 0x89, 0x11] (o_b249_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 745) [0x49, 0x8B, 0x47, 0x08] (o_b249_1 π)
    (.cons rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 746) [0x49, 0x2B, 0x47, 0x58] (o_b249_2 π)
    (.cons rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 747) [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00] (o_b249_3 π)
    (.last rmap%[(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 748) [0x49, 0x01, 0xC5] 1 (t_b249 π)))))

theorem instrs_b249_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b249 place_vfscanf) :=
  .cons (instr_b249_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b249_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b249_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b249_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b249 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b249 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 249) (instrs_b249 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xef79 21 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b249 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 249 (b249 place_vfscanf) (instrs_b249 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b249_lockstep cm _, fun x hx => hcode x (code_b249 x hx)⟩

noncomputable def instrs_b250 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 250)) (π.pc code 749) [0x83, 0xC5, 0x01] (o_b250_0 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 750) [0xE9, 0x73, 0xF5, 0xFF, 0xFF] 1 (t_b250 π))

theorem instrs_b250_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b250 place_vfscanf) :=
  .cons (instr_b250_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b250 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b250 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 250) (instrs_b250 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xef8e 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b250 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 250 (b250 place_vfscanf) (instrs_b250 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b250_lockstep cm _, fun x hx => hcode x (code_b250 x hx)⟩

noncomputable def instrs_b251 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 251)) (π.pc code 751) [0x48, 0x8B, 0x04, 0x24] (o_b251_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 752) [0x88, 0x10] (o_b251_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 753) [0x49, 0x8B, 0x47, 0x08] (o_b251_2 π)
    (.cons rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 754) [0x49, 0x2B, 0x47, 0x58] (o_b251_3 π)
    (.cons rmap%[(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 755) [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00] (o_b251_4 π)
    (.cons rmap%[(0, 62), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 756) [0x49, 0x01, 0xC5] (o_b251_5 π)
    (.last rmap%[(0, 62), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 64), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 757) [0xEB, 0xDE] 1 (t_b251 π)))))))

theorem instrs_b251_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b251 place_vfscanf) :=
  .cons (instr_b251_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b251_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b251_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b251_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b251_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b251_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b251 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b251 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 251) (instrs_b251 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xef96 26 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b251 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 251 (b251 place_vfscanf) (instrs_b251 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b251_lockstep cm _, fun x hx => hcode x (code_b251 x hx)⟩

noncomputable def instrs_b252 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 252)) (π.pc code 758) [0x48, 0x8B, 0x04, 0x24] (o_b252_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 759) [0x66, 0x89, 0x10] (o_b252_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 760) [0x49, 0x8B, 0x47, 0x08] (o_b252_2 π)
    (.cons rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 761) [0x49, 0x2B, 0x47, 0x58] (o_b252_3 π)
    (.cons rmap%[(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 762) [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00] (o_b252_4 π)
    (.cons rmap%[(0, 62), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 763) [0x49, 0x01, 0xC5] (o_b252_5 π)
    (.last rmap%[(0, 62), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 64), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 764) [0xEB, 0xC3] 1 (t_b252 π)))))))

theorem instrs_b252_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b252 place_vfscanf) :=
  .cons (instr_b252_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b252_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b252_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b252_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b252_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b252_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b252 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b252 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 252) (instrs_b252 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xefb0 27 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b252 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 252 (b252 place_vfscanf) (instrs_b252 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b252_lockstep cm _, fun x hx => hcode x (code_b252 x hx)⟩

noncomputable def instrs_b253 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 253)) (π.pc code 765) [0x48, 0x8B, 0x04, 0x24] (o_b253_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 766) [0x89, 0x10] (o_b253_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 767) [0x49, 0x8B, 0x47, 0x08] (o_b253_2 π)
    (.cons rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 768) [0x49, 0x2B, 0x47, 0x58] (o_b253_3 π)
    (.cons rmap%[(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 769) [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00] (o_b253_4 π)
    (.cons rmap%[(0, 62), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 770) [0x49, 0x01, 0xC5] (o_b253_5 π)
    (.last rmap%[(0, 62), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 64), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 771) [0xEB, 0xA9] 1 (t_b253 π)))))))

theorem instrs_b253_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b253 place_vfscanf) :=
  .cons (instr_b253_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b253_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b253_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b253_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b253_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b253_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b253 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b253 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 253) (instrs_b253 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xefcb 26 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b253 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 253 (b253 place_vfscanf) (instrs_b253 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b253_lockstep cm _, fun x hx => hcode x (code_b253 x hx)⟩

noncomputable def instrs_b254 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 254)) (π.pc code 772) [0x48, 0x8B, 0x04, 0x24] (o_b254_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 773) [0x48, 0x89, 0x10] (o_b254_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 774) [0x49, 0x8B, 0x47, 0x08] (o_b254_2 π)
    (.cons rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 775) [0x49, 0x2B, 0x47, 0x58] (o_b254_3 π)
    (.cons rmap%[(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 776) [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00] (o_b254_4 π)
    (.cons rmap%[(0, 62), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 777) [0x49, 0x01, 0xC5] (o_b254_5 π)
    (.last rmap%[(0, 62), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 64), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 778) [0xEB, 0x8E] 1 (t_b254 π)))))))

theorem instrs_b254_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b254 place_vfscanf) :=
  .cons (instr_b254_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b254_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b254_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b254_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b254_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b254_5 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b254 cm blockCode) (List.cons_ne_nil _ _)))))))

theorem code_b254 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 254) (instrs_b254 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xefe5 27 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b254 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 254 (b254 place_vfscanf) (instrs_b254 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b254_lockstep cm _, fun x hx => hcode x (code_b254 x hx)⟩

noncomputable def instrs_b255 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 255)) (π.pc code 779) [0x8B, 0x74, 0x24, 0x14] (o_b255_0 π)
    (.cons rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 780) [0x31, 0xD2] (o_b255_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 781) [0x4C, 0x89, 0xFF] (o_b255_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 782) [0xE8, 0x72, 0xD8, 0xFF, 0xFF] 1 (t_b255 π))))

theorem instrs_b255_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b255 place_vfscanf) :=
  .cons (instr_b255_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b255_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b255_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b255 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b255 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 255) (instrs_b255 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf000 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b255 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 255 (b255 place_vfscanf) (instrs_b255 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b255_lockstep cm _, fun x hx => hcode x (code_b255 x hx)⟩

noncomputable def instrs_b256 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 256)) (π.pc code 783) [0x49, 0x8B, 0x47, 0x08] (o_b256_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 784) [0x49, 0x2B, 0x47, 0x58] (o_b256_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 785) [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00] (o_b256_2 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 786) [0x0F, 0x84, 0x6D, 0xF6, 0xFF, 0xFF] 1 (t_b256 π))))

theorem instrs_b256_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b256 place_vfscanf) :=
  .cons (instr_b256_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b256_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b256_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b256 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b256 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 256) (instrs_b256 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf00e 21 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b256 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 256 (b256 place_vfscanf) (instrs_b256 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b256_lockstep cm _, fun x hx => hcode x (code_b256 x hx)⟩

noncomputable def instrs_b257 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 257)) (π.pc code 787) [0x48, 0x83, 0x3C, 0x24, 0x00] (o_b257_0 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 788) [0x74, 0x6D] 1 (t_b257 π))

theorem instrs_b257_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b257 place_vfscanf) :=
  .cons (instr_b257_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b257 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b257 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 257) (instrs_b257 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf023 7 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b257 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 257 (b257 place_vfscanf) (instrs_b257 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b257_lockstep cm _, fun x hx => hcode x (code_b257 x hx)⟩

noncomputable def instrs_b258 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 258)) (π.pc code 789) [0x8B, 0x7C, 0x24, 0x14] (o_b258_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 790) [0x83, 0xFF, 0x01] (o_b258_1 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 791) [0x74, 0x30] 1 (t_b258 π)))

theorem instrs_b258_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b258 place_vfscanf) :=
  .cons (instr_b258_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b258_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b258 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b258 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 258) (instrs_b258 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf02a 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b258 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 258 (b258 place_vfscanf) (instrs_b258 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b258_lockstep cm _, fun x hx => hcode x (code_b258 x hx)⟩

noncomputable def instrs_b259 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 259)) (π.pc code 792) [0x83, 0xFF, 0x02] (o_b259_0 π)
    (.last rmap%[(4, 4), (7, 7), (19, 55)] (π.pc code 793) [0x74, 0x42] 1 (t_b259 π))

theorem instrs_b259_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b259 place_vfscanf) :=
  .cons (instr_b259_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b259 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b259 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 259) (instrs_b259 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf033 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b259 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 259 (b259 place_vfscanf) (instrs_b259 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b259_lockstep cm _, fun x hx => hcode x (code_b259 x hx)⟩

noncomputable def instrs_b260 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 260)) (π.pc code 794) [0x85, 0xFF] (o_b260_0 π)
    (.last rmap%[(4, 4), (7, 7), (19, 55)] (π.pc code 795) [0x74, 0x0A] 1 (t_b260 π))

theorem instrs_b260_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b260 place_vfscanf) :=
  .cons (instr_b260_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b260 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b260 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 260) (instrs_b260 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf038 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b260 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 260 (b260 place_vfscanf) (instrs_b260 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b260_lockstep cm _, fun x hx => hcode x (code_b260 x hx)⟩

noncomputable def instrs_b261 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 261)) (π.pc code 796) [0xDD, 0xD8] 0 (t_b261 π)

theorem instrs_b261_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b261 place_vfscanf) :=
  .last (last_b261 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b261 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 261) (instrs_b261 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf03c 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b261 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 261 (b261 place_vfscanf) (instrs_b261 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b261_lockstep cm _, fun x hx => hcode x (code_b261 x hx)⟩

noncomputable def instrs_b262 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 262)) (π.pc code 797) [0x49, 0x01, 0xC5] (o_b262_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 798) [0xE9, 0x48, 0xFF, 0xFF, 0xFF] 1 (t_b262 π))

theorem instrs_b262_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b262 place_vfscanf) :=
  .cons (instr_b262_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b262 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b262 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 262) (instrs_b262 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf03e 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b262 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 262 (b262 place_vfscanf) (instrs_b262 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b262_lockstep cm _, fun x hx => hcode x (code_b262 x hx)⟩

noncomputable def instrs_b263 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 263)) (π.pc code 799) [0x48, 0x8B, 0x04, 0x24] (o_b263_0 π)
    (.last rmap%[(4, 4)] (π.pc code 800) [0xD9, 0x18] 0 (t_b263 π))

theorem instrs_b263_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b263 place_vfscanf) :=
  .cons (instr_b263_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b263 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b263 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 263) (instrs_b263 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf046 6 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b263 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 263 (b263 place_vfscanf) (instrs_b263 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b263_lockstep cm _, fun x hx => hcode x (code_b263 x hx)⟩

noncomputable def instrs_b264 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 264)) (π.pc code 801) [0x48, 0x8B, 0x04, 0x24] (o_b264_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 802) [0xDD, 0x18] (o_b264_1 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 58), (50, 57), (51, 51), (53, 53), (54, 54)] (π.pc code 803) [0x49, 0x8B, 0x47, 0x08] (o_b264_2 π)
    (.cons rmap%[(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 58), (50, 57), (51, 51), (53, 53), (54, 54)] (π.pc code 804) [0x49, 0x2B, 0x47, 0x58] (o_b264_3 π)
    (.cons rmap%[(0, 62), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 58), (50, 57), (51, 51), (53, 53), (54, 54)] (π.pc code 805) [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00] (o_b264_4 π)
    (.last rmap%[(0, 64), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 58), (50, 57), (51, 51), (53, 53), (54, 54)] (π.pc code 806) [0xEB, 0xC4] 1 (t_b264 π))))))

theorem instrs_b264_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b264 place_vfscanf) :=
  .cons (instr_b264_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b264_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b264_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b264_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b264_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b264 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b264 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 264) (instrs_b264 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf063 23 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b264 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 264 (b264 place_vfscanf) (instrs_b264 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b264_lockstep cm _, fun x hx => hcode x (code_b264 x hx)⟩

noncomputable def instrs_b265 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 265)) (π.pc code 807) [0x48, 0x8B, 0x04, 0x24] (o_b265_0 π)
    (.last rmap%[(4, 4)] (π.pc code 808) [0xDB, 0x38] 0 (t_b265 π))

theorem instrs_b265_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b265 place_vfscanf) :=
  .cons (instr_b265_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b265 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b265 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 265) (instrs_b265 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf07a 6 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b265 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 265 (b265 place_vfscanf) (instrs_b265 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b265_lockstep cm _, fun x hx => hcode x (code_b265 x hx)⟩

noncomputable def instrs_b266 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 266)) (π.pc code 809) [0xDD, 0xD8] 0 (t_b266 π)

theorem instrs_b266_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b266 place_vfscanf) :=
  .last (last_b266 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b266 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 266) (instrs_b266 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf097 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b266 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 266 (b266 place_vfscanf) (instrs_b266 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b266_lockstep cm _, fun x hx => hcode x (code_b266 x hx)⟩

noncomputable def instrs_b267 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 267)) (π.pc code 810) [0x49, 0x01, 0xC5] (o_b267_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 811) [0xE9, 0x68, 0xF4, 0xFF, 0xFF] 1 (t_b267 π))

theorem instrs_b267_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b267 place_vfscanf) :=
  .cons (instr_b267_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b267 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b267 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 267) (instrs_b267 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf099 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b267 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 267 (b267 place_vfscanf) (instrs_b267 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b267_lockstep cm _, fun x hx => hcode x (code_b267 x hx)⟩

noncomputable def instrs_b268 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 268)) (π.pc code 812) [0x49, 0x8B, 0x47, 0x08] (o_b268_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 813) [0x49, 0x2B, 0x47, 0x58] (o_b268_1 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 814) [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00] 1 (t_b268 π)))

theorem instrs_b268_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b268 place_vfscanf) :=
  .cons (instr_b268_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b268_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b268 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b268 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 268) (instrs_b268 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf0a1 15 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b268 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 268 (b268 place_vfscanf) (instrs_b268 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b268_lockstep cm _, fun x hx => hcode x (code_b268 x hx)⟩

noncomputable def instrs_b269 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 269)) (π.pc code 815) [0x49, 0x01, 0xC5] (o_b269_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 816) [0x48, 0x83, 0x3C, 0x24, 0x00] (o_b269_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 55), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 817) [0x0F, 0x84, 0x4B, 0xF4, 0xFF, 0xFF] 1 (t_b269 π)))

theorem instrs_b269_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b269 place_vfscanf) :=
  .cons (instr_b269_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b269_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b269 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b269 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 269) (instrs_b269 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf0b0 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b269 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 269 (b269 place_vfscanf) (instrs_b269 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b269_lockstep cm _, fun x hx => hcode x (code_b269 x hx)⟩

noncomputable def instrs_b270 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 270)) (π.pc code 818) [0xE9, 0xCB, 0xFE, 0xFF, 0xFF] 1 (t_b270 π)

theorem instrs_b270_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b270 place_vfscanf) :=
  .last (last_b270 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b270 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 270) (instrs_b270 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf0be 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b270 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 270 (b270 place_vfscanf) (instrs_b270 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b270_lockstep cm _, fun x hx => hcode x (code_b270 x hx)⟩

noncomputable def instrs_b271 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 271)) (π.pc code 819) [0x85, 0xED] (o_b271_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 820) [0xB8, 0xFF, 0xFF, 0xFF, 0xFF] (o_b271_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 821) [0x0F, 0x44, 0xE8] (o_b271_2 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 822) [0xE9, 0x5B, 0xF3, 0xFF, 0xFF] 1 (t_b271 π))))

theorem instrs_b271_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b271 place_vfscanf) :=
  .cons (instr_b271_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b271_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b271_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b271 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b271 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 271) (instrs_b271 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf0c3 15 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b271 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 271 (b271 place_vfscanf) (instrs_b271 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b271_lockstep cm _, fun x hx => hcode x (code_b271 x hx)⟩

noncomputable def instrs_b272 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 272)) (π.pc code 823) [0x48, 0xC7, 0x44, 0x24, 0x18, 0x00, 0x00, 0x00, 0x00] (o_b272_0 π)
    (.last rmap%[(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 824) [0xE9, 0xA4, 0xF5, 0xFF, 0xFF] 1 (t_b272 π))

theorem instrs_b272_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b272 place_vfscanf) :=
  .cons (instr_b272_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b272 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b272 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 272) (instrs_b272 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf0d2 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b272 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 272 (b272 place_vfscanf) (instrs_b272 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b272_lockstep cm _, fun x hx => hcode x (code_b272 x hx)⟩

noncomputable def instrs_b273 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 273)) (π.pc code 825) [0x83, 0xCD, 0xFF] (o_b273_0 π)
    (.last rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 826) [0xE9, 0xC2, 0xFB, 0xFF, 0xFF] 1 (t_b273 π))

theorem instrs_b273_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b273 place_vfscanf) :=
  .cons (instr_b273_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b273 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b273 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 273) (instrs_b273 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf0e0 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b273 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 273 (b273 place_vfscanf) (instrs_b273 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b273_lockstep cm _, fun x hx => hcode x (code_b273 x hx)⟩

noncomputable def instrs_b274 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 274)) (π.pc code 827) [0x4C, 0x89, 0xFF] (o_b274_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 828) [0xE8, 0x67, 0xED, 0xFF, 0xFF] 1 (t_b274 π))

theorem instrs_b274_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b274 place_vfscanf) :=
  .cons (instr_b274_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b274 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b274 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 274) (instrs_b274 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf0e8 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b274 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 274 (b274 place_vfscanf) (instrs_b274 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b274_lockstep cm _, fun x hx => hcode x (code_b274 x hx)⟩

noncomputable def instrs_b275 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 275)) (π.pc code 829) [0xE9, 0x44, 0xF3, 0xFF, 0xFF] 1 (t_b275 π)

theorem instrs_b275_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b275 place_vfscanf) :=
  .last (last_b275 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b275 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 275) (instrs_b275 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf0f0 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b275 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 275 (b275 place_vfscanf) (instrs_b275 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b275_lockstep cm _, fun x hx => hcode x (code_b275 x hx)⟩

noncomputable def instrs_b276 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 276)) (π.pc code 830) [0xBE, 0x08, 0x00, 0x00, 0x00] (o_b276_0 π)
    (.last rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 831) [0xEB, 0x05] 1 (t_b276 π))

theorem instrs_b276_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b276 place_vfscanf) :=
  .cons (instr_b276_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b276 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b276 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 276) (instrs_b276 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf0f5 7 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b276 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 276 (b276 place_vfscanf) (instrs_b276 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b276_lockstep cm _, fun x hx => hcode x (code_b276 x hx)⟩

noncomputable def instrs_b277 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 277)) (π.pc code 832) [0xBE, 0x0A, 0x00, 0x00, 0x00] 1 (t_b277 π)

theorem instrs_b277_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b277 place_vfscanf) :=
  .last (last_b277 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b277 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 277) (instrs_b277 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf0fc 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b277 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 277 (b277 place_vfscanf) (instrs_b277 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b277_lockstep cm _, fun x hx => hcode x (code_b277 x hx)⟩

noncomputable def instrs_b278 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 278)) (π.pc code 833) [0x31, 0xD2] (o_b278_0 π)
    (.cons rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 834) [0x48, 0xC7, 0xC1, 0xFF, 0xFF, 0xFF, 0xFF] (o_b278_1 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 835) [0x4C, 0x89, 0xFF] (o_b278_2 π)
    (.last rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 836) [0xE8, 0x6E, 0x09, 0x00, 0x00] 1 (t_b278 π))))

theorem instrs_b278_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b278 place_vfscanf) :=
  .cons (instr_b278_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b278_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b278_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b278 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b278 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 278) (instrs_b278 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf101 17 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b278 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 278 (b278 place_vfscanf) (instrs_b278 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b278_lockstep cm _, fun x hx => hcode x (code_b278 x hx)⟩

noncomputable def instrs_b279 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 279)) (π.pc code 837) [0x48, 0x89, 0xC2] (o_b279_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 838) [0x49, 0x8B, 0x47, 0x08] (o_b279_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 839) [0x49, 0x2B, 0x47, 0x58] (o_b279_2 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 840) [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00] (o_b279_3 π)
    (.last rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 841) [0x0F, 0x84, 0x68, 0xF5, 0xFF, 0xFF] 1 (t_b279 π)))))

theorem instrs_b279_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b279 place_vfscanf) :=
  .cons (instr_b279_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b279_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b279_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b279_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b279 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b279 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 279) (instrs_b279 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf112 24 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b279 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 279 (b279 place_vfscanf) (instrs_b279 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b279_lockstep cm _, fun x hx => hcode x (code_b279 x hx)⟩

noncomputable def instrs_b280 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 280)) (π.pc code 842) [0x48, 0x83, 0x3C, 0x24, 0x00] (o_b280_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 843) [0x0F, 0x84, 0x64, 0xFF, 0xFF, 0xFF] 1 (t_b280 π))

theorem instrs_b280_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b280 place_vfscanf) :=
  .cons (instr_b280_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b280 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b280 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 280) (instrs_b280 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf12a 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b280 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 280 (b280 place_vfscanf) (instrs_b280 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b280_lockstep cm _, fun x hx => hcode x (code_b280 x hx)⟩

noncomputable def instrs_b281 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 281)) (π.pc code 844) [0x8B, 0x4C, 0x24, 0x14] (o_b281_0 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 845) [0x83, 0xC1, 0x02] (o_b281_1 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 846) [0x83, 0xF9, 0x05] (o_b281_2 π)
    (.last rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 847) [0x0F, 0x87, 0xF9, 0xFE, 0xFF, 0xFF] 1 (t_b281 π))))

theorem instrs_b281_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b281 place_vfscanf) :=
  .cons (instr_b281_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b281_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b281_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b281 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b281 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 281) (instrs_b281 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf135 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b281 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 281 (b281 place_vfscanf) (instrs_b281 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b281_lockstep cm _, fun x hx => hcode x (code_b281 x hx)⟩

noncomputable def instrs_b282 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 282)) (π.pc code 848) [0x48, 0x8D, 0x35, 0xF4, 0x47, 0x00, 0x00] (o_b282_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 849) [0x48, 0x63, 0x0C, 0x8E] (o_b282_1 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 850) [0x48, 0x01, 0xF1] (o_b282_2 π)
    (.last rmap%[(0, 0), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 851) [0xFF, 0xE1] 1 (t_b282 π))))

theorem instrs_b282_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b282 place_vfscanf) :=
  .cons (instr_b282_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b282_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b282_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b282 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b282 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 282) (instrs_b282 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf145 16 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b282 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 282 (b282 place_vfscanf) (instrs_b282 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b282_lockstep cm _, fun x hx => hcode x (code_b282 x hx)⟩

noncomputable def instrs_b283 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 283)) (π.pc code 852) [0x85, 0xED] (o_b283_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 853) [0x0F, 0x85, 0x41, 0xF5, 0xFF, 0xFF] 1 (t_b283 π))

theorem instrs_b283_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b283 place_vfscanf) :=
  .cons (instr_b283_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b283 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b283 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 283) (instrs_b283 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf155 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b283 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 283 (b283 place_vfscanf) (instrs_b283 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b283_lockstep cm _, fun x hx => hcode x (code_b283 x hx)⟩

noncomputable def instrs_b284 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 284)) (π.pc code 854) [0x83, 0xCD, 0xFF] (o_b284_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 855) [0xE9, 0x39, 0xF5, 0xFF, 0xFF] 1 (t_b284 π))

theorem instrs_b284_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b284 place_vfscanf) :=
  .cons (instr_b284_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b284 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b284 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 284) (instrs_b284 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf15d 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b284 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 284 (b284 place_vfscanf) (instrs_b284 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b284_lockstep cm _, fun x hx => hcode x (code_b284 x hx)⟩

noncomputable def instrs_b285 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 285)) (π.pc code 856) [0x31, 0xD2] (o_b285_0 π)
    (.cons rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 857) [0x48, 0xC7, 0xC1, 0xFF, 0xFF, 0xFF, 0xFF] (o_b285_1 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 858) [0x31, 0xF6] (o_b285_2 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 859) [0x4C, 0x89, 0xFF] (o_b285_3 π)
    (.last rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 860) [0xE8, 0x08, 0x09, 0x00, 0x00] 1 (t_b285 π)))))

theorem instrs_b285_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b285 place_vfscanf) :=
  .cons (instr_b285_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b285_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b285_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b285_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b285 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b285 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 285) (instrs_b285 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf165 19 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b285 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 285 (b285 place_vfscanf) (instrs_b285 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b285_lockstep cm _, fun x hx => hcode x (code_b285 x hx)⟩

noncomputable def instrs_b286 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 286)) (π.pc code 861) [0x48, 0x89, 0xC2] (o_b286_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 862) [0x49, 0x8B, 0x47, 0x08] (o_b286_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 863) [0x49, 0x2B, 0x47, 0x58] (o_b286_2 π)
    (.cons rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 864) [0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00] (o_b286_3 π)
    (.last rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 865) [0x0F, 0x84, 0x02, 0xF5, 0xFF, 0xFF] 1 (t_b286 π)))))

theorem instrs_b286_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b286 place_vfscanf) :=
  .cons (instr_b286_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b286_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b286_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b286_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b286 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b286 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 286) (instrs_b286 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf178 24 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b286 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 286 (b286 place_vfscanf) (instrs_b286 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b286_lockstep cm _, fun x hx => hcode x (code_b286 x hx)⟩

noncomputable def instrs_b287 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 287)) (π.pc code 866) [0xEB, 0x98] 1 (t_b287 π)

theorem instrs_b287_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_vfscanf ctx (ir place_vfscanf)) blockCode (instrs_b287 place_vfscanf) :=
  .last (last_b287 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b287 : ∀ x ∈ codeRange (place_vfscanf.blockAddr code 287) (instrs_b287 place_vfscanf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xf190 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b287 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 287 (b287 place_vfscanf) (instrs_b287 place_vfscanf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b287_lockstep cm _, fun x hx => hcode x (code_b287 x hx)⟩

noncomputable def instrs_from287 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  [instrs_b287 place_vfscanf]

theorem blocks_from287 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 287 instrs_from287 :=
  .cons (by kernel_rfl) (block_b287 cm hcode) (.nil (blocks_past place_vfscanf))

noncomputable def instrs_from286 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b286 place_vfscanf :: instrs_from287

theorem blocks_from286 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 286 instrs_from286 :=
  .cons (by kernel_rfl) (block_b286 cm hcode) (blocks_from287 cm hcode)

noncomputable def instrs_from285 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b285 place_vfscanf :: instrs_from286

theorem blocks_from285 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 285 instrs_from285 :=
  .cons (by kernel_rfl) (block_b285 cm hcode) (blocks_from286 cm hcode)

noncomputable def instrs_from284 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b284 place_vfscanf :: instrs_from285

theorem blocks_from284 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 284 instrs_from284 :=
  .cons (by kernel_rfl) (block_b284 cm hcode) (blocks_from285 cm hcode)

noncomputable def instrs_from283 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b283 place_vfscanf :: instrs_from284

theorem blocks_from283 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 283 instrs_from283 :=
  .cons (by kernel_rfl) (block_b283 cm hcode) (blocks_from284 cm hcode)

noncomputable def instrs_from282 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b282 place_vfscanf :: instrs_from283

theorem blocks_from282 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 282 instrs_from282 :=
  .cons (by kernel_rfl) (block_b282 cm hcode) (blocks_from283 cm hcode)

noncomputable def instrs_from281 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b281 place_vfscanf :: instrs_from282

theorem blocks_from281 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 281 instrs_from281 :=
  .cons (by kernel_rfl) (block_b281 cm hcode) (blocks_from282 cm hcode)

noncomputable def instrs_from280 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b280 place_vfscanf :: instrs_from281

theorem blocks_from280 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 280 instrs_from280 :=
  .cons (by kernel_rfl) (block_b280 cm hcode) (blocks_from281 cm hcode)

noncomputable def instrs_from279 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b279 place_vfscanf :: instrs_from280

theorem blocks_from279 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 279 instrs_from279 :=
  .cons (by kernel_rfl) (block_b279 cm hcode) (blocks_from280 cm hcode)

noncomputable def instrs_from278 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b278 place_vfscanf :: instrs_from279

theorem blocks_from278 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 278 instrs_from278 :=
  .cons (by kernel_rfl) (block_b278 cm hcode) (blocks_from279 cm hcode)

noncomputable def instrs_from277 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b277 place_vfscanf :: instrs_from278

theorem blocks_from277 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 277 instrs_from277 :=
  .cons (by kernel_rfl) (block_b277 cm hcode) (blocks_from278 cm hcode)

noncomputable def instrs_from276 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b276 place_vfscanf :: instrs_from277

theorem blocks_from276 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 276 instrs_from276 :=
  .cons (by kernel_rfl) (block_b276 cm hcode) (blocks_from277 cm hcode)

noncomputable def instrs_from275 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b275 place_vfscanf :: instrs_from276

theorem blocks_from275 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 275 instrs_from275 :=
  .cons (by kernel_rfl) (block_b275 cm hcode) (blocks_from276 cm hcode)

noncomputable def instrs_from274 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b274 place_vfscanf :: instrs_from275

theorem blocks_from274 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 274 instrs_from274 :=
  .cons (by kernel_rfl) (block_b274 cm hcode) (blocks_from275 cm hcode)

noncomputable def instrs_from273 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b273 place_vfscanf :: instrs_from274

theorem blocks_from273 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 273 instrs_from273 :=
  .cons (by kernel_rfl) (block_b273 cm hcode) (blocks_from274 cm hcode)

noncomputable def instrs_from272 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b272 place_vfscanf :: instrs_from273

theorem blocks_from272 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 272 instrs_from272 :=
  .cons (by kernel_rfl) (block_b272 cm hcode) (blocks_from273 cm hcode)

noncomputable def instrs_from271 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b271 place_vfscanf :: instrs_from272

theorem blocks_from271 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 271 instrs_from271 :=
  .cons (by kernel_rfl) (block_b271 cm hcode) (blocks_from272 cm hcode)

noncomputable def instrs_from270 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b270 place_vfscanf :: instrs_from271

theorem blocks_from270 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 270 instrs_from270 :=
  .cons (by kernel_rfl) (block_b270 cm hcode) (blocks_from271 cm hcode)

noncomputable def instrs_from269 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b269 place_vfscanf :: instrs_from270

theorem blocks_from269 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 269 instrs_from269 :=
  .cons (by kernel_rfl) (block_b269 cm hcode) (blocks_from270 cm hcode)

noncomputable def instrs_from268 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b268 place_vfscanf :: instrs_from269

theorem blocks_from268 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 268 instrs_from268 :=
  .cons (by kernel_rfl) (block_b268 cm hcode) (blocks_from269 cm hcode)

noncomputable def instrs_from267 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b267 place_vfscanf :: instrs_from268

theorem blocks_from267 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 267 instrs_from267 :=
  .cons (by kernel_rfl) (block_b267 cm hcode) (blocks_from268 cm hcode)

noncomputable def instrs_from266 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b266 place_vfscanf :: instrs_from267

theorem blocks_from266 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 266 instrs_from266 :=
  .cons (by kernel_rfl) (block_b266 cm hcode) (blocks_from267 cm hcode)

noncomputable def instrs_from265 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b265 place_vfscanf :: instrs_from266

theorem blocks_from265 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 265 instrs_from265 :=
  .cons (by kernel_rfl) (block_b265 cm hcode) (blocks_from266 cm hcode)

noncomputable def instrs_from264 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b264 place_vfscanf :: instrs_from265

theorem blocks_from264 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 264 instrs_from264 :=
  .cons (by kernel_rfl) (block_b264 cm hcode) (blocks_from265 cm hcode)

noncomputable def instrs_from263 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b263 place_vfscanf :: instrs_from264

theorem blocks_from263 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 263 instrs_from263 :=
  .cons (by kernel_rfl) (block_b263 cm hcode) (blocks_from264 cm hcode)

noncomputable def instrs_from262 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b262 place_vfscanf :: instrs_from263

theorem blocks_from262 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 262 instrs_from262 :=
  .cons (by kernel_rfl) (block_b262 cm hcode) (blocks_from263 cm hcode)

noncomputable def instrs_from261 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b261 place_vfscanf :: instrs_from262

theorem blocks_from261 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 261 instrs_from261 :=
  .cons (by kernel_rfl) (block_b261 cm hcode) (blocks_from262 cm hcode)

noncomputable def instrs_from260 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b260 place_vfscanf :: instrs_from261

theorem blocks_from260 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 260 instrs_from260 :=
  .cons (by kernel_rfl) (block_b260 cm hcode) (blocks_from261 cm hcode)

noncomputable def instrs_from259 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b259 place_vfscanf :: instrs_from260

theorem blocks_from259 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 259 instrs_from259 :=
  .cons (by kernel_rfl) (block_b259 cm hcode) (blocks_from260 cm hcode)

noncomputable def instrs_from258 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b258 place_vfscanf :: instrs_from259

theorem blocks_from258 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 258 instrs_from258 :=
  .cons (by kernel_rfl) (block_b258 cm hcode) (blocks_from259 cm hcode)

noncomputable def instrs_from257 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b257 place_vfscanf :: instrs_from258

theorem blocks_from257 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 257 instrs_from257 :=
  .cons (by kernel_rfl) (block_b257 cm hcode) (blocks_from258 cm hcode)

noncomputable def instrs_from256 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b256 place_vfscanf :: instrs_from257

theorem blocks_from256 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 256 instrs_from256 :=
  .cons (by kernel_rfl) (block_b256 cm hcode) (blocks_from257 cm hcode)

noncomputable def instrs_from255 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b255 place_vfscanf :: instrs_from256

theorem blocks_from255 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 255 instrs_from255 :=
  .cons (by kernel_rfl) (block_b255 cm hcode) (blocks_from256 cm hcode)

noncomputable def instrs_from254 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b254 place_vfscanf :: instrs_from255

theorem blocks_from254 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 254 instrs_from254 :=
  .cons (by kernel_rfl) (block_b254 cm hcode) (blocks_from255 cm hcode)

noncomputable def instrs_from253 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b253 place_vfscanf :: instrs_from254

theorem blocks_from253 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 253 instrs_from253 :=
  .cons (by kernel_rfl) (block_b253 cm hcode) (blocks_from254 cm hcode)

noncomputable def instrs_from252 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b252 place_vfscanf :: instrs_from253

theorem blocks_from252 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 252 instrs_from252 :=
  .cons (by kernel_rfl) (block_b252 cm hcode) (blocks_from253 cm hcode)

noncomputable def instrs_from251 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b251 place_vfscanf :: instrs_from252

theorem blocks_from251 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 251 instrs_from251 :=
  .cons (by kernel_rfl) (block_b251 cm hcode) (blocks_from252 cm hcode)

noncomputable def instrs_from250 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b250 place_vfscanf :: instrs_from251

theorem blocks_from250 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 250 instrs_from250 :=
  .cons (by kernel_rfl) (block_b250 cm hcode) (blocks_from251 cm hcode)

noncomputable def instrs_from249 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b249 place_vfscanf :: instrs_from250

theorem blocks_from249 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 249 instrs_from249 :=
  .cons (by kernel_rfl) (block_b249 cm hcode) (blocks_from250 cm hcode)

noncomputable def instrs_from248 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b248 place_vfscanf :: instrs_from249

theorem blocks_from248 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 248 instrs_from248 :=
  .cons (by kernel_rfl) (block_b248 cm hcode) (blocks_from249 cm hcode)

noncomputable def instrs_from247 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b247 place_vfscanf :: instrs_from248

theorem blocks_from247 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 247 instrs_from247 :=
  .cons (by kernel_rfl) (block_b247 cm hcode) (blocks_from248 cm hcode)

noncomputable def instrs_from246 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b246 place_vfscanf :: instrs_from247

theorem blocks_from246 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 246 instrs_from246 :=
  .cons (by kernel_rfl) (block_b246 cm hcode) (blocks_from247 cm hcode)

noncomputable def instrs_from245 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b245 place_vfscanf :: instrs_from246

theorem blocks_from245 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 245 instrs_from245 :=
  .cons (by kernel_rfl) (block_b245 cm hcode) (blocks_from246 cm hcode)

noncomputable def instrs_from244 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b244 place_vfscanf :: instrs_from245

theorem blocks_from244 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 244 instrs_from244 :=
  .cons (by kernel_rfl) (block_b244 cm hcode) (blocks_from245 cm hcode)

noncomputable def instrs_from243 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b243 place_vfscanf :: instrs_from244

theorem blocks_from243 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 243 instrs_from243 :=
  .cons (by kernel_rfl) (block_b243 cm hcode) (blocks_from244 cm hcode)

noncomputable def instrs_from242 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b242 place_vfscanf :: instrs_from243

theorem blocks_from242 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 242 instrs_from242 :=
  .cons (by kernel_rfl) (block_b242 cm hcode) (blocks_from243 cm hcode)

noncomputable def instrs_from241 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b241 place_vfscanf :: instrs_from242

theorem blocks_from241 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 241 instrs_from241 :=
  .cons (by kernel_rfl) (block_b241 cm hcode) (blocks_from242 cm hcode)

noncomputable def instrs_from240 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b240 place_vfscanf :: instrs_from241

theorem blocks_from240 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 240 instrs_from240 :=
  .cons (by kernel_rfl) (block_b240 cm hcode) (blocks_from241 cm hcode)

noncomputable def instrs_from239 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b239 place_vfscanf :: instrs_from240

theorem blocks_from239 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 239 instrs_from239 :=
  .cons (by kernel_rfl) (block_b239 cm hcode) (blocks_from240 cm hcode)

noncomputable def instrs_from238 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b238 place_vfscanf :: instrs_from239

theorem blocks_from238 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 238 instrs_from238 :=
  .cons (by kernel_rfl) (block_b238 cm hcode) (blocks_from239 cm hcode)

noncomputable def instrs_from237 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b237 place_vfscanf :: instrs_from238

theorem blocks_from237 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 237 instrs_from237 :=
  .cons (by kernel_rfl) (block_b237 cm hcode) (blocks_from238 cm hcode)

noncomputable def instrs_from236 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b236 place_vfscanf :: instrs_from237

theorem blocks_from236 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 236 instrs_from236 :=
  .cons (by kernel_rfl) (block_b236 cm hcode) (blocks_from237 cm hcode)

noncomputable def instrs_from235 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b235 place_vfscanf :: instrs_from236

theorem blocks_from235 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 235 instrs_from235 :=
  .cons (by kernel_rfl) (block_b235 cm hcode) (blocks_from236 cm hcode)

noncomputable def instrs_from234 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b234 place_vfscanf :: instrs_from235

theorem blocks_from234 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 234 instrs_from234 :=
  .cons (by kernel_rfl) (block_b234 cm hcode) (blocks_from235 cm hcode)

noncomputable def instrs_from233 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b233 place_vfscanf :: instrs_from234

theorem blocks_from233 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 233 instrs_from233 :=
  .cons (by kernel_rfl) (block_b233 cm hcode) (blocks_from234 cm hcode)

noncomputable def instrs_from232 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b232 place_vfscanf :: instrs_from233

theorem blocks_from232 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 232 instrs_from232 :=
  .cons (by kernel_rfl) (block_b232 cm hcode) (blocks_from233 cm hcode)

noncomputable def instrs_from231 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b231 place_vfscanf :: instrs_from232

theorem blocks_from231 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 231 instrs_from231 :=
  .cons (by kernel_rfl) (block_b231 cm hcode) (blocks_from232 cm hcode)

noncomputable def instrs_from230 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b230 place_vfscanf :: instrs_from231

theorem blocks_from230 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 230 instrs_from230 :=
  .cons (by kernel_rfl) (block_b230 cm hcode) (blocks_from231 cm hcode)

noncomputable def instrs_from229 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b229 place_vfscanf :: instrs_from230

theorem blocks_from229 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 229 instrs_from229 :=
  .cons (by kernel_rfl) (block_b229 cm hcode) (blocks_from230 cm hcode)

noncomputable def instrs_from228 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b228 place_vfscanf :: instrs_from229

theorem blocks_from228 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 228 instrs_from228 :=
  .cons (by kernel_rfl) (block_b228 cm hcode) (blocks_from229 cm hcode)

noncomputable def instrs_from227 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b227 place_vfscanf :: instrs_from228

theorem blocks_from227 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 227 instrs_from227 :=
  .cons (by kernel_rfl) (block_b227 cm hcode) (blocks_from228 cm hcode)

noncomputable def instrs_from226 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b226 place_vfscanf :: instrs_from227

theorem blocks_from226 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 226 instrs_from226 :=
  .cons (by kernel_rfl) (block_b226 cm hcode) (blocks_from227 cm hcode)

noncomputable def instrs_from225 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b225 place_vfscanf :: instrs_from226

theorem blocks_from225 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 225 instrs_from225 :=
  .cons (by kernel_rfl) (block_b225 cm hcode) (blocks_from226 cm hcode)

noncomputable def instrs_from224 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b224 place_vfscanf :: instrs_from225

theorem blocks_from224 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 224 instrs_from224 :=
  .cons (by kernel_rfl) (block_b224 cm hcode) (blocks_from225 cm hcode)

noncomputable def instrs_from223 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b223 place_vfscanf :: instrs_from224

theorem blocks_from223 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 223 instrs_from223 :=
  .cons (by kernel_rfl) (block_b223 cm hcode) (blocks_from224 cm hcode)

noncomputable def instrs_from222 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b222 place_vfscanf :: instrs_from223

theorem blocks_from222 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 222 instrs_from222 :=
  .cons (by kernel_rfl) (block_b222 cm hcode) (blocks_from223 cm hcode)

noncomputable def instrs_from221 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b221 place_vfscanf :: instrs_from222

theorem blocks_from221 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 221 instrs_from221 :=
  .cons (by kernel_rfl) (block_b221 cm hcode) (blocks_from222 cm hcode)

noncomputable def instrs_from220 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b220 place_vfscanf :: instrs_from221

theorem blocks_from220 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 220 instrs_from220 :=
  .cons (by kernel_rfl) (block_b220 cm hcode) (blocks_from221 cm hcode)

noncomputable def instrs_from219 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b219 place_vfscanf :: instrs_from220

theorem blocks_from219 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 219 instrs_from219 :=
  .cons (by kernel_rfl) (block_b219 cm hcode) (blocks_from220 cm hcode)

noncomputable def instrs_from218 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b218 place_vfscanf :: instrs_from219

theorem blocks_from218 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 218 instrs_from218 :=
  .cons (by kernel_rfl) (block_b218 cm hcode) (blocks_from219 cm hcode)

noncomputable def instrs_from217 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b217 place_vfscanf :: instrs_from218

theorem blocks_from217 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 217 instrs_from217 :=
  .cons (by kernel_rfl) (block_b217 cm hcode) (blocks_from218 cm hcode)

noncomputable def instrs_from216 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b216 place_vfscanf :: instrs_from217

theorem blocks_from216 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 216 instrs_from216 :=
  .cons (by kernel_rfl) (block_b216 cm hcode) (blocks_from217 cm hcode)

noncomputable def instrs_from215 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b215 place_vfscanf :: instrs_from216

theorem blocks_from215 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 215 instrs_from215 :=
  .cons (by kernel_rfl) (block_b215 cm hcode) (blocks_from216 cm hcode)

noncomputable def instrs_from214 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b214 place_vfscanf :: instrs_from215

theorem blocks_from214 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 214 instrs_from214 :=
  .cons (by kernel_rfl) (block_b214 cm hcode) (blocks_from215 cm hcode)

noncomputable def instrs_from213 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b213 place_vfscanf :: instrs_from214

theorem blocks_from213 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 213 instrs_from213 :=
  .cons (by kernel_rfl) (block_b213 cm hcode) (blocks_from214 cm hcode)

noncomputable def instrs_from212 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b212 place_vfscanf :: instrs_from213

theorem blocks_from212 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 212 instrs_from212 :=
  .cons (by kernel_rfl) (block_b212 cm hcode) (blocks_from213 cm hcode)

noncomputable def instrs_from211 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b211 place_vfscanf :: instrs_from212

theorem blocks_from211 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 211 instrs_from211 :=
  .cons (by kernel_rfl) (block_b211 cm hcode) (blocks_from212 cm hcode)

noncomputable def instrs_from210 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b210 place_vfscanf :: instrs_from211

theorem blocks_from210 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 210 instrs_from210 :=
  .cons (by kernel_rfl) (block_b210 cm hcode) (blocks_from211 cm hcode)

noncomputable def instrs_from209 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b209 place_vfscanf :: instrs_from210

theorem blocks_from209 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 209 instrs_from209 :=
  .cons (by kernel_rfl) (block_b209 cm hcode) (blocks_from210 cm hcode)

noncomputable def instrs_from208 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b208 place_vfscanf :: instrs_from209

theorem blocks_from208 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 208 instrs_from208 :=
  .cons (by kernel_rfl) (block_b208 cm hcode) (blocks_from209 cm hcode)

noncomputable def instrs_from207 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b207 place_vfscanf :: instrs_from208

theorem blocks_from207 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 207 instrs_from207 :=
  .cons (by kernel_rfl) (block_b207 cm hcode) (blocks_from208 cm hcode)

noncomputable def instrs_from206 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b206 place_vfscanf :: instrs_from207

theorem blocks_from206 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 206 instrs_from206 :=
  .cons (by kernel_rfl) (block_b206 cm hcode) (blocks_from207 cm hcode)

noncomputable def instrs_from205 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b205 place_vfscanf :: instrs_from206

theorem blocks_from205 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 205 instrs_from205 :=
  .cons (by kernel_rfl) (block_b205 cm hcode) (blocks_from206 cm hcode)

noncomputable def instrs_from204 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b204 place_vfscanf :: instrs_from205

theorem blocks_from204 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 204 instrs_from204 :=
  .cons (by kernel_rfl) (block_b204 cm hcode) (blocks_from205 cm hcode)

noncomputable def instrs_from203 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b203 place_vfscanf :: instrs_from204

theorem blocks_from203 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 203 instrs_from203 :=
  .cons (by kernel_rfl) (block_b203 cm hcode) (blocks_from204 cm hcode)

noncomputable def instrs_from202 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b202 place_vfscanf :: instrs_from203

theorem blocks_from202 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 202 instrs_from202 :=
  .cons (by kernel_rfl) (block_b202 cm hcode) (blocks_from203 cm hcode)

noncomputable def instrs_from201 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b201 place_vfscanf :: instrs_from202

theorem blocks_from201 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 201 instrs_from201 :=
  .cons (by kernel_rfl) (block_b201 cm hcode) (blocks_from202 cm hcode)

noncomputable def instrs_from200 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b200 place_vfscanf :: instrs_from201

theorem blocks_from200 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 200 instrs_from200 :=
  .cons (by kernel_rfl) (block_b200 cm hcode) (blocks_from201 cm hcode)

noncomputable def instrs_from199 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b199 place_vfscanf :: instrs_from200

theorem blocks_from199 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 199 instrs_from199 :=
  .cons (by kernel_rfl) (block_b199 cm hcode) (blocks_from200 cm hcode)

noncomputable def instrs_from198 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b198 place_vfscanf :: instrs_from199

theorem blocks_from198 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 198 instrs_from198 :=
  .cons (by kernel_rfl) (block_b198 cm hcode) (blocks_from199 cm hcode)

noncomputable def instrs_from197 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b197 place_vfscanf :: instrs_from198

theorem blocks_from197 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 197 instrs_from197 :=
  .cons (by kernel_rfl) (block_b197 cm hcode) (blocks_from198 cm hcode)

noncomputable def instrs_from196 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b196 place_vfscanf :: instrs_from197

theorem blocks_from196 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 196 instrs_from196 :=
  .cons (by kernel_rfl) (block_b196 cm hcode) (blocks_from197 cm hcode)

noncomputable def instrs_from195 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b195 place_vfscanf :: instrs_from196

theorem blocks_from195 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 195 instrs_from195 :=
  .cons (by kernel_rfl) (block_b195 cm hcode) (blocks_from196 cm hcode)

noncomputable def instrs_from194 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b194 place_vfscanf :: instrs_from195

theorem blocks_from194 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 194 instrs_from194 :=
  .cons (by kernel_rfl) (block_b194 cm hcode) (blocks_from195 cm hcode)

noncomputable def instrs_from193 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b193 place_vfscanf :: instrs_from194

theorem blocks_from193 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 193 instrs_from193 :=
  .cons (by kernel_rfl) (block_b193 cm hcode) (blocks_from194 cm hcode)

noncomputable def instrs_from192 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b192 place_vfscanf :: instrs_from193

theorem blocks_from192 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 192 instrs_from192 :=
  .cons (by kernel_rfl) (block_b192 cm hcode) (blocks_from193 cm hcode)

noncomputable def instrs_from191 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b191 place_vfscanf :: instrs_from192

theorem blocks_from191 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 191 instrs_from191 :=
  .cons (by kernel_rfl) (block_b191 cm hcode) (blocks_from192 cm hcode)

noncomputable def instrs_from190 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b190 place_vfscanf :: instrs_from191

theorem blocks_from190 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 190 instrs_from190 :=
  .cons (by kernel_rfl) (block_b190 cm hcode) (blocks_from191 cm hcode)

noncomputable def instrs_from189 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b189 place_vfscanf :: instrs_from190

theorem blocks_from189 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 189 instrs_from189 :=
  .cons (by kernel_rfl) (block_b189 cm hcode) (blocks_from190 cm hcode)

noncomputable def instrs_from188 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b188 place_vfscanf :: instrs_from189

theorem blocks_from188 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 188 instrs_from188 :=
  .cons (by kernel_rfl) (block_b188 cm hcode) (blocks_from189 cm hcode)

noncomputable def instrs_from187 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b187 place_vfscanf :: instrs_from188

theorem blocks_from187 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 187 instrs_from187 :=
  .cons (by kernel_rfl) (block_b187 cm hcode) (blocks_from188 cm hcode)

noncomputable def instrs_from186 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b186 place_vfscanf :: instrs_from187

theorem blocks_from186 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 186 instrs_from186 :=
  .cons (by kernel_rfl) (block_b186 cm hcode) (blocks_from187 cm hcode)

noncomputable def instrs_from185 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b185 place_vfscanf :: instrs_from186

theorem blocks_from185 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 185 instrs_from185 :=
  .cons (by kernel_rfl) (block_b185 cm hcode) (blocks_from186 cm hcode)

noncomputable def instrs_from184 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b184 place_vfscanf :: instrs_from185

theorem blocks_from184 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 184 instrs_from184 :=
  .cons (by kernel_rfl) (block_b184 cm hcode) (blocks_from185 cm hcode)

noncomputable def instrs_from183 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b183 place_vfscanf :: instrs_from184

theorem blocks_from183 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 183 instrs_from183 :=
  .cons (by kernel_rfl) (block_b183 cm hcode) (blocks_from184 cm hcode)

noncomputable def instrs_from182 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b182 place_vfscanf :: instrs_from183

theorem blocks_from182 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 182 instrs_from182 :=
  .cons (by kernel_rfl) (block_b182 cm hcode) (blocks_from183 cm hcode)

noncomputable def instrs_from181 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b181 place_vfscanf :: instrs_from182

theorem blocks_from181 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 181 instrs_from181 :=
  .cons (by kernel_rfl) (block_b181 cm hcode) (blocks_from182 cm hcode)

noncomputable def instrs_from180 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b180 place_vfscanf :: instrs_from181

theorem blocks_from180 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 180 instrs_from180 :=
  .cons (by kernel_rfl) (block_b180 cm hcode) (blocks_from181 cm hcode)

noncomputable def instrs_from179 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b179 place_vfscanf :: instrs_from180

theorem blocks_from179 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 179 instrs_from179 :=
  .cons (by kernel_rfl) (block_b179 cm hcode) (blocks_from180 cm hcode)

noncomputable def instrs_from178 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b178 place_vfscanf :: instrs_from179

theorem blocks_from178 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 178 instrs_from178 :=
  .cons (by kernel_rfl) (block_b178 cm hcode) (blocks_from179 cm hcode)

noncomputable def instrs_from177 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b177 place_vfscanf :: instrs_from178

theorem blocks_from177 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 177 instrs_from177 :=
  .cons (by kernel_rfl) (block_b177 cm hcode) (blocks_from178 cm hcode)

noncomputable def instrs_from176 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b176 place_vfscanf :: instrs_from177

theorem blocks_from176 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 176 instrs_from176 :=
  .cons (by kernel_rfl) (block_b176 cm hcode) (blocks_from177 cm hcode)

noncomputable def instrs_from175 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b175 place_vfscanf :: instrs_from176

theorem blocks_from175 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 175 instrs_from175 :=
  .cons (by kernel_rfl) (block_b175 cm hcode) (blocks_from176 cm hcode)

noncomputable def instrs_from174 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b174 place_vfscanf :: instrs_from175

theorem blocks_from174 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 174 instrs_from174 :=
  .cons (by kernel_rfl) (block_b174 cm hcode) (blocks_from175 cm hcode)

noncomputable def instrs_from173 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b173 place_vfscanf :: instrs_from174

theorem blocks_from173 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 173 instrs_from173 :=
  .cons (by kernel_rfl) (block_b173 cm hcode) (blocks_from174 cm hcode)

noncomputable def instrs_from172 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b172 place_vfscanf :: instrs_from173

theorem blocks_from172 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 172 instrs_from172 :=
  .cons (by kernel_rfl) (block_b172 cm hcode) (blocks_from173 cm hcode)

noncomputable def instrs_from171 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b171 place_vfscanf :: instrs_from172

theorem blocks_from171 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 171 instrs_from171 :=
  .cons (by kernel_rfl) (block_b171 cm hcode) (blocks_from172 cm hcode)

noncomputable def instrs_from170 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b170 place_vfscanf :: instrs_from171

theorem blocks_from170 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 170 instrs_from170 :=
  .cons (by kernel_rfl) (block_b170 cm hcode) (blocks_from171 cm hcode)

noncomputable def instrs_from169 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b169 place_vfscanf :: instrs_from170

theorem blocks_from169 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 169 instrs_from169 :=
  .cons (by kernel_rfl) (block_b169 cm hcode) (blocks_from170 cm hcode)

noncomputable def instrs_from168 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b168 place_vfscanf :: instrs_from169

theorem blocks_from168 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 168 instrs_from168 :=
  .cons (by kernel_rfl) (block_b168 cm hcode) (blocks_from169 cm hcode)

noncomputable def instrs_from167 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b167 place_vfscanf :: instrs_from168

theorem blocks_from167 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 167 instrs_from167 :=
  .cons (by kernel_rfl) (block_b167 cm hcode) (blocks_from168 cm hcode)

noncomputable def instrs_from166 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b166 place_vfscanf :: instrs_from167

theorem blocks_from166 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 166 instrs_from166 :=
  .cons (by kernel_rfl) (block_b166 cm hcode) (blocks_from167 cm hcode)

noncomputable def instrs_from165 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b165 place_vfscanf :: instrs_from166

theorem blocks_from165 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 165 instrs_from165 :=
  .cons (by kernel_rfl) (block_b165 cm hcode) (blocks_from166 cm hcode)

noncomputable def instrs_from164 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b164 place_vfscanf :: instrs_from165

theorem blocks_from164 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 164 instrs_from164 :=
  .cons (by kernel_rfl) (block_b164 cm hcode) (blocks_from165 cm hcode)

noncomputable def instrs_from163 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b163 place_vfscanf :: instrs_from164

theorem blocks_from163 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 163 instrs_from163 :=
  .cons (by kernel_rfl) (block_b163 cm hcode) (blocks_from164 cm hcode)

noncomputable def instrs_from162 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b162 place_vfscanf :: instrs_from163

theorem blocks_from162 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 162 instrs_from162 :=
  .cons (by kernel_rfl) (block_b162 cm hcode) (blocks_from163 cm hcode)

noncomputable def instrs_from161 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b161 place_vfscanf :: instrs_from162

theorem blocks_from161 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 161 instrs_from161 :=
  .cons (by kernel_rfl) (block_b161 cm hcode) (blocks_from162 cm hcode)

noncomputable def instrs_from160 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b160 place_vfscanf :: instrs_from161

theorem blocks_from160 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 160 instrs_from160 :=
  .cons (by kernel_rfl) (block_b160 cm hcode) (blocks_from161 cm hcode)

noncomputable def instrs_from159 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b159 place_vfscanf :: instrs_from160

theorem blocks_from159 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 159 instrs_from159 :=
  .cons (by kernel_rfl) (block_b159 cm hcode) (blocks_from160 cm hcode)

noncomputable def instrs_from158 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b158 place_vfscanf :: instrs_from159

theorem blocks_from158 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 158 instrs_from158 :=
  .cons (by kernel_rfl) (block_b158 cm hcode) (blocks_from159 cm hcode)

noncomputable def instrs_from157 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b157 place_vfscanf :: instrs_from158

theorem blocks_from157 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 157 instrs_from157 :=
  .cons (by kernel_rfl) (block_b157 cm hcode) (blocks_from158 cm hcode)

noncomputable def instrs_from156 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b156 place_vfscanf :: instrs_from157

theorem blocks_from156 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 156 instrs_from156 :=
  .cons (by kernel_rfl) (block_b156 cm hcode) (blocks_from157 cm hcode)

noncomputable def instrs_from155 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b155 place_vfscanf :: instrs_from156

theorem blocks_from155 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 155 instrs_from155 :=
  .cons (by kernel_rfl) (block_b155 cm hcode) (blocks_from156 cm hcode)

noncomputable def instrs_from154 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b154 place_vfscanf :: instrs_from155

theorem blocks_from154 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 154 instrs_from154 :=
  .cons (by kernel_rfl) (block_b154 cm hcode) (blocks_from155 cm hcode)

noncomputable def instrs_from153 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b153 place_vfscanf :: instrs_from154

theorem blocks_from153 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 153 instrs_from153 :=
  .cons (by kernel_rfl) (block_b153 cm hcode) (blocks_from154 cm hcode)

noncomputable def instrs_from152 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b152 place_vfscanf :: instrs_from153

theorem blocks_from152 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 152 instrs_from152 :=
  .cons (by kernel_rfl) (block_b152 cm hcode) (blocks_from153 cm hcode)

noncomputable def instrs_from151 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b151 place_vfscanf :: instrs_from152

theorem blocks_from151 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 151 instrs_from151 :=
  .cons (by kernel_rfl) (block_b151 cm hcode) (blocks_from152 cm hcode)

noncomputable def instrs_from150 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b150 place_vfscanf :: instrs_from151

theorem blocks_from150 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 150 instrs_from150 :=
  .cons (by kernel_rfl) (block_b150 cm hcode) (blocks_from151 cm hcode)

noncomputable def instrs_from149 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b149 place_vfscanf :: instrs_from150

theorem blocks_from149 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 149 instrs_from149 :=
  .cons (by kernel_rfl) (block_b149 cm hcode) (blocks_from150 cm hcode)

noncomputable def instrs_from148 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b148 place_vfscanf :: instrs_from149

theorem blocks_from148 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 148 instrs_from148 :=
  .cons (by kernel_rfl) (block_b148 cm hcode) (blocks_from149 cm hcode)

noncomputable def instrs_from147 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b147 place_vfscanf :: instrs_from148

theorem blocks_from147 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 147 instrs_from147 :=
  .cons (by kernel_rfl) (block_b147 cm hcode) (blocks_from148 cm hcode)

noncomputable def instrs_from146 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b146 place_vfscanf :: instrs_from147

theorem blocks_from146 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 146 instrs_from146 :=
  .cons (by kernel_rfl) (block_b146 cm hcode) (blocks_from147 cm hcode)

noncomputable def instrs_from145 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b145 place_vfscanf :: instrs_from146

theorem blocks_from145 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 145 instrs_from145 :=
  .cons (by kernel_rfl) (block_b145 cm hcode) (blocks_from146 cm hcode)

noncomputable def instrs_from144 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b144 place_vfscanf :: instrs_from145

theorem blocks_from144 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 144 instrs_from144 :=
  .cons (by kernel_rfl) (block_b144 cm hcode) (blocks_from145 cm hcode)

noncomputable def instrs_from143 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b143 place_vfscanf :: instrs_from144

theorem blocks_from143 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 143 instrs_from143 :=
  .cons (by kernel_rfl) (block_b143 cm hcode) (blocks_from144 cm hcode)

noncomputable def instrs_from142 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b142 place_vfscanf :: instrs_from143

theorem blocks_from142 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 142 instrs_from142 :=
  .cons (by kernel_rfl) (block_b142 cm hcode) (blocks_from143 cm hcode)

noncomputable def instrs_from141 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b141 place_vfscanf :: instrs_from142

theorem blocks_from141 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 141 instrs_from141 :=
  .cons (by kernel_rfl) (block_b141 cm hcode) (blocks_from142 cm hcode)

noncomputable def instrs_from140 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b140 place_vfscanf :: instrs_from141

theorem blocks_from140 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 140 instrs_from140 :=
  .cons (by kernel_rfl) (block_b140 cm hcode) (blocks_from141 cm hcode)

noncomputable def instrs_from139 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b139 place_vfscanf :: instrs_from140

theorem blocks_from139 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 139 instrs_from139 :=
  .cons (by kernel_rfl) (block_b139 cm hcode) (blocks_from140 cm hcode)

noncomputable def instrs_from138 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b138 place_vfscanf :: instrs_from139

theorem blocks_from138 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 138 instrs_from138 :=
  .cons (by kernel_rfl) (block_b138 cm hcode) (blocks_from139 cm hcode)

noncomputable def instrs_from137 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b137 place_vfscanf :: instrs_from138

theorem blocks_from137 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 137 instrs_from137 :=
  .cons (by kernel_rfl) (block_b137 cm hcode) (blocks_from138 cm hcode)

noncomputable def instrs_from136 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b136 place_vfscanf :: instrs_from137

theorem blocks_from136 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 136 instrs_from136 :=
  .cons (by kernel_rfl) (block_b136 cm hcode) (blocks_from137 cm hcode)

noncomputable def instrs_from135 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b135 place_vfscanf :: instrs_from136

theorem blocks_from135 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 135 instrs_from135 :=
  .cons (by kernel_rfl) (block_b135 cm hcode) (blocks_from136 cm hcode)

noncomputable def instrs_from134 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b134 place_vfscanf :: instrs_from135

theorem blocks_from134 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 134 instrs_from134 :=
  .cons (by kernel_rfl) (block_b134 cm hcode) (blocks_from135 cm hcode)

noncomputable def instrs_from133 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b133 place_vfscanf :: instrs_from134

theorem blocks_from133 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 133 instrs_from133 :=
  .cons (by kernel_rfl) (block_b133 cm hcode) (blocks_from134 cm hcode)

noncomputable def instrs_from132 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b132 place_vfscanf :: instrs_from133

theorem blocks_from132 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 132 instrs_from132 :=
  .cons (by kernel_rfl) (block_b132 cm hcode) (blocks_from133 cm hcode)

noncomputable def instrs_from131 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b131 place_vfscanf :: instrs_from132

theorem blocks_from131 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 131 instrs_from131 :=
  .cons (by kernel_rfl) (block_b131 cm hcode) (blocks_from132 cm hcode)

noncomputable def instrs_from130 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b130 place_vfscanf :: instrs_from131

theorem blocks_from130 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 130 instrs_from130 :=
  .cons (by kernel_rfl) (block_b130 cm hcode) (blocks_from131 cm hcode)

noncomputable def instrs_from129 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b129 place_vfscanf :: instrs_from130

theorem blocks_from129 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 129 instrs_from129 :=
  .cons (by kernel_rfl) (block_b129 cm hcode) (blocks_from130 cm hcode)

noncomputable def instrs_from128 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b128 place_vfscanf :: instrs_from129

theorem blocks_from128 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 128 instrs_from128 :=
  .cons (by kernel_rfl) (block_b128 cm hcode) (blocks_from129 cm hcode)

noncomputable def instrs_from127 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b127 place_vfscanf :: instrs_from128

theorem blocks_from127 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 127 instrs_from127 :=
  .cons (by kernel_rfl) (block_b127 cm hcode) (blocks_from128 cm hcode)

noncomputable def instrs_from126 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b126 place_vfscanf :: instrs_from127

theorem blocks_from126 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 126 instrs_from126 :=
  .cons (by kernel_rfl) (block_b126 cm hcode) (blocks_from127 cm hcode)

noncomputable def instrs_from125 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b125 place_vfscanf :: instrs_from126

theorem blocks_from125 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 125 instrs_from125 :=
  .cons (by kernel_rfl) (block_b125 cm hcode) (blocks_from126 cm hcode)

noncomputable def instrs_from124 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b124 place_vfscanf :: instrs_from125

theorem blocks_from124 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 124 instrs_from124 :=
  .cons (by kernel_rfl) (block_b124 cm hcode) (blocks_from125 cm hcode)

noncomputable def instrs_from123 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b123 place_vfscanf :: instrs_from124

theorem blocks_from123 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 123 instrs_from123 :=
  .cons (by kernel_rfl) (block_b123 cm hcode) (blocks_from124 cm hcode)

noncomputable def instrs_from122 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b122 place_vfscanf :: instrs_from123

theorem blocks_from122 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 122 instrs_from122 :=
  .cons (by kernel_rfl) (block_b122 cm hcode) (blocks_from123 cm hcode)

noncomputable def instrs_from121 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b121 place_vfscanf :: instrs_from122

theorem blocks_from121 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 121 instrs_from121 :=
  .cons (by kernel_rfl) (block_b121 cm hcode) (blocks_from122 cm hcode)

noncomputable def instrs_from120 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b120 place_vfscanf :: instrs_from121

theorem blocks_from120 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 120 instrs_from120 :=
  .cons (by kernel_rfl) (block_b120 cm hcode) (blocks_from121 cm hcode)

noncomputable def instrs_from119 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b119 place_vfscanf :: instrs_from120

theorem blocks_from119 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 119 instrs_from119 :=
  .cons (by kernel_rfl) (block_b119 cm hcode) (blocks_from120 cm hcode)

noncomputable def instrs_from118 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b118 place_vfscanf :: instrs_from119

theorem blocks_from118 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 118 instrs_from118 :=
  .cons (by kernel_rfl) (block_b118 cm hcode) (blocks_from119 cm hcode)

noncomputable def instrs_from117 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b117 place_vfscanf :: instrs_from118

theorem blocks_from117 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 117 instrs_from117 :=
  .cons (by kernel_rfl) (block_b117 cm hcode) (blocks_from118 cm hcode)

noncomputable def instrs_from116 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b116 place_vfscanf :: instrs_from117

theorem blocks_from116 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 116 instrs_from116 :=
  .cons (by kernel_rfl) (block_b116 cm hcode) (blocks_from117 cm hcode)

noncomputable def instrs_from115 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b115 place_vfscanf :: instrs_from116

theorem blocks_from115 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 115 instrs_from115 :=
  .cons (by kernel_rfl) (block_b115 cm hcode) (blocks_from116 cm hcode)

noncomputable def instrs_from114 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b114 place_vfscanf :: instrs_from115

theorem blocks_from114 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 114 instrs_from114 :=
  .cons (by kernel_rfl) (block_b114 cm hcode) (blocks_from115 cm hcode)

noncomputable def instrs_from113 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b113 place_vfscanf :: instrs_from114

theorem blocks_from113 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 113 instrs_from113 :=
  .cons (by kernel_rfl) (block_b113 cm hcode) (blocks_from114 cm hcode)

noncomputable def instrs_from112 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b112 place_vfscanf :: instrs_from113

theorem blocks_from112 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 112 instrs_from112 :=
  .cons (by kernel_rfl) (block_b112 cm hcode) (blocks_from113 cm hcode)

noncomputable def instrs_from111 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b111 place_vfscanf :: instrs_from112

theorem blocks_from111 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 111 instrs_from111 :=
  .cons (by kernel_rfl) (block_b111 cm hcode) (blocks_from112 cm hcode)

noncomputable def instrs_from110 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b110 place_vfscanf :: instrs_from111

theorem blocks_from110 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 110 instrs_from110 :=
  .cons (by kernel_rfl) (block_b110 cm hcode) (blocks_from111 cm hcode)

noncomputable def instrs_from109 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b109 place_vfscanf :: instrs_from110

theorem blocks_from109 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 109 instrs_from109 :=
  .cons (by kernel_rfl) (block_b109 cm hcode) (blocks_from110 cm hcode)

noncomputable def instrs_from108 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b108 place_vfscanf :: instrs_from109

theorem blocks_from108 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 108 instrs_from108 :=
  .cons (by kernel_rfl) (block_b108 cm hcode) (blocks_from109 cm hcode)

noncomputable def instrs_from107 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b107 place_vfscanf :: instrs_from108

theorem blocks_from107 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 107 instrs_from107 :=
  .cons (by kernel_rfl) (block_b107 cm hcode) (blocks_from108 cm hcode)

noncomputable def instrs_from106 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b106 place_vfscanf :: instrs_from107

theorem blocks_from106 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 106 instrs_from106 :=
  .cons (by kernel_rfl) (block_b106 cm hcode) (blocks_from107 cm hcode)

noncomputable def instrs_from105 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b105 place_vfscanf :: instrs_from106

theorem blocks_from105 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 105 instrs_from105 :=
  .cons (by kernel_rfl) (block_b105 cm hcode) (blocks_from106 cm hcode)

noncomputable def instrs_from104 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b104 place_vfscanf :: instrs_from105

theorem blocks_from104 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 104 instrs_from104 :=
  .cons (by kernel_rfl) (block_b104 cm hcode) (blocks_from105 cm hcode)

noncomputable def instrs_from103 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b103 place_vfscanf :: instrs_from104

theorem blocks_from103 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 103 instrs_from103 :=
  .cons (by kernel_rfl) (block_b103 cm hcode) (blocks_from104 cm hcode)

noncomputable def instrs_from102 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b102 place_vfscanf :: instrs_from103

theorem blocks_from102 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 102 instrs_from102 :=
  .cons (by kernel_rfl) (block_b102 cm hcode) (blocks_from103 cm hcode)

noncomputable def instrs_from101 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b101 place_vfscanf :: instrs_from102

theorem blocks_from101 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 101 instrs_from101 :=
  .cons (by kernel_rfl) (block_b101 cm hcode) (blocks_from102 cm hcode)

noncomputable def instrs_from100 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b100 place_vfscanf :: instrs_from101

theorem blocks_from100 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 100 instrs_from100 :=
  .cons (by kernel_rfl) (block_b100 cm hcode) (blocks_from101 cm hcode)

noncomputable def instrs_from99 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b99 place_vfscanf :: instrs_from100

theorem blocks_from99 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 99 instrs_from99 :=
  .cons (by kernel_rfl) (block_b99 cm hcode) (blocks_from100 cm hcode)

noncomputable def instrs_from98 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b98 place_vfscanf :: instrs_from99

theorem blocks_from98 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 98 instrs_from98 :=
  .cons (by kernel_rfl) (block_b98 cm hcode) (blocks_from99 cm hcode)

noncomputable def instrs_from97 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b97 place_vfscanf :: instrs_from98

theorem blocks_from97 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 97 instrs_from97 :=
  .cons (by kernel_rfl) (block_b97 cm hcode) (blocks_from98 cm hcode)

noncomputable def instrs_from96 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b96 place_vfscanf :: instrs_from97

theorem blocks_from96 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 96 instrs_from96 :=
  .cons (by kernel_rfl) (block_b96 cm hcode) (blocks_from97 cm hcode)

noncomputable def instrs_from95 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b95 place_vfscanf :: instrs_from96

theorem blocks_from95 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 95 instrs_from95 :=
  .cons (by kernel_rfl) (block_b95 cm hcode) (blocks_from96 cm hcode)

noncomputable def instrs_from94 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b94 place_vfscanf :: instrs_from95

theorem blocks_from94 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 94 instrs_from94 :=
  .cons (by kernel_rfl) (block_b94 cm hcode) (blocks_from95 cm hcode)

noncomputable def instrs_from93 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b93 place_vfscanf :: instrs_from94

theorem blocks_from93 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 93 instrs_from93 :=
  .cons (by kernel_rfl) (block_b93 cm hcode) (blocks_from94 cm hcode)

noncomputable def instrs_from92 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b92 place_vfscanf :: instrs_from93

theorem blocks_from92 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 92 instrs_from92 :=
  .cons (by kernel_rfl) (block_b92 cm hcode) (blocks_from93 cm hcode)

noncomputable def instrs_from91 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b91 place_vfscanf :: instrs_from92

theorem blocks_from91 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 91 instrs_from91 :=
  .cons (by kernel_rfl) (block_b91 cm hcode) (blocks_from92 cm hcode)

noncomputable def instrs_from90 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b90 place_vfscanf :: instrs_from91

theorem blocks_from90 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 90 instrs_from90 :=
  .cons (by kernel_rfl) (block_b90 cm hcode) (blocks_from91 cm hcode)

noncomputable def instrs_from89 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b89 place_vfscanf :: instrs_from90

theorem blocks_from89 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 89 instrs_from89 :=
  .cons (by kernel_rfl) (block_b89 cm hcode) (blocks_from90 cm hcode)

noncomputable def instrs_from88 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b88 place_vfscanf :: instrs_from89

theorem blocks_from88 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 88 instrs_from88 :=
  .cons (by kernel_rfl) (block_b88 cm hcode) (blocks_from89 cm hcode)

noncomputable def instrs_from87 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b87 place_vfscanf :: instrs_from88

theorem blocks_from87 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 87 instrs_from87 :=
  .cons (by kernel_rfl) (block_b87 cm hcode) (blocks_from88 cm hcode)

noncomputable def instrs_from86 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b86 place_vfscanf :: instrs_from87

theorem blocks_from86 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 86 instrs_from86 :=
  .cons (by kernel_rfl) (block_b86 cm hcode) (blocks_from87 cm hcode)

noncomputable def instrs_from85 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b85 place_vfscanf :: instrs_from86

theorem blocks_from85 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 85 instrs_from85 :=
  .cons (by kernel_rfl) (block_b85 cm hcode) (blocks_from86 cm hcode)

noncomputable def instrs_from84 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b84 place_vfscanf :: instrs_from85

theorem blocks_from84 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 84 instrs_from84 :=
  .cons (by kernel_rfl) (block_b84 cm hcode) (blocks_from85 cm hcode)

noncomputable def instrs_from83 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b83 place_vfscanf :: instrs_from84

theorem blocks_from83 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 83 instrs_from83 :=
  .cons (by kernel_rfl) (block_b83 cm hcode) (blocks_from84 cm hcode)

noncomputable def instrs_from82 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b82 place_vfscanf :: instrs_from83

theorem blocks_from82 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 82 instrs_from82 :=
  .cons (by kernel_rfl) (block_b82 cm hcode) (blocks_from83 cm hcode)

noncomputable def instrs_from81 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b81 place_vfscanf :: instrs_from82

theorem blocks_from81 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 81 instrs_from81 :=
  .cons (by kernel_rfl) (block_b81 cm hcode) (blocks_from82 cm hcode)

noncomputable def instrs_from80 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b80 place_vfscanf :: instrs_from81

theorem blocks_from80 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 80 instrs_from80 :=
  .cons (by kernel_rfl) (block_b80 cm hcode) (blocks_from81 cm hcode)

noncomputable def instrs_from79 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b79 place_vfscanf :: instrs_from80

theorem blocks_from79 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 79 instrs_from79 :=
  .cons (by kernel_rfl) (block_b79 cm hcode) (blocks_from80 cm hcode)

noncomputable def instrs_from78 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b78 place_vfscanf :: instrs_from79

theorem blocks_from78 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 78 instrs_from78 :=
  .cons (by kernel_rfl) (block_b78 cm hcode) (blocks_from79 cm hcode)

noncomputable def instrs_from77 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b77 place_vfscanf :: instrs_from78

theorem blocks_from77 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 77 instrs_from77 :=
  .cons (by kernel_rfl) (block_b77 cm hcode) (blocks_from78 cm hcode)

noncomputable def instrs_from76 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b76 place_vfscanf :: instrs_from77

theorem blocks_from76 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 76 instrs_from76 :=
  .cons (by kernel_rfl) (block_b76 cm hcode) (blocks_from77 cm hcode)

noncomputable def instrs_from75 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b75 place_vfscanf :: instrs_from76

theorem blocks_from75 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 75 instrs_from75 :=
  .cons (by kernel_rfl) (block_b75 cm hcode) (blocks_from76 cm hcode)

noncomputable def instrs_from74 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b74 place_vfscanf :: instrs_from75

theorem blocks_from74 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 74 instrs_from74 :=
  .cons (by kernel_rfl) (block_b74 cm hcode) (blocks_from75 cm hcode)

noncomputable def instrs_from73 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b73 place_vfscanf :: instrs_from74

theorem blocks_from73 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 73 instrs_from73 :=
  .cons (by kernel_rfl) (block_b73 cm hcode) (blocks_from74 cm hcode)

noncomputable def instrs_from72 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b72 place_vfscanf :: instrs_from73

theorem blocks_from72 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 72 instrs_from72 :=
  .cons (by kernel_rfl) (block_b72 cm hcode) (blocks_from73 cm hcode)

noncomputable def instrs_from71 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b71 place_vfscanf :: instrs_from72

theorem blocks_from71 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 71 instrs_from71 :=
  .cons (by kernel_rfl) (block_b71 cm hcode) (blocks_from72 cm hcode)

noncomputable def instrs_from70 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b70 place_vfscanf :: instrs_from71

theorem blocks_from70 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 70 instrs_from70 :=
  .cons (by kernel_rfl) (block_b70 cm hcode) (blocks_from71 cm hcode)

noncomputable def instrs_from69 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b69 place_vfscanf :: instrs_from70

theorem blocks_from69 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 69 instrs_from69 :=
  .cons (by kernel_rfl) (block_b69 cm hcode) (blocks_from70 cm hcode)

noncomputable def instrs_from68 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b68 place_vfscanf :: instrs_from69

theorem blocks_from68 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 68 instrs_from68 :=
  .cons (by kernel_rfl) (block_b68 cm hcode) (blocks_from69 cm hcode)

noncomputable def instrs_from67 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b67 place_vfscanf :: instrs_from68

theorem blocks_from67 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 67 instrs_from67 :=
  .cons (by kernel_rfl) (block_b67 cm hcode) (blocks_from68 cm hcode)

noncomputable def instrs_from66 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b66 place_vfscanf :: instrs_from67

theorem blocks_from66 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 66 instrs_from66 :=
  .cons (by kernel_rfl) (block_b66 cm hcode) (blocks_from67 cm hcode)

noncomputable def instrs_from65 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b65 place_vfscanf :: instrs_from66

theorem blocks_from65 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 65 instrs_from65 :=
  .cons (by kernel_rfl) (block_b65 cm hcode) (blocks_from66 cm hcode)

noncomputable def instrs_from64 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b64 place_vfscanf :: instrs_from65

theorem blocks_from64 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 64 instrs_from64 :=
  .cons (by kernel_rfl) (block_b64 cm hcode) (blocks_from65 cm hcode)

noncomputable def instrs_from63 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b63 place_vfscanf :: instrs_from64

theorem blocks_from63 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 63 instrs_from63 :=
  .cons (by kernel_rfl) (block_b63 cm hcode) (blocks_from64 cm hcode)

noncomputable def instrs_from62 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b62 place_vfscanf :: instrs_from63

theorem blocks_from62 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 62 instrs_from62 :=
  .cons (by kernel_rfl) (block_b62 cm hcode) (blocks_from63 cm hcode)

noncomputable def instrs_from61 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b61 place_vfscanf :: instrs_from62

theorem blocks_from61 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 61 instrs_from61 :=
  .cons (by kernel_rfl) (block_b61 cm hcode) (blocks_from62 cm hcode)

noncomputable def instrs_from60 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b60 place_vfscanf :: instrs_from61

theorem blocks_from60 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 60 instrs_from60 :=
  .cons (by kernel_rfl) (block_b60 cm hcode) (blocks_from61 cm hcode)

noncomputable def instrs_from59 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b59 place_vfscanf :: instrs_from60

theorem blocks_from59 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 59 instrs_from59 :=
  .cons (by kernel_rfl) (block_b59 cm hcode) (blocks_from60 cm hcode)

noncomputable def instrs_from58 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b58 place_vfscanf :: instrs_from59

theorem blocks_from58 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 58 instrs_from58 :=
  .cons (by kernel_rfl) (block_b58 cm hcode) (blocks_from59 cm hcode)

noncomputable def instrs_from57 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b57 place_vfscanf :: instrs_from58

theorem blocks_from57 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 57 instrs_from57 :=
  .cons (by kernel_rfl) (block_b57 cm hcode) (blocks_from58 cm hcode)

noncomputable def instrs_from56 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b56 place_vfscanf :: instrs_from57

theorem blocks_from56 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 56 instrs_from56 :=
  .cons (by kernel_rfl) (block_b56 cm hcode) (blocks_from57 cm hcode)

noncomputable def instrs_from55 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b55 place_vfscanf :: instrs_from56

theorem blocks_from55 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 55 instrs_from55 :=
  .cons (by kernel_rfl) (block_b55 cm hcode) (blocks_from56 cm hcode)

noncomputable def instrs_from54 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b54 place_vfscanf :: instrs_from55

theorem blocks_from54 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 54 instrs_from54 :=
  .cons (by kernel_rfl) (block_b54 cm hcode) (blocks_from55 cm hcode)

noncomputable def instrs_from53 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b53 place_vfscanf :: instrs_from54

theorem blocks_from53 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 53 instrs_from53 :=
  .cons (by kernel_rfl) (block_b53 cm hcode) (blocks_from54 cm hcode)

noncomputable def instrs_from52 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b52 place_vfscanf :: instrs_from53

theorem blocks_from52 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 52 instrs_from52 :=
  .cons (by kernel_rfl) (block_b52 cm hcode) (blocks_from53 cm hcode)

noncomputable def instrs_from51 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b51 place_vfscanf :: instrs_from52

theorem blocks_from51 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 51 instrs_from51 :=
  .cons (by kernel_rfl) (block_b51 cm hcode) (blocks_from52 cm hcode)

noncomputable def instrs_from50 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b50 place_vfscanf :: instrs_from51

theorem blocks_from50 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 50 instrs_from50 :=
  .cons (by kernel_rfl) (block_b50 cm hcode) (blocks_from51 cm hcode)

noncomputable def instrs_from49 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b49 place_vfscanf :: instrs_from50

theorem blocks_from49 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 49 instrs_from49 :=
  .cons (by kernel_rfl) (block_b49 cm hcode) (blocks_from50 cm hcode)

noncomputable def instrs_from48 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b48 place_vfscanf :: instrs_from49

theorem blocks_from48 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 48 instrs_from48 :=
  .cons (by kernel_rfl) (block_b48 cm hcode) (blocks_from49 cm hcode)

noncomputable def instrs_from47 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b47 place_vfscanf :: instrs_from48

theorem blocks_from47 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 47 instrs_from47 :=
  .cons (by kernel_rfl) (block_b47 cm hcode) (blocks_from48 cm hcode)

noncomputable def instrs_from46 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b46 place_vfscanf :: instrs_from47

theorem blocks_from46 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 46 instrs_from46 :=
  .cons (by kernel_rfl) (block_b46 cm hcode) (blocks_from47 cm hcode)

noncomputable def instrs_from45 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b45 place_vfscanf :: instrs_from46

theorem blocks_from45 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 45 instrs_from45 :=
  .cons (by kernel_rfl) (block_b45 cm hcode) (blocks_from46 cm hcode)

noncomputable def instrs_from44 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b44 place_vfscanf :: instrs_from45

theorem blocks_from44 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 44 instrs_from44 :=
  .cons (by kernel_rfl) (block_b44 cm hcode) (blocks_from45 cm hcode)

noncomputable def instrs_from43 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b43 place_vfscanf :: instrs_from44

theorem blocks_from43 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 43 instrs_from43 :=
  .cons (by kernel_rfl) (block_b43 cm hcode) (blocks_from44 cm hcode)

noncomputable def instrs_from42 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b42 place_vfscanf :: instrs_from43

theorem blocks_from42 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 42 instrs_from42 :=
  .cons (by kernel_rfl) (block_b42 cm hcode) (blocks_from43 cm hcode)

noncomputable def instrs_from41 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b41 place_vfscanf :: instrs_from42

theorem blocks_from41 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 41 instrs_from41 :=
  .cons (by kernel_rfl) (block_b41 cm hcode) (blocks_from42 cm hcode)

noncomputable def instrs_from40 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b40 place_vfscanf :: instrs_from41

theorem blocks_from40 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 40 instrs_from40 :=
  .cons (by kernel_rfl) (block_b40 cm hcode) (blocks_from41 cm hcode)

noncomputable def instrs_from39 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b39 place_vfscanf :: instrs_from40

theorem blocks_from39 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 39 instrs_from39 :=
  .cons (by kernel_rfl) (block_b39 cm hcode) (blocks_from40 cm hcode)

noncomputable def instrs_from38 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b38 place_vfscanf :: instrs_from39

theorem blocks_from38 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 38 instrs_from38 :=
  .cons (by kernel_rfl) (block_b38 cm hcode) (blocks_from39 cm hcode)

noncomputable def instrs_from37 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b37 place_vfscanf :: instrs_from38

theorem blocks_from37 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 37 instrs_from37 :=
  .cons (by kernel_rfl) (block_b37 cm hcode) (blocks_from38 cm hcode)

noncomputable def instrs_from36 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b36 place_vfscanf :: instrs_from37

theorem blocks_from36 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 36 instrs_from36 :=
  .cons (by kernel_rfl) (block_b36 cm hcode) (blocks_from37 cm hcode)

noncomputable def instrs_from35 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b35 place_vfscanf :: instrs_from36

theorem blocks_from35 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 35 instrs_from35 :=
  .cons (by kernel_rfl) (block_b35 cm hcode) (blocks_from36 cm hcode)

noncomputable def instrs_from34 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b34 place_vfscanf :: instrs_from35

theorem blocks_from34 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 34 instrs_from34 :=
  .cons (by kernel_rfl) (block_b34 cm hcode) (blocks_from35 cm hcode)

noncomputable def instrs_from33 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b33 place_vfscanf :: instrs_from34

theorem blocks_from33 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 33 instrs_from33 :=
  .cons (by kernel_rfl) (block_b33 cm hcode) (blocks_from34 cm hcode)

noncomputable def instrs_from32 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b32 place_vfscanf :: instrs_from33

theorem blocks_from32 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 32 instrs_from32 :=
  .cons (by kernel_rfl) (block_b32 cm hcode) (blocks_from33 cm hcode)

noncomputable def instrs_from31 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b31 place_vfscanf :: instrs_from32

theorem blocks_from31 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 31 instrs_from31 :=
  .cons (by kernel_rfl) (block_b31 cm hcode) (blocks_from32 cm hcode)

noncomputable def instrs_from30 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b30 place_vfscanf :: instrs_from31

theorem blocks_from30 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 30 instrs_from30 :=
  .cons (by kernel_rfl) (block_b30 cm hcode) (blocks_from31 cm hcode)

noncomputable def instrs_from29 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b29 place_vfscanf :: instrs_from30

theorem blocks_from29 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 29 instrs_from29 :=
  .cons (by kernel_rfl) (block_b29 cm hcode) (blocks_from30 cm hcode)

noncomputable def instrs_from28 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b28 place_vfscanf :: instrs_from29

theorem blocks_from28 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 28 instrs_from28 :=
  .cons (by kernel_rfl) (block_b28 cm hcode) (blocks_from29 cm hcode)

noncomputable def instrs_from27 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b27 place_vfscanf :: instrs_from28

theorem blocks_from27 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 27 instrs_from27 :=
  .cons (by kernel_rfl) (block_b27 cm hcode) (blocks_from28 cm hcode)

noncomputable def instrs_from26 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b26 place_vfscanf :: instrs_from27

theorem blocks_from26 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 26 instrs_from26 :=
  .cons (by kernel_rfl) (block_b26 cm hcode) (blocks_from27 cm hcode)

noncomputable def instrs_from25 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b25 place_vfscanf :: instrs_from26

theorem blocks_from25 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 25 instrs_from25 :=
  .cons (by kernel_rfl) (block_b25 cm hcode) (blocks_from26 cm hcode)

noncomputable def instrs_from24 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b24 place_vfscanf :: instrs_from25

theorem blocks_from24 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 24 instrs_from24 :=
  .cons (by kernel_rfl) (block_b24 cm hcode) (blocks_from25 cm hcode)

noncomputable def instrs_from23 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b23 place_vfscanf :: instrs_from24

theorem blocks_from23 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 23 instrs_from23 :=
  .cons (by kernel_rfl) (block_b23 cm hcode) (blocks_from24 cm hcode)

noncomputable def instrs_from22 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b22 place_vfscanf :: instrs_from23

theorem blocks_from22 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 22 instrs_from22 :=
  .cons (by kernel_rfl) (block_b22 cm hcode) (blocks_from23 cm hcode)

noncomputable def instrs_from21 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b21 place_vfscanf :: instrs_from22

theorem blocks_from21 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 21 instrs_from21 :=
  .cons (by kernel_rfl) (block_b21 cm hcode) (blocks_from22 cm hcode)

noncomputable def instrs_from20 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b20 place_vfscanf :: instrs_from21

theorem blocks_from20 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 20 instrs_from20 :=
  .cons (by kernel_rfl) (block_b20 cm hcode) (blocks_from21 cm hcode)

noncomputable def instrs_from19 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b19 place_vfscanf :: instrs_from20

theorem blocks_from19 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 19 instrs_from19 :=
  .cons (by kernel_rfl) (block_b19 cm hcode) (blocks_from20 cm hcode)

noncomputable def instrs_from18 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b18 place_vfscanf :: instrs_from19

theorem blocks_from18 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 18 instrs_from18 :=
  .cons (by kernel_rfl) (block_b18 cm hcode) (blocks_from19 cm hcode)

noncomputable def instrs_from17 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b17 place_vfscanf :: instrs_from18

theorem blocks_from17 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 17 instrs_from17 :=
  .cons (by kernel_rfl) (block_b17 cm hcode) (blocks_from18 cm hcode)

noncomputable def instrs_from16 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b16 place_vfscanf :: instrs_from17

theorem blocks_from16 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 16 instrs_from16 :=
  .cons (by kernel_rfl) (block_b16 cm hcode) (blocks_from17 cm hcode)

noncomputable def instrs_from15 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b15 place_vfscanf :: instrs_from16

theorem blocks_from15 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 15 instrs_from15 :=
  .cons (by kernel_rfl) (block_b15 cm hcode) (blocks_from16 cm hcode)

noncomputable def instrs_from14 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b14 place_vfscanf :: instrs_from15

theorem blocks_from14 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 14 instrs_from14 :=
  .cons (by kernel_rfl) (block_b14 cm hcode) (blocks_from15 cm hcode)

noncomputable def instrs_from13 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b13 place_vfscanf :: instrs_from14

theorem blocks_from13 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 13 instrs_from13 :=
  .cons (by kernel_rfl) (block_b13 cm hcode) (blocks_from14 cm hcode)

noncomputable def instrs_from12 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b12 place_vfscanf :: instrs_from13

theorem blocks_from12 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 12 instrs_from12 :=
  .cons (by kernel_rfl) (block_b12 cm hcode) (blocks_from13 cm hcode)

noncomputable def instrs_from11 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b11 place_vfscanf :: instrs_from12

theorem blocks_from11 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 11 instrs_from11 :=
  .cons (by kernel_rfl) (block_b11 cm hcode) (blocks_from12 cm hcode)

noncomputable def instrs_from10 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b10 place_vfscanf :: instrs_from11

theorem blocks_from10 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 10 instrs_from10 :=
  .cons (by kernel_rfl) (block_b10 cm hcode) (blocks_from11 cm hcode)

noncomputable def instrs_from9 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b9 place_vfscanf :: instrs_from10

theorem blocks_from9 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 9 instrs_from9 :=
  .cons (by kernel_rfl) (block_b9 cm hcode) (blocks_from10 cm hcode)

noncomputable def instrs_from8 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b8 place_vfscanf :: instrs_from9

theorem blocks_from8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 8 instrs_from8 :=
  .cons (by kernel_rfl) (block_b8 cm hcode) (blocks_from9 cm hcode)

noncomputable def instrs_from7 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b7 place_vfscanf :: instrs_from8

theorem blocks_from7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 7 instrs_from7 :=
  .cons (by kernel_rfl) (block_b7 cm hcode) (blocks_from8 cm hcode)

noncomputable def instrs_from6 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b6 place_vfscanf :: instrs_from7

theorem blocks_from6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 6 instrs_from6 :=
  .cons (by kernel_rfl) (block_b6 cm hcode) (blocks_from7 cm hcode)

noncomputable def instrs_from5 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b5 place_vfscanf :: instrs_from6

theorem blocks_from5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 5 instrs_from5 :=
  .cons (by kernel_rfl) (block_b5 cm hcode) (blocks_from6 cm hcode)

noncomputable def instrs_from4 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b4 place_vfscanf :: instrs_from5

theorem blocks_from4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 4 instrs_from4 :=
  .cons (by kernel_rfl) (block_b4 cm hcode) (blocks_from5 cm hcode)

noncomputable def instrs_from3 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b3 place_vfscanf :: instrs_from4

theorem blocks_from3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 3 instrs_from3 :=
  .cons (by kernel_rfl) (block_b3 cm hcode) (blocks_from4 cm hcode)

noncomputable def instrs_from2 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b2 place_vfscanf :: instrs_from3

theorem blocks_from2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 2 instrs_from2 :=
  .cons (by kernel_rfl) (block_b2 cm hcode) (blocks_from3 cm hcode)

noncomputable def instrs_from1 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b1 place_vfscanf :: instrs_from2

theorem blocks_from1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 1 instrs_from1 :=
  .cons (by kernel_rfl) (block_b1 cm hcode) (blocks_from2 cm hcode)

noncomputable def instrs_from0 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b0 place_vfscanf :: instrs_from1

theorem blocks_from0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_vfscanf ctx (ir place_vfscanf) 0 instrs_from0 :=
  .cons (by kernel_rfl) (block_b0 cm hcode) (blocks_from1 cm hcode)

noncomputable def funcInstrs (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs engineMachine cm code place_vfscanf ctx (ir place_vfscanf) :=
  .ofBlocks (blocks_from0 cm hcode) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.vfscanf
