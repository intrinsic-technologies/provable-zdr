import AesGcm.Proofs.Machine.Instructions.Memory16
import AesGcm.Proofs.Machine.Instructions.HighByteStore
import AesGcm.Proofs.Machine.LIR.Program
import X86Proofs.Instructions.Branch.Triple
import AesGcm.Proofs.CFG.Lift.Generated.Values

namespace AesGcm.Proofs.Machine.LIR

open AesGcm.Proofs.Machine.Instructions
open X86 X86.Machine X86.UserProcess _root_.AesGcm.CFG AesGcm.CFG.CFG AesGcm.CFG.Lift _root_.X86Proofs

theorem rest_l107050 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30007050 bytes_l107050) (entryMap (live .l107050))
      14 0x30007050 bytes_l107050 b_l107050 := by
  have f0 : InstrSpec 0x30007050 [0x55] (PushPre 0x30007050 1) (pushR64Effect 0x30007050 1 5)
      [.gpr 4, .gpr 5] [] [.reg 4, .rip] :=
    (pushR64Effect_footprint 0x30007050 1 5).toInstrSpec (push_r64_effect_step 0x30007050 0x55 (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  have f1 : InstrSpec 0x30007051 [0x41, 0x57] (PushPre 0x30007051 2) (pushR64Effect 0x30007051 2 15)
      [.gpr 4, .gpr 15] [] [.reg 4, .rip] :=
    (pushR64Effect_footprint 0x30007051 2 15).toInstrSpec (push_r64_rex_effect_step 0x30007051 0x41 0x57 (by decide) (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  have f2 : InstrSpec 0x30007053 [0x41, 0x56] (PushPre 0x30007053 2) (pushR64Effect 0x30007053 2 14)
      [.gpr 4, .gpr 14] [] [.reg 4, .rip] :=
    (pushR64Effect_footprint 0x30007053 2 14).toInstrSpec (push_r64_rex_effect_step 0x30007053 0x41 0x56 (by decide) (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  have f3 : InstrSpec 0x30007055 [0x41, 0x55] (PushPre 0x30007055 2) (pushR64Effect 0x30007055 2 13)
      [.gpr 4, .gpr 13] [] [.reg 4, .rip] :=
    (pushR64Effect_footprint 0x30007055 2 13).toInstrSpec (push_r64_rex_effect_step 0x30007055 0x41 0x55 (by decide) (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  have f4 : InstrSpec 0x30007057 [0x41, 0x54] (PushPre 0x30007057 2) (pushR64Effect 0x30007057 2 12)
      [.gpr 4, .gpr 12] [] [.reg 4, .rip] :=
    (pushR64Effect_footprint 0x30007057 2 12).toInstrSpec (push_r64_rex_effect_step 0x30007057 0x41 0x54 (by decide) (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  have f5 : InstrSpec 0x30007059 [0x53] (PushPre 0x30007059 1) (pushR64Effect 0x30007059 1 3)
      [.gpr 4, .gpr 3] [] [.reg 4, .rip] :=
    (pushR64Effect_footprint 0x30007059 1 3).toInstrSpec (push_r64_effect_step 0x30007059 0x53 (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  have f6 : InstrSpec 0x3000705a [0x48, 0x81, 0xEC, 0xD8, 0x06, 0x00, 0x00] (fun s => s.RIP = 0x3000705a) (subR64Imm32Effect 0x3000705a 4 0x6d8)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    (subR64Imm32Effect_footprint 0x3000705a 4 0x6d8).toInstrSpec (sub_r64_imm32_effect_step 0x3000705a 0x48 0xec 0x6d8 (by decide) (by decide) (by decide)) pre_rip
  have f7 : InstrSpec 0x30007061 [0x48, 0x89, 0xF3] (fun s => s.RIP = 0x30007061) (movR64R64Effect 0x30007061 3 6)
      [.gpr 6] [] [.reg 3, .rip] :=
    (movR64R64Effect_footprint 0x30007061 3 6).toInstrSpec (mov_r64_r64_effect_step 0x30007061 0x48 0xf3 (by decide) (by decide)) pre_rip
  have f8 : InstrSpec 0x30007064 [0x48, 0x8B, 0x07] (LoadPre 0x30007064 (fun s => AddrMode.addr (.base 7 .none) s (0x30007064 + BitVec.ofNat 64 3)) 8) (movR64M64Effect 0x30007064 0 (.base 7 .none))
      [.gpr 7] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30007064 0 (.base 7 .none)).toInstrSpec (mov_r64_m64_effect_step 0x30007064 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f9 : InstrSpec 0x30007067 [0x31, 0xC9] (fun s => s.RIP = 0x30007067) (xorR32R32Effect 0x30007067 2 1 1)
      [.gpr 1, .gpr 1] [] [.reg 1, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x30007067 2 1 1).toInstrSpec (xor_r32_r32_effect_step 0x30007067 0xc9 (by decide)) pre_rip
  have f10 : InstrSpec 0x30007069 [0x48, 0xBA, 0x00, 0x10, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30007069) (movR64Imm64Effect 0x30007069 2 0x1000001000)
      [] [] [.reg 2, .rip] :=
    (movR64Imm64Effect_footprint 0x30007069 2 0x1000001000).toInstrSpec (mov_r64_imm64_effect_step 0x30007069 0x48 0xba (by decide) (by decide) 0x1000001000) pre_rip
  have f11 : InstrSpec 0x30007073 [0x48, 0xBE, 0x0F, 0x00, 0x0F, 0x00, 0x0F, 0x00, 0x0F, 0x00] (fun s => s.RIP = 0x30007073) (movR64Imm64Effect 0x30007073 6 0xf000f000f000f)
      [] [] [.reg 6, .rip] :=
    (movR64Imm64Effect_footprint 0x30007073 6 0xf000f000f000f).toInstrSpec (mov_r64_imm64_effect_step 0x30007073 0x48 0xbe (by decide) (by decide) 0xf000f000f000f) pre_rip
  have f12 : InstrSpec 0x3000707d [0x48, 0xBF, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11] (fun s => s.RIP = 0x3000707d) (movR64Imm64Effect 0x3000707d 7 0x1111111111111111)
      [] [] [.reg 7, .rip] :=
    (movR64Imm64Effect_footprint 0x3000707d 7 0x1111111111111111).toInstrSpec (mov_r64_imm64_effect_step 0x3000707d 0x48 0xbf (by decide) (by decide) 0x1111111111111111) pre_rip
  have f13 : InstrSpec 0x30007087 [0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30007087) (fun _ => nopEffect 0x30007087 9)
      [] [] [.rip] :=
    (nopEffect_footprint 0x30007087 9).toInstrSpec (nop_m_effect_step 0x30007087 [0x66] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(1, 1), (3, 3), (4, 53), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007051) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(1, 1), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007053) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(1, 1), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007055) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(1, 1), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007057) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(1, 1), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007059) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(1, 1), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000705a) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f6 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(1, 1), (3, 3), (4, 65), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007061) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f7 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 68) (ρ' := [(1, 1), (3, 67), (4, 65), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007064) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 69) (RestInside.out (n := 69) f8 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 70) (ρ' := [(0, 69), (1, 1), (3, 67), (4, 65), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007067) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f9 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 69), (1, 71), (3, 67), (4, 65), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007069) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f10 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(0, 69), (1, 71), (2, 73), (3, 67), (4, 65), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007073) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f11 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(0, 69), (1, 71), (2, 73), (3, 67), (4, 65), (5, 5), (6, 75), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000707d) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f12 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 69), (1, 71), (2, 73), (3, 67), (4, 65), (5, 5), (6, 75), (7, 77), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007087) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.exec (n := 79) (ρ' := [(0, 69), (1, 71), (2, 73), (3, 67), (4, 65), (5, 5), (6, 75), (7, 77), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007090) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact Rest.br (n := 80) (by decide) rfl

theorem block_l107050 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l107050 :=
  Rest.liftedBlock (rest_l107050 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l107050 x hx)

theorem rest_l107090_1 [Bindings] (code : CodeMap) :
    Rest (n := 92) code lifted (codeRange 0x30007090 bytes_l107090) [(0, 0), (1, 88), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 85), (9, 71), (10, 75), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 90), (22, 22), (39, 39), (50, 50), (51, 51)]
      1 0x300070db bytes_l107090_1 b_l107090_1 := by
  exact Rest.jcc (n := 92) (jcc_rel8_effect_step 0x300070db 5 0xb3) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem rest_l107090 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30007090 bytes_l107090) (entryMap (live .l107090))
      21 0x30007090 bytes_l107090 b_l107090 := by
  have f0 : InstrSpec 0x30007090 [0x44, 0x0F, 0xB7, 0x04, 0x48] (LoadPre 0x30007090 (fun s => AddrMode.addr (.sib 0 (some 1) 1 .none) s (0x30007090 + BitVec.ofNat 64 5)) 2) (movzxR32M16Effect 0x30007090 5 8 (.sib 0 (some 1) 1 .none))
      [.gpr 0, .gpr 1] [] [.reg 8, .rip] :=
    (movzxR32M16Effect_footprint 0x30007090 5 8 (.sib 0 (some 1) 1 .none)).toInstrSpec (movzx_r32_m16_rex_effect_step 0x30007090 0x44 (by decide) 0 (.sib 0 (some 1) 1 .none) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x30007095 [0x4D, 0x89, 0xC1] (fun s => s.RIP = 0x30007095) (movR64R64Effect 0x30007095 9 8)
      [.gpr 8] [] [.reg 9, .rip] :=
    (movR64R64Effect_footprint 0x30007095 9 8).toInstrSpec (mov_r64_r64_effect_step 0x30007095 0x4d 0xc1 (by decide) (by decide)) pre_rip
  have f2 : InstrSpec 0x30007098 [0x49, 0xC1, 0xE1, 0x18] (fun s => s.RIP = 0x30007098) (shlR64Effect 0x30007098 4 9 24)
      [.gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 9, .flags, .rip] :=
    (shlR64Effect_footprint 0x30007098 4 9 24).toInstrSpec (shl_r64_imm8_effect_step 0x30007098 0x49 0xe1 0x18 (by decide) (by decide) (by decide)) pre_rip
  have f3 : InstrSpec 0x3000709c [0x4D, 0x09, 0xC1] (fun s => s.RIP = 0x3000709c) (orR64R64Effect 0x3000709c 9 8)
      [.gpr 9, .gpr 8] [] [.reg 9, .flags, .rip] :=
    (orR64R64Effect_footprint 0x3000709c 9 8).toInstrSpec (or_r64_r64_effect_step 0x3000709c 0x4d 0xc1 (by decide) (by decide)) pre_rip
  have f4 : InstrSpec 0x3000709f [0x4C, 0x0F, 0xAF, 0xC2] (fun s => s.RIP = 0x3000709f) (imulR64R64Effect 0x3000709f 4 8 2)
      [.gpr 8, .gpr 2] [] [.reg 8, .flags, .rip] :=
    (imulR64R64Effect_footprint 0x3000709f 4 8 2).toInstrSpec (imul_r64_r64_effect_step 0x3000709f 0x4c (by decide) 0xc2 (by decide)) pre_rip
  have f5 : InstrSpec 0x300070a3 [0x4D, 0x09, 0xC8] (fun s => s.RIP = 0x300070a3) (orR64R64Effect 0x300070a3 8 9)
      [.gpr 8, .gpr 9] [] [.reg 8, .flags, .rip] :=
    (orR64R64Effect_footprint 0x300070a3 8 9).toInstrSpec (or_r64_r64_effect_step 0x300070a3 0x4d 0xc8 (by decide) (by decide)) pre_rip
  have f6 : InstrSpec 0x300070a6 [0x49, 0x21, 0xF0] (fun s => s.RIP = 0x300070a6) (andR64R64Effect 0x300070a6 8 6)
      [.gpr 8, .gpr 6] [] [.reg 8, .flags, .rip] :=
    (andR64R64Effect_footprint 0x300070a6 8 6).toInstrSpec (and_r64_r64_effect_step 0x300070a6 0x49 0xf0 (by decide) (by decide)) pre_rip
  have f7 : InstrSpec 0x300070a9 [0x4D, 0x89, 0xC1] (fun s => s.RIP = 0x300070a9) (movR64R64Effect 0x300070a9 9 8)
      [.gpr 8] [] [.reg 9, .rip] :=
    (movR64R64Effect_footprint 0x300070a9 9 8).toInstrSpec (mov_r64_r64_effect_step 0x300070a9 0x4d 0xc1 (by decide) (by decide)) pre_rip
  have f8 : InstrSpec 0x300070ac [0x49, 0xC1, 0xE1, 0x06] (fun s => s.RIP = 0x300070ac) (shlR64Effect 0x300070ac 4 9 6)
      [.gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 9, .flags, .rip] :=
    (shlR64Effect_footprint 0x300070ac 4 9 6).toInstrSpec (shl_r64_imm8_effect_step 0x300070ac 0x49 0xe1 0x6 (by decide) (by decide) (by decide)) pre_rip
  have f9 : InstrSpec 0x300070b0 [0x4D, 0x09, 0xC1] (fun s => s.RIP = 0x300070b0) (orR64R64Effect 0x300070b0 9 8)
      [.gpr 9, .gpr 8] [] [.reg 9, .flags, .rip] :=
    (orR64R64Effect_footprint 0x300070b0 9 8).toInstrSpec (or_r64_r64_effect_step 0x300070b0 0x4d 0xc1 (by decide) (by decide)) pre_rip
  have f10 : InstrSpec 0x300070b3 [0x4D, 0x89, 0xC2] (fun s => s.RIP = 0x300070b3) (movR64R64Effect 0x300070b3 10 8)
      [.gpr 8] [] [.reg 10, .rip] :=
    (movR64R64Effect_footprint 0x300070b3 10 8).toInstrSpec (mov_r64_r64_effect_step 0x300070b3 0x4d 0xc2 (by decide) (by decide)) pre_rip
  have f11 : InstrSpec 0x300070b6 [0x49, 0xC1, 0xE2, 0x09] (fun s => s.RIP = 0x300070b6) (shlR64Effect 0x300070b6 4 10 9)
      [.gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    (shlR64Effect_footprint 0x300070b6 4 10 9).toInstrSpec (shl_r64_imm8_effect_step 0x300070b6 0x49 0xe2 0x9 (by decide) (by decide) (by decide)) pre_rip
  have f12 : InstrSpec 0x300070ba [0x4F, 0x8D, 0x04, 0xC2] (fun s => s.RIP = 0x300070ba) (leaR64Effect 0x300070ba 8 (.sib 10 (some 8) 3 .none))
      [.gpr 10, .gpr 8] [] [.reg 8, .rip] :=
    (leaR64Effect_footprint 0x300070ba 8 (.sib 10 (some 8) 3 .none)).toInstrSpec (lea_r64_effect_step 0x300070ba 0x4f (by decide) 0 (.sib 10 (some 8) 3 .none) (by decide) (by decide) (by decide)) pre_rip
  have f13 : InstrSpec 0x300070be [0x4D, 0x09, 0xC8] (fun s => s.RIP = 0x300070be) (orR64R64Effect 0x300070be 8 9)
      [.gpr 8, .gpr 9] [] [.reg 8, .flags, .rip] :=
    (orR64R64Effect_footprint 0x300070be 8 9).toInstrSpec (or_r64_r64_effect_step 0x300070be 0x4d 0xc8 (by decide) (by decide)) pre_rip
  have f14 : InstrSpec 0x300070c1 [0x49, 0x21, 0xF8] (fun s => s.RIP = 0x300070c1) (andR64R64Effect 0x300070c1 8 7)
      [.gpr 8, .gpr 7] [] [.reg 8, .flags, .rip] :=
    (andR64R64Effect_footprint 0x300070c1 8 7).toInstrSpec (and_r64_r64_effect_step 0x300070c1 0x49 0xf8 (by decide) (by decide)) pre_rip
  have f15 : InstrSpec 0x300070c4 [0x4F, 0x8D, 0x04, 0x80] (fun s => s.RIP = 0x300070c4) (leaR64Effect 0x300070c4 8 (.sib 8 (some 8) 2 .none))
      [.gpr 8, .gpr 8] [] [.reg 8, .rip] :=
    (leaR64Effect_footprint 0x300070c4 8 (.sib 8 (some 8) 2 .none)).toInstrSpec (lea_r64_effect_step 0x300070c4 0x4f (by decide) 0 (.sib 8 (some 8) 2 .none) (by decide) (by decide) (by decide)) pre_rip
  have f16 : InstrSpec 0x300070c8 [0x4F, 0x8D, 0x04, 0x40] (fun s => s.RIP = 0x300070c8) (leaR64Effect 0x300070c8 8 (.sib 8 (some 8) 1 .none))
      [.gpr 8, .gpr 8] [] [.reg 8, .rip] :=
    (leaR64Effect_footprint 0x300070c8 8 (.sib 8 (some 8) 1 .none)).toInstrSpec (lea_r64_effect_step 0x300070c8 0x4f (by decide) 0 (.sib 8 (some 8) 1 .none) (by decide) (by decide) (by decide)) pre_rip
  have f17 : InstrSpec 0x300070cc [0x4C, 0x89, 0x84, 0xCC, 0x18, 0x04, 0x00, 0x00] (StorePre 0x300070cc 8 (fun s => AddrMode.addr (.sib 4 (some 1) 3 (.d32 0x418)) s (0x300070cc + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x300070cc 8 (.sib 4 (some 1) 3 (.d32 0x418)))
      [.gpr 8, .gpr 4, .gpr 1] [] [.rip] :=
    (movM64R64Effect_footprint 0x300070cc 8 (.sib 4 (some 1) 3 (.d32 0x418))).toInstrSpec (mov_m64_r64_effect_step 0x300070cc 0x4c (by decide) 0 (.sib 4 (some 1) 3 (.d32 0x418)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f18 : InstrSpec 0x300070d4 [0x48, 0xFF, 0xC1] (fun s => s.RIP = 0x300070d4) (incR64Effect 0x300070d4 1)
      [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 1, .flags, .rip] :=
    (incR64Effect_footprint 0x300070d4 1).toInstrSpec (inc_r64_effect_step 0x300070d4 0x48 0xc1 (by decide) (by decide) (by decide)) pre_rip
  have f19 : InstrSpec 0x300070d7 [0x48, 0x83, 0xF9, 0x58] (fun s => s.RIP = 0x300070d7) (cmpR64Imm8Effect 0x300070d7 1 0x58)
      [.gpr 1] [] [.flags, .rip] :=
    (cmpR64Imm8Effect_footprint 0x300070d7 1 0x58).toInstrSpec (cmp_r64_imm8_effect_step 0x300070d7 0x48 0xf9 0x58 (by decide) (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007095) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 53), (9, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007098) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 53), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000709c) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 53), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000709f) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300070a3) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 63), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300070a6) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f6 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300070a9) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f7 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 68) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300070ac) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 69) (RestInside.out (n := 69) f8 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 70) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 69), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300070b0) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f9 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 71), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300070b3) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f10 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 71), (10, 73), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300070b6) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f11 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 71), (10, 75), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300070ba) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f12 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 77), (9, 71), (10, 75), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300070be) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f13 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 79), (9, 71), (10, 75), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300070c1) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.out (n := 81) f14 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 82) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 81), (9, 71), (10, 75), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300070c4) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 83) (RestInside.out (n := 83) f15 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 84) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 83), (9, 71), (10, 75), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300070c8) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 85) (RestInside.out (n := 85) f16 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 86) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 85), (9, 71), (10, 75), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300070cc) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 87) (RestInside.exec (n := 87) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 85), (9, 71), (10, 75), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300070d4) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 88) (RestInside.out (n := 88) f18 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 89) (ρ' := [(0, 0), (1, 88), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 85), (9, 71), (10, 75), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300070d7) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 90) (RestInside.out (n := 90) f19 (.flag .ZF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 91) (ρ' := [(0, 0), (1, 88), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 85), (9, 71), (10, 75), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 90), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300070db) f19 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l107090_1 code

theorem block_l107090 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l107090 :=
  Rest.liftedBlock (rest_l107090 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l107090 x hx)

theorem rest_l1070dd [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x300070dd bytes_l1070dd) (entryMap (live .l1070dd))
      5 0x300070dd bytes_l1070dd b_l1070dd := by
  have f0 : InstrSpec 0x300070dd [0x48, 0x89, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00] (StorePre 0x300070dd 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x150)) s (0x300070dd + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x300070dd 0 (.sib 4 none 0 (.d32 0x150)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300070dd 0 (.sib 4 none 0 (.d32 0x150))).toInstrSpec (mov_m64_r64_effect_step 0x300070dd 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x150)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f1 : InstrSpec 0x300070e5 [0x48, 0x8D, 0xBC, 0x24, 0x58, 0x01, 0x00, 0x00] (fun s => s.RIP = 0x300070e5) (leaR64Effect 0x300070e5 7 (.sib 4 none 0 (.d32 0x158)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (leaR64Effect_footprint 0x300070e5 7 (.sib 4 none 0 (.d32 0x158))).toInstrSpec (lea_r64_effect_step 0x300070e5 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0x158)) (by decide) (by decide) (by decide)) pre_rip
  have f2 : InstrSpec 0x300070ed [0x48, 0x8D, 0xB4, 0x24, 0x18, 0x04, 0x00, 0x00] (fun s => s.RIP = 0x300070ed) (leaR64Effect 0x300070ed 6 (.sib 4 none 0 (.d32 0x418)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (leaR64Effect_footprint 0x300070ed 6 (.sib 4 none 0 (.d32 0x418))).toInstrSpec (lea_r64_effect_step 0x300070ed 0x48 (by decide) 6 (.sib 4 none 0 (.d32 0x418)) (by decide) (by decide) (by decide)) pre_rip
  have f3 : InstrSpec 0x300070f5 [0xBA, 0xC0, 0x02, 0x00, 0x00] (fun s => s.RIP = 0x300070f5) (movR32Imm32Effect 0x300070f5 5 2 0x2c0)
      [] [] [.reg 2, .rip] :=
    (movR32Imm32Effect_footprint 0x300070f5 5 2 0x2c0).toInstrSpec (mov_r32_imm32_effect_step 0x300070f5 0xba (by decide) 0x2c0) pre_rip
  have f4 : InstrSpec 0x300070fa [0xFF, 0x15, 0x08, 0xA1, 0xff, 0x00] (GoesTo (CallMemPre 0x300070fa (.rip 0xffa108)) (callEffect (callMemPtr 0x300070fa (.rip 0xffa108)) (0x300070fa + BitVec.ofNat 64 (callMemLen (.rip 0xffa108)))) 0x30003f00) (callEffect (callMemPtr 0x300070fa (.rip 0xffa108)) (0x300070fa + BitVec.ofNat 64 (callMemLen (.rip 0xffa108))))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callMemEffect_footprint 0x300070fa (.rip 0xffa108)).toInstrSpec (call_m64_effect_step 0x300070fa (.rip 0xffa108) (by decide) (by decide) (by decide)) (CallMemPre.of_addr rfl (by aes_lift_reads))).goesTo 0x30003f00
  refine Rest.ofInside (n := 53) (RestInside.exec (n := 53) (ρ' := [(0, 0), (3, 3), (4, 4), (5, 5), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300070e5) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 54) (RestInside.out (n := 54) f1 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 55) (ρ' := [(0, 0), (3, 3), (4, 4), (5, 5), (7, 54), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300070ed) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 56) (RestInside.out (n := 56) f2 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 57) (ρ' := [(0, 0), (3, 3), (4, 4), (5, 5), (6, 56), (7, 54), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300070f5) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 58) (RestInside.out (n := 58) f3 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 59) (ρ' := [(0, 0), (2, 58), (3, 3), (4, 4), (5, 5), (6, 56), (7, 54), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300070fa) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 60) (RestInside.out (n := 60) f4 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 61) (ρ' := [(0, 0), (2, 58), (3, 3), (4, 60), (5, 5), (6, 56), (7, 54), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30003f00) f4 (fun _ h => h.2) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 62) (by decide) (by decide) rfl rfl

theorem block_l1070dd [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l1070dd :=
  Rest.liftedBlock (rest_l1070dd code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l1070dd x hx)

theorem rest_l107100 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30007100 bytes_l107100) (entryMap (live .l107100))
      14 0x30007100 bytes_l107100 b_l107100 := by
  have f0 : InstrSpec 0x30007100 [0x4C, 0x8B, 0x0B] (LoadPre 0x30007100 (fun s => AddrMode.addr (.base 3 .none) s (0x30007100 + BitVec.ofNat 64 3)) 8) (movR64M64Effect 0x30007100 9 (.base 3 .none))
      [.gpr 3] [] [.reg 9, .rip] :=
    (movR64M64Effect_footprint 0x30007100 9 (.base 3 .none)).toInstrSpec (mov_r64_m64_effect_step 0x30007100 0x4c (by decide) 1 (.base 3 .none) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x30007103 [0x48, 0x8B, 0x43, 0x08] (LoadPre 0x30007103 (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s (0x30007103 + BitVec.ofNat 64 4)) 8) (movR64M64Effect 0x30007103 0 (.base 3 (.d8 0x8)))
      [.gpr 3] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30007103 0 (.base 3 (.d8 0x8))).toInstrSpec (mov_r64_m64_effect_step 0x30007103 0x48 (by decide) 0 (.base 3 (.d8 0x8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f2 : InstrSpec 0x30007107 [0x48, 0x89, 0x84, 0x24, 0xF0, 0x00, 0x00, 0x00] (StorePre 0x30007107 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xf0)) s (0x30007107 + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x30007107 0 (.sib 4 none 0 (.d32 0xf0)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007107 0 (.sib 4 none 0 (.d32 0xf0))).toInstrSpec (mov_m64_r64_effect_step 0x30007107 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0xf0)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f3 : InstrSpec 0x3000710f [0x48, 0x8B, 0x53, 0x10] (LoadPre 0x3000710f (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s (0x3000710f + BitVec.ofNat 64 4)) 8) (movR64M64Effect 0x3000710f 2 (.base 3 (.d8 0x10)))
      [.gpr 3] [] [.reg 2, .rip] :=
    (movR64M64Effect_footprint 0x3000710f 2 (.base 3 (.d8 0x10))).toInstrSpec (mov_r64_m64_effect_step 0x3000710f 0x48 (by decide) 2 (.base 3 (.d8 0x10)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f4 : InstrSpec 0x30007113 [0x48, 0x8B, 0x43, 0x18] (LoadPre 0x30007113 (fun s => AddrMode.addr (.base 3 (.d8 0x18)) s (0x30007113 + BitVec.ofNat 64 4)) 8) (movR64M64Effect 0x30007113 0 (.base 3 (.d8 0x18)))
      [.gpr 3] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30007113 0 (.base 3 (.d8 0x18))).toInstrSpec (mov_r64_m64_effect_step 0x30007113 0x48 (by decide) 0 (.base 3 (.d8 0x18)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x30007117 [0x48, 0x89, 0xC1] (fun s => s.RIP = 0x30007117) (movR64R64Effect 0x30007117 1 0)
      [.gpr 0] [] [.reg 1, .rip] :=
    (movR64R64Effect_footprint 0x30007117 1 0).toInstrSpec (mov_r64_r64_effect_step 0x30007117 0x48 0xc1 (by decide) (by decide)) pre_rip
  have f6 : InstrSpec 0x3000711a [0x48, 0xC1, 0xE9, 0x02] (fun s => s.RIP = 0x3000711a) (shrR64Effect 0x3000711a 4 1 2)
      [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 1, .flags, .rip] :=
    (shrR64Effect_footprint 0x3000711a 4 1 2).toInstrSpec (shr_r64_imm8_effect_step 0x3000711a 0x48 0xe9 0x2 (by decide) (by decide) (by decide)) pre_rip
  have f7 : InstrSpec 0x3000711e [0x48, 0x89, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00] (StorePre 0x3000711e 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x140)) s (0x3000711e + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x3000711e 0 (.sib 4 none 0 (.d32 0x140)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x3000711e 0 (.sib 4 none 0 (.d32 0x140))).toInstrSpec (mov_m64_r64_effect_step 0x3000711e 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f8 : InstrSpec 0x30007126 [0x83, 0xE0, 0x03] (fun s => s.RIP = 0x30007126) (andR32Imm8Effect 0x30007126 3 0 0x3)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    (andR32Imm8Effect_footprint 0x30007126 3 0 0x3).toInstrSpec (and_r32_imm8_effect_step 0x30007126 0xe0 0x3 (by decide) (by decide)) pre_rip
  have f9 : InstrSpec 0x30007129 [0x48, 0x89, 0x84, 0x24, 0xE8, 0x00, 0x00, 0x00] (StorePre 0x30007129 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe8)) s (0x30007129 + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x30007129 0 (.sib 4 none 0 (.d32 0xe8)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007129 0 (.sib 4 none 0 (.d32 0xe8))).toInstrSpec (mov_m64_r64_effect_step 0x30007129 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0xe8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f10 : InstrSpec 0x30007131 [0x48, 0x89, 0x8C, 0x24, 0x48, 0x01, 0x00, 0x00] (StorePre 0x30007131 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x148)) s (0x30007131 + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x30007131 1 (.sib 4 none 0 (.d32 0x148)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007131 1 (.sib 4 none 0 (.d32 0x148))).toInstrSpec (mov_m64_r64_effect_step 0x30007131 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0x148)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f11 : InstrSpec 0x30007139 [0x48, 0x85, 0xC9] (fun s => s.RIP = 0x30007139) (testR64R64Effect 0x30007139 1 1)
      [.gpr 1, .gpr 1] [] [.flags, .rip] :=
    (testR64R64Effect_footprint 0x30007139 1 1).toInstrSpec (test_r64_r64_effect_step 0x30007139 0x48 0xc9 (by decide) (by decide)) pre_rip
  have f12 : InstrSpec 0x3000713c [0x4C, 0x89, 0x8C, 0x24, 0xF8, 0x00, 0x00, 0x00] (StorePre 0x3000713c 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xf8)) s (0x3000713c + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x3000713c 9 (.sib 4 none 0 (.d32 0xf8)))
      [.gpr 9, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x3000713c 9 (.sib 4 none 0 (.d32 0xf8))).toInstrSpec (mov_m64_r64_effect_step 0x3000713c 0x4c (by decide) 1 (.sib 4 none 0 (.d32 0xf8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007103) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007107) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.exec (n := 57) (ρ' := [(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000710f) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 58) (RestInside.out (n := 58) f3 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 59) (ρ' := [(0, 55), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007113) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 60) (RestInside.out (n := 60) f4 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 61) (ρ' := [(0, 60), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007117) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 62) (RestInside.out (n := 62) f5 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 63) (ρ' := [(0, 60), (1, 62), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000711a) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 64) (RestInside.out (n := 64) f6 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 65) (ρ' := [(0, 60), (1, 64), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000711e) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 66) (RestInside.exec (n := 66) (ρ' := [(0, 60), (1, 64), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007126) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f8 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 68) (ρ' := [(0, 67), (1, 64), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007129) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 69) (RestInside.exec (n := 69) (ρ' := [(0, 67), (1, 64), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007131) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 70) (RestInside.exec (n := 70) (ρ' := [(0, 67), (1, 64), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007139) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f11 (.flag .ZF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 67), (1, 64), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000713c) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.exec (n := 73) (ρ' := [(0, 67), (1, 64), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007144) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact Rest.jcc (n := 74) (jcc_rel32_effect_step 0x30007144 4 0xf15) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem block_l107100 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l107100 :=
  Rest.liftedBlock (rest_l107100 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l107100 x hx)

theorem rest_l10714a [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x3000714a bytes_l10714a) (entryMap (live .l10714a))
      3 0x3000714a bytes_l10714a b_l10714a := by
  have f0 : InstrSpec 0x3000714a [0x48, 0xC7, 0x84, 0x24, 0xE0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (StorePre 0x3000714a 12 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe0)) s (0x3000714a + BitVec.ofNat 64 12)) 8) (movM64Imm32Effect 0x3000714a (.sib 4 none 0 (.d32 0xe0)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x3000714a (.sib 4 none 0 (.d32 0xe0)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x3000714a 0x48 (by decide) (.sib 4 none 0 (.d32 0xe0)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f1 : InstrSpec 0x30007156 [0x48, 0x89, 0x94, 0x24, 0xD8, 0x00, 0x00, 0x00] (StorePre 0x30007156 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd8)) s (0x30007156 + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x30007156 2 (.sib 4 none 0 (.d32 0xd8)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007156 2 (.sib 4 none 0 (.d32 0xd8))).toInstrSpec (mov_m64_r64_effect_step 0x30007156 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0xd8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 53) (RestInside.exec (n := 53) (ρ' := [(2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007156) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 54) (RestInside.exec (n := 54) (ρ' := [(2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000715e) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact Rest.jmp (n := 55) (jmp_rel32_effect_step 0x3000715e 0x8a5 (by decide)) (List.cons_ne_nil _ _) (by decide) rfl

theorem block_l10714a [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l10714a :=
  Rest.liftedBlock (rest_l10714a code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l10714a x hx)

theorem rest_l107170_3 [Bindings] (code : CodeMap) :
    Rest (n := 166) code lifted (codeRange 0x30007170 bytes_l107170) [(0, 0), (1, 1), (2, 164), (3, 74), (4, 4), (5, 56), (6, 151), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]
      20 0x3000724f bytes_l107170_3 b_l107170_3 := by
  have f60 : InstrSpec 0x3000724f [0x48, 0x31, 0xCA] (fun s => s.RIP = 0x3000724f) (xorR64R64Effect 0x3000724f 2 1)
      [.gpr 2, .gpr 1] [] [.reg 2, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x3000724f 2 1).toInstrSpec (xor_r64_r64_effect_step 0x3000724f 0x48 0xca (by decide) (by decide)) pre_rip
  have f61 : InstrSpec 0x30007252 [0x4C, 0x21, 0xF2] (fun s => s.RIP = 0x30007252) (andR64R64Effect 0x30007252 2 14)
      [.gpr 2, .gpr 14] [] [.reg 2, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30007252 2 14).toInstrSpec (and_r64_r64_effect_step 0x30007252 0x4c 0xf2 (by decide) (by decide)) pre_rip
  have f62 : InstrSpec 0x30007255 [0x48, 0x89, 0xD6] (fun s => s.RIP = 0x30007255) (movR64R64Effect 0x30007255 6 2)
      [.gpr 2] [] [.reg 6, .rip] :=
    (movR64R64Effect_footprint 0x30007255 6 2).toInstrSpec (mov_r64_r64_effect_step 0x30007255 0x48 0xd6 (by decide) (by decide)) pre_rip
  have f63 : InstrSpec 0x30007258 [0x48, 0xC1, 0xE6, 0x08] (fun s => s.RIP = 0x30007258) (shlR64Effect 0x30007258 4 6 8)
      [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 6, .flags, .rip] :=
    (shlR64Effect_footprint 0x30007258 4 6 8).toInstrSpec (shl_r64_imm8_effect_step 0x30007258 0x48 0xe6 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f64 : InstrSpec 0x3000725c [0x48, 0x01, 0xD6] (fun s => s.RIP = 0x3000725c) (addR64R64Effect 0x3000725c 6 2)
      [.gpr 6, .gpr 2] [] [.reg 6, .flags, .rip] :=
    (addR64R64Effect_footprint 0x3000725c 6 2).toInstrSpec (add_r64_r64_effect_step 0x3000725c 0x48 0xd6 (by decide) (by decide)) pre_rip
  have f65 : InstrSpec 0x3000725f [0x48, 0x31, 0xCE] (fun s => s.RIP = 0x3000725f) (xorR64R64Effect 0x3000725f 6 1)
      [.gpr 6, .gpr 1] [] [.reg 6, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x3000725f 6 1).toInstrSpec (xor_r64_r64_effect_step 0x3000725f 0x48 0xce (by decide) (by decide)) pre_rip
  have f66 : InstrSpec 0x30007262 [0x48, 0x89, 0x74, 0x24, 0x38] (StorePre 0x30007262 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x30007262 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007262 6 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007262 6 (.sib 4 none 0 (.d8 0x38))).toInstrSpec (mov_m64_r64_effect_step 0x30007262 0x48 (by decide) 6 (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f67 : InstrSpec 0x30007267 [0x48, 0x89, 0xC1] (fun s => s.RIP = 0x30007267) (movR64R64Effect 0x30007267 1 0)
      [.gpr 0] [] [.reg 1, .rip] :=
    (movR64R64Effect_footprint 0x30007267 1 0).toInstrSpec (mov_r64_r64_effect_step 0x30007267 0x48 0xc1 (by decide) (by decide)) pre_rip
  have f68 : InstrSpec 0x3000726a [0x48, 0xC1, 0xE9, 0x08] (fun s => s.RIP = 0x3000726a) (shrR64Effect 0x3000726a 4 1 8)
      [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 1, .flags, .rip] :=
    (shrR64Effect_footprint 0x3000726a 4 1 8).toInstrSpec (shr_r64_imm8_effect_step 0x3000726a 0x48 0xe9 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f69 : InstrSpec 0x3000726e [0x48, 0x31, 0xC1] (fun s => s.RIP = 0x3000726e) (xorR64R64Effect 0x3000726e 1 0)
      [.gpr 1, .gpr 0] [] [.reg 1, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x3000726e 1 0).toInstrSpec (xor_r64_r64_effect_step 0x3000726e 0x48 0xc1 (by decide) (by decide)) pre_rip
  have f70 : InstrSpec 0x30007271 [0x4C, 0x21, 0xF1] (fun s => s.RIP = 0x30007271) (andR64R64Effect 0x30007271 1 14)
      [.gpr 1, .gpr 14] [] [.reg 1, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30007271 1 14).toInstrSpec (and_r64_r64_effect_step 0x30007271 0x4c 0xf1 (by decide) (by decide)) pre_rip
  have f71 : InstrSpec 0x30007274 [0x48, 0x89, 0xCA] (fun s => s.RIP = 0x30007274) (movR64R64Effect 0x30007274 2 1)
      [.gpr 1] [] [.reg 2, .rip] :=
    (movR64R64Effect_footprint 0x30007274 2 1).toInstrSpec (mov_r64_r64_effect_step 0x30007274 0x48 0xca (by decide) (by decide)) pre_rip
  have f72 : InstrSpec 0x30007277 [0x48, 0xC1, 0xE2, 0x08] (fun s => s.RIP = 0x30007277) (shlR64Effect 0x30007277 4 2 8)
      [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    (shlR64Effect_footprint 0x30007277 4 2 8).toInstrSpec (shl_r64_imm8_effect_step 0x30007277 0x48 0xe2 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f73 : InstrSpec 0x3000727b [0x48, 0x01, 0xCA] (fun s => s.RIP = 0x3000727b) (addR64R64Effect 0x3000727b 2 1)
      [.gpr 2, .gpr 1] [] [.reg 2, .flags, .rip] :=
    (addR64R64Effect_footprint 0x3000727b 2 1).toInstrSpec (add_r64_r64_effect_step 0x3000727b 0x48 0xca (by decide) (by decide)) pre_rip
  have f74 : InstrSpec 0x3000727e [0x48, 0x31, 0xC2] (fun s => s.RIP = 0x3000727e) (xorR64R64Effect 0x3000727e 2 0)
      [.gpr 2, .gpr 0] [] [.reg 2, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x3000727e 2 0).toInstrSpec (xor_r64_r64_effect_step 0x3000727e 0x48 0xc2 (by decide) (by decide)) pre_rip
  have f75 : InstrSpec 0x30007281 [0x48, 0x89, 0x54, 0x24, 0x40] (StorePre 0x30007281 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x30007281 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007281 2 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007281 2 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (mov_m64_r64_effect_step 0x30007281 0x48 (by decide) 2 (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f76 : InstrSpec 0x30007286 [0xBE, 0x08, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30007286) (movR32Imm32Effect 0x30007286 5 6 0x8)
      [] [] [.reg 6, .rip] :=
    (movR32Imm32Effect_footprint 0x30007286 5 6 0x8).toInstrSpec (mov_r32_imm32_effect_step 0x30007286 0xbe (by decide) 0x8) pre_rip
  have f77 : InstrSpec 0x3000728b [0x48, 0x8D, 0x5C, 0x24, 0x08] (fun s => s.RIP = 0x3000728b) (leaR64Effect 0x3000728b 3 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (leaR64Effect_footprint 0x3000728b 3 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (lea_r64_effect_step 0x3000728b 0x48 (by decide) 3 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) pre_rip
  have f78 : InstrSpec 0x30007290 [0x48, 0x89, 0xDF] (fun s => s.RIP = 0x30007290) (movR64R64Effect 0x30007290 7 3)
      [.gpr 3] [] [.reg 7, .rip] :=
    (movR64R64Effect_footprint 0x30007290 7 3).toInstrSpec (mov_r64_r64_effect_step 0x30007290 0x48 0xdf (by decide) (by decide)) pre_rip
  have f79 : InstrSpec 0x30007293 [0xE8, 0xF8, 0x9B, 0xFF, 0xFF] (PushPre 0x30007293 5) (callEffect (fun _ => 0x30000e90) 0x30007298)
      [.gpr 4] [] [.reg 4, .rip] :=
    (callEffect_footprint 0x30007293 0x30000e90 0x30007298).toInstrSpec (call_rel32_effect_step 0x30007293 0xffff9bf8 (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 166) (RestInside.out (n := 166) f60 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 167) (ρ' := [(0, 0), (1, 1), (2, 166), (3, 74), (4, 4), (5, 56), (6, 151), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007252) f60 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 168) (RestInside.out (n := 168) f61 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 169) (ρ' := [(0, 0), (1, 1), (2, 168), (3, 74), (4, 4), (5, 56), (6, 151), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007255) f61 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 170) (RestInside.out (n := 170) f62 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 171) (ρ' := [(0, 0), (1, 1), (2, 168), (3, 74), (4, 4), (5, 56), (6, 170), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007258) f62 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 172) (RestInside.out (n := 172) f63 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 173) (ρ' := [(0, 0), (1, 1), (2, 168), (3, 74), (4, 4), (5, 56), (6, 172), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000725c) f63 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 174) (RestInside.out (n := 174) f64 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 175) (ρ' := [(0, 0), (1, 1), (2, 168), (3, 74), (4, 4), (5, 56), (6, 174), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000725f) f64 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 176) (RestInside.out (n := 176) f65 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 177) (ρ' := [(0, 0), (1, 1), (2, 168), (3, 74), (4, 4), (5, 56), (6, 176), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007262) f65 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 178) (RestInside.exec (n := 178) (ρ' := [(0, 0), (1, 1), (2, 168), (3, 74), (4, 4), (5, 56), (6, 176), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007267) f66 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 179) (RestInside.out (n := 179) f67 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 180) (ρ' := [(0, 0), (1, 179), (2, 168), (3, 74), (4, 4), (5, 56), (6, 176), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000726a) f67 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 181) (RestInside.out (n := 181) f68 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 182) (ρ' := [(0, 0), (1, 181), (2, 168), (3, 74), (4, 4), (5, 56), (6, 176), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000726e) f68 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 183) (RestInside.out (n := 183) f69 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 184) (ρ' := [(0, 0), (1, 183), (2, 168), (3, 74), (4, 4), (5, 56), (6, 176), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007271) f69 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 185) (RestInside.out (n := 185) f70 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 186) (ρ' := [(0, 0), (1, 185), (2, 168), (3, 74), (4, 4), (5, 56), (6, 176), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007274) f70 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 187) (RestInside.out (n := 187) f71 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 188) (ρ' := [(0, 0), (1, 185), (2, 187), (3, 74), (4, 4), (5, 56), (6, 176), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007277) f71 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 189) (RestInside.out (n := 189) f72 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 190) (ρ' := [(0, 0), (1, 185), (2, 189), (3, 74), (4, 4), (5, 56), (6, 176), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000727b) f72 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 191) (RestInside.out (n := 191) f73 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 192) (ρ' := [(0, 0), (1, 185), (2, 191), (3, 74), (4, 4), (5, 56), (6, 176), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000727e) f73 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 193) (RestInside.out (n := 193) f74 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 194) (ρ' := [(0, 0), (1, 185), (2, 193), (3, 74), (4, 4), (5, 56), (6, 176), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007281) f74 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 195) (RestInside.exec (n := 195) (ρ' := [(0, 0), (1, 185), (2, 193), (3, 74), (4, 4), (5, 56), (6, 176), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007286) f75 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 196) (RestInside.out (n := 196) f76 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 197) (ρ' := [(0, 0), (1, 185), (2, 193), (3, 74), (4, 4), (5, 56), (6, 196), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000728b) f76 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 198) (RestInside.out (n := 198) f77 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 199) (ρ' := [(0, 0), (1, 185), (2, 193), (3, 198), (4, 4), (5, 56), (6, 196), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007290) f77 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 200) (RestInside.out (n := 200) f78 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 201) (ρ' := [(0, 0), (1, 185), (2, 193), (3, 198), (4, 4), (5, 56), (6, 196), (7, 200), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007293) f78 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 202) (RestInside.out (n := 202) f79 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 203) (ρ' := [(0, 0), (1, 185), (2, 193), (3, 198), (4, 202), (5, 56), (6, 196), (7, 200), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30000e90) f79 (fun _ _ => rfl) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 204) (by decide) (by decide) rfl rfl

theorem rest_l107170_2 [Bindings] (code : CodeMap) :
    Rest (n := 128) code lifted (codeRange 0x30007170 bytes_l107170) [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 117), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]
      40 0x3000720a bytes_l107170_2 b_l107170_2 := by
  have f40 : InstrSpec 0x3000720a [0x48, 0x89, 0xF7] (fun s => s.RIP = 0x3000720a) (movR64R64Effect 0x3000720a 7 6)
      [.gpr 6] [] [.reg 7, .rip] :=
    (movR64R64Effect_footprint 0x3000720a 7 6).toInstrSpec (mov_r64_r64_effect_step 0x3000720a 0x48 0xf7 (by decide) (by decide)) pre_rip
  have f41 : InstrSpec 0x3000720d [0x48, 0xC1, 0xEF, 0x08] (fun s => s.RIP = 0x3000720d) (shrR64Effect 0x3000720d 4 7 8)
      [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 7, .flags, .rip] :=
    (shrR64Effect_footprint 0x3000720d 4 7 8).toInstrSpec (shr_r64_imm8_effect_step 0x3000720d 0x48 0xef 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f42 : InstrSpec 0x30007211 [0x48, 0x31, 0xF7] (fun s => s.RIP = 0x30007211) (xorR64R64Effect 0x30007211 7 6)
      [.gpr 7, .gpr 6] [] [.reg 7, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007211 7 6).toInstrSpec (xor_r64_r64_effect_step 0x30007211 0x48 0xf7 (by decide) (by decide)) pre_rip
  have f43 : InstrSpec 0x30007214 [0x4C, 0x21, 0xF7] (fun s => s.RIP = 0x30007214) (andR64R64Effect 0x30007214 7 14)
      [.gpr 7, .gpr 14] [] [.reg 7, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30007214 7 14).toInstrSpec (and_r64_r64_effect_step 0x30007214 0x4c 0xf7 (by decide) (by decide)) pre_rip
  have f44 : InstrSpec 0x30007217 [0x49, 0x89, 0xF8] (fun s => s.RIP = 0x30007217) (movR64R64Effect 0x30007217 8 7)
      [.gpr 7] [] [.reg 8, .rip] :=
    (movR64R64Effect_footprint 0x30007217 8 7).toInstrSpec (mov_r64_r64_effect_step 0x30007217 0x49 0xf8 (by decide) (by decide)) pre_rip
  have f45 : InstrSpec 0x3000721a [0x49, 0xC1, 0xE0, 0x08] (fun s => s.RIP = 0x3000721a) (shlR64Effect 0x3000721a 4 8 8)
      [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 8, .flags, .rip] :=
    (shlR64Effect_footprint 0x3000721a 4 8 8).toInstrSpec (shl_r64_imm8_effect_step 0x3000721a 0x49 0xe0 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f46 : InstrSpec 0x3000721e [0x49, 0x01, 0xF8] (fun s => s.RIP = 0x3000721e) (addR64R64Effect 0x3000721e 8 7)
      [.gpr 8, .gpr 7] [] [.reg 8, .flags, .rip] :=
    (addR64R64Effect_footprint 0x3000721e 8 7).toInstrSpec (add_r64_r64_effect_step 0x3000721e 0x49 0xf8 (by decide) (by decide)) pre_rip
  have f47 : InstrSpec 0x30007221 [0x49, 0x31, 0xF0] (fun s => s.RIP = 0x30007221) (xorR64R64Effect 0x30007221 8 6)
      [.gpr 8, .gpr 6] [] [.reg 8, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007221 8 6).toInstrSpec (xor_r64_r64_effect_step 0x30007221 0x49 0xf0 (by decide) (by decide)) pre_rip
  have f48 : InstrSpec 0x30007224 [0x4C, 0x89, 0x44, 0x24, 0x28] (StorePre 0x30007224 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x30007224 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007224 8 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 8, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007224 8 (.sib 4 none 0 (.d8 0x28))).toInstrSpec (mov_m64_r64_effect_step 0x30007224 0x4c (by decide) 0 (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f49 : InstrSpec 0x30007229 [0x48, 0x89, 0xD6] (fun s => s.RIP = 0x30007229) (movR64R64Effect 0x30007229 6 2)
      [.gpr 2] [] [.reg 6, .rip] :=
    (movR64R64Effect_footprint 0x30007229 6 2).toInstrSpec (mov_r64_r64_effect_step 0x30007229 0x48 0xd6 (by decide) (by decide)) pre_rip
  have f50 : InstrSpec 0x3000722c [0x48, 0xC1, 0xEE, 0x08] (fun s => s.RIP = 0x3000722c) (shrR64Effect 0x3000722c 4 6 8)
      [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 6, .flags, .rip] :=
    (shrR64Effect_footprint 0x3000722c 4 6 8).toInstrSpec (shr_r64_imm8_effect_step 0x3000722c 0x48 0xee 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f51 : InstrSpec 0x30007230 [0x48, 0x31, 0xD6] (fun s => s.RIP = 0x30007230) (xorR64R64Effect 0x30007230 6 2)
      [.gpr 6, .gpr 2] [] [.reg 6, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007230 6 2).toInstrSpec (xor_r64_r64_effect_step 0x30007230 0x48 0xd6 (by decide) (by decide)) pre_rip
  have f52 : InstrSpec 0x30007233 [0x4C, 0x21, 0xF6] (fun s => s.RIP = 0x30007233) (andR64R64Effect 0x30007233 6 14)
      [.gpr 6, .gpr 14] [] [.reg 6, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30007233 6 14).toInstrSpec (and_r64_r64_effect_step 0x30007233 0x4c 0xf6 (by decide) (by decide)) pre_rip
  have f53 : InstrSpec 0x30007236 [0x48, 0x89, 0xF7] (fun s => s.RIP = 0x30007236) (movR64R64Effect 0x30007236 7 6)
      [.gpr 6] [] [.reg 7, .rip] :=
    (movR64R64Effect_footprint 0x30007236 7 6).toInstrSpec (mov_r64_r64_effect_step 0x30007236 0x48 0xf7 (by decide) (by decide)) pre_rip
  have f54 : InstrSpec 0x30007239 [0x48, 0xC1, 0xE7, 0x08] (fun s => s.RIP = 0x30007239) (shlR64Effect 0x30007239 4 7 8)
      [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 7, .flags, .rip] :=
    (shlR64Effect_footprint 0x30007239 4 7 8).toInstrSpec (shl_r64_imm8_effect_step 0x30007239 0x48 0xe7 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f55 : InstrSpec 0x3000723d [0x48, 0x01, 0xF7] (fun s => s.RIP = 0x3000723d) (addR64R64Effect 0x3000723d 7 6)
      [.gpr 7, .gpr 6] [] [.reg 7, .flags, .rip] :=
    (addR64R64Effect_footprint 0x3000723d 7 6).toInstrSpec (add_r64_r64_effect_step 0x3000723d 0x48 0xf7 (by decide) (by decide)) pre_rip
  have f56 : InstrSpec 0x30007240 [0x48, 0x31, 0xD7] (fun s => s.RIP = 0x30007240) (xorR64R64Effect 0x30007240 7 2)
      [.gpr 7, .gpr 2] [] [.reg 7, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007240 7 2).toInstrSpec (xor_r64_r64_effect_step 0x30007240 0x48 0xd7 (by decide) (by decide)) pre_rip
  have f57 : InstrSpec 0x30007243 [0x48, 0x89, 0x7C, 0x24, 0x30] (StorePre 0x30007243 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x30007243 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007243 7 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 7, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007243 7 (.sib 4 none 0 (.d8 0x30))).toInstrSpec (mov_m64_r64_effect_step 0x30007243 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f58 : InstrSpec 0x30007248 [0x48, 0x89, 0xCA] (fun s => s.RIP = 0x30007248) (movR64R64Effect 0x30007248 2 1)
      [.gpr 1] [] [.reg 2, .rip] :=
    (movR64R64Effect_footprint 0x30007248 2 1).toInstrSpec (mov_r64_r64_effect_step 0x30007248 0x48 0xca (by decide) (by decide)) pre_rip
  have f59 : InstrSpec 0x3000724b [0x48, 0xC1, 0xEA, 0x08] (fun s => s.RIP = 0x3000724b) (shrR64Effect 0x3000724b 4 2 8)
      [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    (shrR64Effect_footprint 0x3000724b 4 2 8).toInstrSpec (shr_r64_imm8_effect_step 0x3000724b 0x48 0xea 0x8 (by decide) (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 128) (RestInside.out (n := 128) f40 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 129) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 128), (8, 117), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000720d) f40 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 130) (RestInside.out (n := 130) f41 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 131) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 130), (8, 117), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007211) f41 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 132) (RestInside.out (n := 132) f42 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 133) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 132), (8, 117), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007214) f42 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 134) (RestInside.out (n := 134) f43 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 135) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 134), (8, 117), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007217) f43 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 136) (RestInside.out (n := 136) f44 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 137) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 134), (8, 136), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000721a) f44 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 138) (RestInside.out (n := 138) f45 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 139) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 134), (8, 138), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000721e) f45 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 140) (RestInside.out (n := 140) f46 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 141) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 134), (8, 140), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007221) f46 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 142) (RestInside.out (n := 142) f47 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 143) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 134), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007224) f47 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 144) (RestInside.exec (n := 144) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 134), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007229) f48 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 145) (RestInside.out (n := 145) f49 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 146) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 145), (7, 134), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000722c) f49 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 147) (RestInside.out (n := 147) f50 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 148) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 147), (7, 134), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007230) f50 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 149) (RestInside.out (n := 149) f51 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 150) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 149), (7, 134), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007233) f51 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 151) (RestInside.out (n := 151) f52 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 152) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 151), (7, 134), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007236) f52 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 153) (RestInside.out (n := 153) f53 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 154) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 151), (7, 153), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007239) f53 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 155) (RestInside.out (n := 155) f54 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 156) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 151), (7, 155), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000723d) f54 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 157) (RestInside.out (n := 157) f55 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 158) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 151), (7, 157), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007240) f55 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 159) (RestInside.out (n := 159) f56 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 160) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 151), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007243) f56 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 161) (RestInside.exec (n := 161) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 151), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007248) f57 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 162) (RestInside.out (n := 162) f58 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 163) (ρ' := [(0, 0), (1, 1), (2, 162), (3, 74), (4, 4), (5, 56), (6, 151), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000724b) f58 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 164) (RestInside.out (n := 164) f59 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 165) (ρ' := [(0, 0), (1, 1), (2, 164), (3, 74), (4, 4), (5, 56), (6, 151), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000724f) f59 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l107170_3 code

theorem rest_l107170_1 [Bindings] (code : CodeMap) :
    Rest (n := 91) code lifted (codeRange 0x30007170 bytes_l107170) [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 83), (11, 89), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]
      60 0x300071c4 bytes_l107170_1 b_l107170_1 := by
  have f20 : InstrSpec 0x300071c4 [0x4D, 0x31, 0xCB] (fun s => s.RIP = 0x300071c4) (xorR64R64Effect 0x300071c4 11 9)
      [.gpr 11, .gpr 9] [] [.reg 11, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300071c4 11 9).toInstrSpec (xor_r64_r64_effect_step 0x300071c4 0x4d 0xcb (by decide) (by decide)) pre_rip
  have f21 : InstrSpec 0x300071c7 [0x4C, 0x89, 0x5C, 0x24, 0x10] (StorePre 0x300071c7 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x300071c7 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x300071c7 11 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 11, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300071c7 11 (.sib 4 none 0 (.d8 0x10))).toInstrSpec (mov_m64_r64_effect_step 0x300071c7 0x4c (by decide) 3 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f22 : InstrSpec 0x300071cc [0x4D, 0x89, 0xC1] (fun s => s.RIP = 0x300071cc) (movR64R64Effect 0x300071cc 9 8)
      [.gpr 8] [] [.reg 9, .rip] :=
    (movR64R64Effect_footprint 0x300071cc 9 8).toInstrSpec (mov_r64_r64_effect_step 0x300071cc 0x4d 0xc1 (by decide) (by decide)) pre_rip
  have f23 : InstrSpec 0x300071cf [0x49, 0xC1, 0xE9, 0x08] (fun s => s.RIP = 0x300071cf) (shrR64Effect 0x300071cf 4 9 8)
      [.gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 9, .flags, .rip] :=
    (shrR64Effect_footprint 0x300071cf 4 9 8).toInstrSpec (shr_r64_imm8_effect_step 0x300071cf 0x49 0xe9 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f24 : InstrSpec 0x300071d3 [0x4D, 0x31, 0xC1] (fun s => s.RIP = 0x300071d3) (xorR64R64Effect 0x300071d3 9 8)
      [.gpr 9, .gpr 8] [] [.reg 9, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300071d3 9 8).toInstrSpec (xor_r64_r64_effect_step 0x300071d3 0x4d 0xc1 (by decide) (by decide)) pre_rip
  have f25 : InstrSpec 0x300071d6 [0x4D, 0x21, 0xF1] (fun s => s.RIP = 0x300071d6) (andR64R64Effect 0x300071d6 9 14)
      [.gpr 9, .gpr 14] [] [.reg 9, .flags, .rip] :=
    (andR64R64Effect_footprint 0x300071d6 9 14).toInstrSpec (and_r64_r64_effect_step 0x300071d6 0x4d 0xf1 (by decide) (by decide)) pre_rip
  have f26 : InstrSpec 0x300071d9 [0x4D, 0x89, 0xCA] (fun s => s.RIP = 0x300071d9) (movR64R64Effect 0x300071d9 10 9)
      [.gpr 9] [] [.reg 10, .rip] :=
    (movR64R64Effect_footprint 0x300071d9 10 9).toInstrSpec (mov_r64_r64_effect_step 0x300071d9 0x4d 0xca (by decide) (by decide)) pre_rip
  have f27 : InstrSpec 0x300071dc [0x49, 0xC1, 0xE2, 0x08] (fun s => s.RIP = 0x300071dc) (shlR64Effect 0x300071dc 4 10 8)
      [.gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    (shlR64Effect_footprint 0x300071dc 4 10 8).toInstrSpec (shl_r64_imm8_effect_step 0x300071dc 0x49 0xe2 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f28 : InstrSpec 0x300071e0 [0x4D, 0x01, 0xCA] (fun s => s.RIP = 0x300071e0) (addR64R64Effect 0x300071e0 10 9)
      [.gpr 10, .gpr 9] [] [.reg 10, .flags, .rip] :=
    (addR64R64Effect_footprint 0x300071e0 10 9).toInstrSpec (add_r64_r64_effect_step 0x300071e0 0x4d 0xca (by decide) (by decide)) pre_rip
  have f29 : InstrSpec 0x300071e3 [0x4D, 0x31, 0xC2] (fun s => s.RIP = 0x300071e3) (xorR64R64Effect 0x300071e3 10 8)
      [.gpr 10, .gpr 8] [] [.reg 10, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300071e3 10 8).toInstrSpec (xor_r64_r64_effect_step 0x300071e3 0x4d 0xc2 (by decide) (by decide)) pre_rip
  have f30 : InstrSpec 0x300071e6 [0x4C, 0x89, 0x54, 0x24, 0x18] (StorePre 0x300071e6 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x300071e6 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x300071e6 10 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 10, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300071e6 10 (.sib 4 none 0 (.d8 0x18))).toInstrSpec (mov_m64_r64_effect_step 0x300071e6 0x4c (by decide) 2 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f31 : InstrSpec 0x300071eb [0x49, 0x89, 0xF8] (fun s => s.RIP = 0x300071eb) (movR64R64Effect 0x300071eb 8 7)
      [.gpr 7] [] [.reg 8, .rip] :=
    (movR64R64Effect_footprint 0x300071eb 8 7).toInstrSpec (mov_r64_r64_effect_step 0x300071eb 0x49 0xf8 (by decide) (by decide)) pre_rip
  have f32 : InstrSpec 0x300071ee [0x49, 0xC1, 0xE8, 0x08] (fun s => s.RIP = 0x300071ee) (shrR64Effect 0x300071ee 4 8 8)
      [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 8, .flags, .rip] :=
    (shrR64Effect_footprint 0x300071ee 4 8 8).toInstrSpec (shr_r64_imm8_effect_step 0x300071ee 0x49 0xe8 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f33 : InstrSpec 0x300071f2 [0x49, 0x31, 0xF8] (fun s => s.RIP = 0x300071f2) (xorR64R64Effect 0x300071f2 8 7)
      [.gpr 8, .gpr 7] [] [.reg 8, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300071f2 8 7).toInstrSpec (xor_r64_r64_effect_step 0x300071f2 0x49 0xf8 (by decide) (by decide)) pre_rip
  have f34 : InstrSpec 0x300071f5 [0x4D, 0x21, 0xF0] (fun s => s.RIP = 0x300071f5) (andR64R64Effect 0x300071f5 8 14)
      [.gpr 8, .gpr 14] [] [.reg 8, .flags, .rip] :=
    (andR64R64Effect_footprint 0x300071f5 8 14).toInstrSpec (and_r64_r64_effect_step 0x300071f5 0x4d 0xf0 (by decide) (by decide)) pre_rip
  have f35 : InstrSpec 0x300071f8 [0x4D, 0x89, 0xC1] (fun s => s.RIP = 0x300071f8) (movR64R64Effect 0x300071f8 9 8)
      [.gpr 8] [] [.reg 9, .rip] :=
    (movR64R64Effect_footprint 0x300071f8 9 8).toInstrSpec (mov_r64_r64_effect_step 0x300071f8 0x4d 0xc1 (by decide) (by decide)) pre_rip
  have f36 : InstrSpec 0x300071fb [0x49, 0xC1, 0xE1, 0x08] (fun s => s.RIP = 0x300071fb) (shlR64Effect 0x300071fb 4 9 8)
      [.gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 9, .flags, .rip] :=
    (shlR64Effect_footprint 0x300071fb 4 9 8).toInstrSpec (shl_r64_imm8_effect_step 0x300071fb 0x49 0xe1 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f37 : InstrSpec 0x300071ff [0x4D, 0x01, 0xC1] (fun s => s.RIP = 0x300071ff) (addR64R64Effect 0x300071ff 9 8)
      [.gpr 9, .gpr 8] [] [.reg 9, .flags, .rip] :=
    (addR64R64Effect_footprint 0x300071ff 9 8).toInstrSpec (add_r64_r64_effect_step 0x300071ff 0x4d 0xc1 (by decide) (by decide)) pre_rip
  have f38 : InstrSpec 0x30007202 [0x49, 0x31, 0xF9] (fun s => s.RIP = 0x30007202) (xorR64R64Effect 0x30007202 9 7)
      [.gpr 9, .gpr 7] [] [.reg 9, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007202 9 7).toInstrSpec (xor_r64_r64_effect_step 0x30007202 0x49 0xf9 (by decide) (by decide)) pre_rip
  have f39 : InstrSpec 0x30007205 [0x4C, 0x89, 0x4C, 0x24, 0x20] (StorePre 0x30007205 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x30007205 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007205 9 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 9, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007205 9 (.sib 4 none 0 (.d8 0x20))).toInstrSpec (mov_m64_r64_effect_step 0x30007205 0x4c (by decide) 1 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 91) (RestInside.out (n := 91) f20 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 92) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 83), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071c7) f20 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 93) (RestInside.exec (n := 93) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 83), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071cc) f21 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 94) (RestInside.out (n := 94) f22 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 95) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 94), (10, 83), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071cf) f22 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 96) (RestInside.out (n := 96) f23 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 97) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 96), (10, 83), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071d3) f23 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 98) (RestInside.out (n := 98) f24 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 99) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 98), (10, 83), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071d6) f24 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 100) (RestInside.out (n := 100) f25 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 101) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 100), (10, 83), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071d9) f25 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 102) (RestInside.out (n := 102) f26 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 103) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 100), (10, 102), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071dc) f26 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 104) (RestInside.out (n := 104) f27 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 105) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 100), (10, 104), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071e0) f27 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 106) (RestInside.out (n := 106) f28 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 107) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 100), (10, 106), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071e3) f28 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 108) (RestInside.out (n := 108) f29 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 109) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 100), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071e6) f29 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 110) (RestInside.exec (n := 110) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 100), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071eb) f30 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 111) (RestInside.out (n := 111) f31 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 112) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 111), (9, 100), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071ee) f31 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 113) (RestInside.out (n := 113) f32 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 114) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 113), (9, 100), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071f2) f32 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 115) (RestInside.out (n := 115) f33 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 116) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 115), (9, 100), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071f5) f33 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 117) (RestInside.out (n := 117) f34 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 118) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 117), (9, 100), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071f8) f34 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 119) (RestInside.out (n := 119) f35 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 120) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 117), (9, 119), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071fb) f35 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 121) (RestInside.out (n := 121) f36 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 122) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 117), (9, 121), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071ff) f36 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 123) (RestInside.out (n := 123) f37 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 124) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 117), (9, 123), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007202) f37 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 125) (RestInside.out (n := 125) f38 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 126) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 117), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007205) f38 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 127) (RestInside.exec (n := 127) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 117), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000720a) f39 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l107170_2 code

theorem rest_l107170 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30007170 bytes_l107170) (entryMap (live .l107170))
      80 0x30007170 bytes_l107170 b_l107170 := by
  have f0 : InstrSpec 0x30007170 [0x48, 0x8B, 0xAC, 0x24, 0xE0, 0x00, 0x00, 0x00] (LoadPre 0x30007170 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe0)) s (0x30007170 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30007170 5 (.sib 4 none 0 (.d32 0xe0)))
      [.gpr 4] [] [.reg 5, .rip] :=
    (movR64M64Effect_footprint 0x30007170 5 (.sib 4 none 0 (.d32 0xe0))).toInstrSpec (mov_r64_m64_effect_step 0x30007170 0x48 (by decide) 5 (.sib 4 none 0 (.d32 0xe0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x30007178 [0x48, 0x89, 0xAC, 0x24, 0xE0, 0x00, 0x00, 0x00] (StorePre 0x30007178 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe0)) s (0x30007178 + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x30007178 5 (.sib 4 none 0 (.d32 0xe0)))
      [.gpr 5, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007178 5 (.sib 4 none 0 (.d32 0xe0))).toInstrSpec (mov_m64_r64_effect_step 0x30007178 0x48 (by decide) 5 (.sib 4 none 0 (.d32 0xe0)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f2 : InstrSpec 0x30007180 [0x48, 0xC1, 0xE5, 0x06] (fun s => s.RIP = 0x30007180) (shlR64Effect 0x30007180 4 5 6)
      [.gpr 5, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 5, .flags, .rip] :=
    (shlR64Effect_footprint 0x30007180 4 5 6).toInstrSpec (shl_r64_imm8_effect_step 0x30007180 0x48 0xe5 0x6 (by decide) (by decide) (by decide)) pre_rip
  have f3 : InstrSpec 0x30007184 [0x4D, 0x89, 0xD3] (fun s => s.RIP = 0x30007184) (movR64R64Effect 0x30007184 11 10)
      [.gpr 10] [] [.reg 11, .rip] :=
    (movR64R64Effect_footprint 0x30007184 11 10).toInstrSpec (mov_r64_r64_effect_step 0x30007184 0x4d 0xd3 (by decide) (by decide)) pre_rip
  have f4 : InstrSpec 0x30007187 [0x49, 0xC1, 0xEB, 0x08] (fun s => s.RIP = 0x30007187) (shrR64Effect 0x30007187 4 11 8)
      [.gpr 11, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 11, .flags, .rip] :=
    (shrR64Effect_footprint 0x30007187 4 11 8).toInstrSpec (shr_r64_imm8_effect_step 0x30007187 0x49 0xeb 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f5 : InstrSpec 0x3000718b [0x4D, 0x31, 0xD3] (fun s => s.RIP = 0x3000718b) (xorR64R64Effect 0x3000718b 11 10)
      [.gpr 11, .gpr 10] [] [.reg 11, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x3000718b 11 10).toInstrSpec (xor_r64_r64_effect_step 0x3000718b 0x4d 0xd3 (by decide) (by decide)) pre_rip
  have f6 : InstrSpec 0x3000718e [0x49, 0xBE, 0x00, 0x00, 0xFF, 0x00, 0x00, 0x00, 0xFF, 0x00] (fun s => s.RIP = 0x3000718e) (movR64Imm64Effect 0x3000718e 14 0xff000000ff0000)
      [] [] [.reg 14, .rip] :=
    (movR64Imm64Effect_footprint 0x3000718e 14 0xff000000ff0000).toInstrSpec (mov_r64_imm64_effect_step 0x3000718e 0x49 0xbe (by decide) (by decide) 0xff000000ff0000) pre_rip
  have f7 : InstrSpec 0x30007198 [0x4D, 0x21, 0xF3] (fun s => s.RIP = 0x30007198) (andR64R64Effect 0x30007198 11 14)
      [.gpr 11, .gpr 14] [] [.reg 11, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30007198 11 14).toInstrSpec (and_r64_r64_effect_step 0x30007198 0x4d 0xf3 (by decide) (by decide)) pre_rip
  have f8 : InstrSpec 0x3000719b [0x4C, 0x89, 0xDB] (fun s => s.RIP = 0x3000719b) (movR64R64Effect 0x3000719b 3 11)
      [.gpr 11] [] [.reg 3, .rip] :=
    (movR64R64Effect_footprint 0x3000719b 3 11).toInstrSpec (mov_r64_r64_effect_step 0x3000719b 0x4c 0xdb (by decide) (by decide)) pre_rip
  have f9 : InstrSpec 0x3000719e [0x48, 0xC1, 0xE3, 0x08] (fun s => s.RIP = 0x3000719e) (shlR64Effect 0x3000719e 4 3 8)
      [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 3, .flags, .rip] :=
    (shlR64Effect_footprint 0x3000719e 4 3 8).toInstrSpec (shl_r64_imm8_effect_step 0x3000719e 0x48 0xe3 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f10 : InstrSpec 0x300071a2 [0x4C, 0x01, 0xDB] (fun s => s.RIP = 0x300071a2) (addR64R64Effect 0x300071a2 3 11)
      [.gpr 3, .gpr 11] [] [.reg 3, .flags, .rip] :=
    (addR64R64Effect_footprint 0x300071a2 3 11).toInstrSpec (add_r64_r64_effect_step 0x300071a2 0x4c 0xdb (by decide) (by decide)) pre_rip
  have f11 : InstrSpec 0x300071a5 [0x4C, 0x31, 0xD3] (fun s => s.RIP = 0x300071a5) (xorR64R64Effect 0x300071a5 3 10)
      [.gpr 3, .gpr 10] [] [.reg 3, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300071a5 3 10).toInstrSpec (xor_r64_r64_effect_step 0x300071a5 0x4c 0xd3 (by decide) (by decide)) pre_rip
  have f12 : InstrSpec 0x300071a8 [0x48, 0x89, 0x5C, 0x24, 0x08] (StorePre 0x300071a8 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x300071a8 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x300071a8 3 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 3, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300071a8 3 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (mov_m64_r64_effect_step 0x300071a8 0x48 (by decide) 3 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f13 : InstrSpec 0x300071ad [0x4D, 0x89, 0xCA] (fun s => s.RIP = 0x300071ad) (movR64R64Effect 0x300071ad 10 9)
      [.gpr 9] [] [.reg 10, .rip] :=
    (movR64R64Effect_footprint 0x300071ad 10 9).toInstrSpec (mov_r64_r64_effect_step 0x300071ad 0x4d 0xca (by decide) (by decide)) pre_rip
  have f14 : InstrSpec 0x300071b0 [0x49, 0xC1, 0xEA, 0x08] (fun s => s.RIP = 0x300071b0) (shrR64Effect 0x300071b0 4 10 8)
      [.gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    (shrR64Effect_footprint 0x300071b0 4 10 8).toInstrSpec (shr_r64_imm8_effect_step 0x300071b0 0x49 0xea 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f15 : InstrSpec 0x300071b4 [0x4D, 0x31, 0xCA] (fun s => s.RIP = 0x300071b4) (xorR64R64Effect 0x300071b4 10 9)
      [.gpr 10, .gpr 9] [] [.reg 10, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300071b4 10 9).toInstrSpec (xor_r64_r64_effect_step 0x300071b4 0x4d 0xca (by decide) (by decide)) pre_rip
  have f16 : InstrSpec 0x300071b7 [0x4D, 0x21, 0xF2] (fun s => s.RIP = 0x300071b7) (andR64R64Effect 0x300071b7 10 14)
      [.gpr 10, .gpr 14] [] [.reg 10, .flags, .rip] :=
    (andR64R64Effect_footprint 0x300071b7 10 14).toInstrSpec (and_r64_r64_effect_step 0x300071b7 0x4d 0xf2 (by decide) (by decide)) pre_rip
  have f17 : InstrSpec 0x300071ba [0x4D, 0x89, 0xD3] (fun s => s.RIP = 0x300071ba) (movR64R64Effect 0x300071ba 11 10)
      [.gpr 10] [] [.reg 11, .rip] :=
    (movR64R64Effect_footprint 0x300071ba 11 10).toInstrSpec (mov_r64_r64_effect_step 0x300071ba 0x4d 0xd3 (by decide) (by decide)) pre_rip
  have f18 : InstrSpec 0x300071bd [0x49, 0xC1, 0xE3, 0x08] (fun s => s.RIP = 0x300071bd) (shlR64Effect 0x300071bd 4 11 8)
      [.gpr 11, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 11, .flags, .rip] :=
    (shlR64Effect_footprint 0x300071bd 4 11 8).toInstrSpec (shl_r64_imm8_effect_step 0x300071bd 0x49 0xe3 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f19 : InstrSpec 0x300071c1 [0x4D, 0x01, 0xD3] (fun s => s.RIP = 0x300071c1) (addR64R64Effect 0x300071c1 11 10)
      [.gpr 11, .gpr 10] [] [.reg 11, .flags, .rip] :=
    (addR64R64Effect_footprint 0x300071c1 11 10).toInstrSpec (add_r64_r64_effect_step 0x300071c1 0x4d 0xd3 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (5, 53), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007178) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.exec (n := 55) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (5, 53), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007180) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 56) (RestInside.out (n := 56) f2 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 57) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007184) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 58) (RestInside.out (n := 58) f3 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 59) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 58), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007187) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 60) (RestInside.out (n := 60) f4 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 61) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 60), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000718b) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 62) (RestInside.out (n := 62) f5 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 63) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 62), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000718e) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 64) (RestInside.out (n := 64) f6 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 65) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 62), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007198) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 66) (RestInside.out (n := 66) f7 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 67) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 66), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000719b) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 68) (RestInside.out (n := 68) f8 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 69) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 68), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 66), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000719e) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 70) (RestInside.out (n := 70) f9 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 71) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 70), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 66), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071a2) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 72) (RestInside.out (n := 72) f10 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 73) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 72), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 66), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071a5) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 74) (RestInside.out (n := 74) f11 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 75) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 66), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071a8) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 76) (RestInside.exec (n := 76) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 66), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071ad) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f13 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 77), (11, 66), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071b0) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f14 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 79), (11, 66), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071b4) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.out (n := 81) f15 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 82) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 81), (11, 66), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071b7) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 83) (RestInside.out (n := 83) f16 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 84) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 83), (11, 66), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071ba) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 85) (RestInside.out (n := 85) f17 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 86) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 83), (11, 85), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071bd) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 87) (RestInside.out (n := 87) f18 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 88) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 83), (11, 87), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071c1) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 89) (RestInside.out (n := 89) f19 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 90) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 83), (11, 89), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300071c4) f19 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l107170_1 code

theorem block_l107170 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l107170 :=
  Rest.liftedBlock (rest_l107170 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l107170 x hx)

theorem rest_l107298 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30007298 bytes_l107298) (entryMap (live .l107298))
      20 0x30007298 bytes_l107298 b_l107298 := by
  have f0 : InstrSpec 0x30007298 [0x48, 0x8B, 0x84, 0x24, 0xD8, 0x03, 0x00, 0x00] (LoadPre 0x30007298 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x3d8)) s (0x30007298 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30007298 0 (.sib 4 none 0 (.d32 0x3d8)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30007298 0 (.sib 4 none 0 (.d32 0x3d8))).toInstrSpec (mov_r64_m64_effect_step 0x30007298 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x3d8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x300072a0 [0x48, 0x31, 0x44, 0x24, 0x08] (StorePre 0x300072a0 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x300072a0 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x300072a0 5 64 0 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x300072a0 5 0 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (xor_m64_r64_effect_step 0x300072a0 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f2 : InstrSpec 0x300072a5 [0x48, 0x8B, 0x84, 0x24, 0xE0, 0x03, 0x00, 0x00] (LoadPre 0x300072a5 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x3e0)) s (0x300072a5 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x300072a5 0 (.sib 4 none 0 (.d32 0x3e0)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x300072a5 0 (.sib 4 none 0 (.d32 0x3e0))).toInstrSpec (mov_r64_m64_effect_step 0x300072a5 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x3e0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x300072ad [0x48, 0x31, 0x44, 0x24, 0x10] (StorePre 0x300072ad 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x300072ad + BitVec.ofNat 64 5)) 8) (xorMREffect 0x300072ad 5 64 0 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x300072ad 5 0 (.sib 4 none 0 (.d8 0x10))).toInstrSpec (xor_m64_r64_effect_step 0x300072ad 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f4 : InstrSpec 0x300072b2 [0x48, 0x8B, 0x84, 0x24, 0xE8, 0x03, 0x00, 0x00] (LoadPre 0x300072b2 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x3e8)) s (0x300072b2 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x300072b2 0 (.sib 4 none 0 (.d32 0x3e8)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x300072b2 0 (.sib 4 none 0 (.d32 0x3e8))).toInstrSpec (mov_r64_m64_effect_step 0x300072b2 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x3e8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x300072ba [0x48, 0x31, 0x44, 0x24, 0x18] (StorePre 0x300072ba 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x300072ba + BitVec.ofNat 64 5)) 8) (xorMREffect 0x300072ba 5 64 0 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x300072ba 5 0 (.sib 4 none 0 (.d8 0x18))).toInstrSpec (xor_m64_r64_effect_step 0x300072ba 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f6 : InstrSpec 0x300072bf [0x48, 0x8B, 0x84, 0x24, 0xF0, 0x03, 0x00, 0x00] (LoadPre 0x300072bf (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x3f0)) s (0x300072bf + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x300072bf 0 (.sib 4 none 0 (.d32 0x3f0)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x300072bf 0 (.sib 4 none 0 (.d32 0x3f0))).toInstrSpec (mov_r64_m64_effect_step 0x300072bf 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x3f0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f7 : InstrSpec 0x300072c7 [0x48, 0x31, 0x44, 0x24, 0x20] (StorePre 0x300072c7 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x300072c7 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x300072c7 5 64 0 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x300072c7 5 0 (.sib 4 none 0 (.d8 0x20))).toInstrSpec (xor_m64_r64_effect_step 0x300072c7 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f8 : InstrSpec 0x300072cc [0x48, 0x8B, 0x84, 0x24, 0xF8, 0x03, 0x00, 0x00] (LoadPre 0x300072cc (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x3f8)) s (0x300072cc + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x300072cc 0 (.sib 4 none 0 (.d32 0x3f8)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x300072cc 0 (.sib 4 none 0 (.d32 0x3f8))).toInstrSpec (mov_r64_m64_effect_step 0x300072cc 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x3f8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f9 : InstrSpec 0x300072d4 [0x48, 0x31, 0x44, 0x24, 0x28] (StorePre 0x300072d4 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x300072d4 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x300072d4 5 64 0 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x300072d4 5 0 (.sib 4 none 0 (.d8 0x28))).toInstrSpec (xor_m64_r64_effect_step 0x300072d4 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f10 : InstrSpec 0x300072d9 [0x48, 0x8B, 0x84, 0x24, 0x00, 0x04, 0x00, 0x00] (LoadPre 0x300072d9 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x400)) s (0x300072d9 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x300072d9 0 (.sib 4 none 0 (.d32 0x400)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x300072d9 0 (.sib 4 none 0 (.d32 0x400))).toInstrSpec (mov_r64_m64_effect_step 0x300072d9 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x400)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f11 : InstrSpec 0x300072e1 [0x48, 0x31, 0x44, 0x24, 0x30] (StorePre 0x300072e1 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x300072e1 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x300072e1 5 64 0 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x300072e1 5 0 (.sib 4 none 0 (.d8 0x30))).toInstrSpec (xor_m64_r64_effect_step 0x300072e1 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f12 : InstrSpec 0x300072e6 [0x48, 0x8B, 0x84, 0x24, 0x08, 0x04, 0x00, 0x00] (LoadPre 0x300072e6 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x408)) s (0x300072e6 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x300072e6 0 (.sib 4 none 0 (.d32 0x408)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x300072e6 0 (.sib 4 none 0 (.d32 0x408))).toInstrSpec (mov_r64_m64_effect_step 0x300072e6 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x408)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f13 : InstrSpec 0x300072ee [0x48, 0x31, 0x44, 0x24, 0x38] (StorePre 0x300072ee 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x300072ee + BitVec.ofNat 64 5)) 8) (xorMREffect 0x300072ee 5 64 0 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x300072ee 5 0 (.sib 4 none 0 (.d8 0x38))).toInstrSpec (xor_m64_r64_effect_step 0x300072ee 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f14 : InstrSpec 0x300072f3 [0x48, 0x8B, 0x84, 0x24, 0x10, 0x04, 0x00, 0x00] (LoadPre 0x300072f3 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x410)) s (0x300072f3 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x300072f3 0 (.sib 4 none 0 (.d32 0x410)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x300072f3 0 (.sib 4 none 0 (.d32 0x410))).toInstrSpec (mov_r64_m64_effect_step 0x300072f3 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x410)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f15 : InstrSpec 0x300072fb [0x48, 0x31, 0x44, 0x24, 0x40] (StorePre 0x300072fb 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x300072fb + BitVec.ofNat 64 5)) 8) (xorMREffect 0x300072fb 5 64 0 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x300072fb 5 0 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (xor_m64_r64_effect_step 0x300072fb 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f16 : InstrSpec 0x30007300 [0xBA, 0x08, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30007300) (movR32Imm32Effect 0x30007300 5 2 0x8)
      [] [] [.reg 2, .rip] :=
    (movR32Imm32Effect_footprint 0x30007300 5 2 0x8).toInstrSpec (mov_r32_imm32_effect_step 0x30007300 0xba (by decide) 0x8) pre_rip
  have f17 : InstrSpec 0x30007305 [0x48, 0x8D, 0xBC, 0x24, 0x98, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30007305) (leaR64Effect 0x30007305 7 (.sib 4 none 0 (.d32 0x98)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (leaR64Effect_footprint 0x30007305 7 (.sib 4 none 0 (.d32 0x98))).toInstrSpec (lea_r64_effect_step 0x30007305 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0x98)) (by decide) (by decide) (by decide)) pre_rip
  have f18 : InstrSpec 0x3000730d [0x48, 0x89, 0xDE] (fun s => s.RIP = 0x3000730d) (movR64R64Effect 0x3000730d 6 3)
      [.gpr 3] [] [.reg 6, .rip] :=
    (movR64R64Effect_footprint 0x3000730d 6 3).toInstrSpec (mov_r64_r64_effect_step 0x3000730d 0x48 0xde (by decide) (by decide)) pre_rip
  have f19 : InstrSpec 0x30007310 [0xE8, 0xFB, 0x2E, 0x00, 0x00] (PushPre 0x30007310 5) (callEffect (fun _ => 0x3000a210) 0x30007315)
      [.gpr 4] [] [.reg 4, .rip] :=
    (callEffect_footprint 0x30007310 0x3000a210 0x30007315).toInstrSpec (call_rel32_effect_step 0x30007310 0x2efb (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 53), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300072a0) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.exec (n := 55) (ρ' := [(0, 53), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300072a5) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 56) (RestInside.out (n := 56) f2 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 57) (ρ' := [(0, 56), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300072ad) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 58) (RestInside.exec (n := 58) (ρ' := [(0, 56), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300072b2) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f4 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 59), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300072ba) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.exec (n := 61) (ρ' := [(0, 59), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300072bf) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 62) (RestInside.out (n := 62) f6 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 63) (ρ' := [(0, 62), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300072c7) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 64) (RestInside.exec (n := 64) (ρ' := [(0, 62), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300072cc) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f8 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 65), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300072d4) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.exec (n := 67) (ρ' := [(0, 65), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300072d9) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 68) (RestInside.out (n := 68) f10 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 69) (ρ' := [(0, 68), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300072e1) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 70) (RestInside.exec (n := 70) (ρ' := [(0, 68), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300072e6) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f12 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 71), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300072ee) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.exec (n := 73) (ρ' := [(0, 71), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300072f3) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 74) (RestInside.out (n := 74) f14 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 75) (ρ' := [(0, 74), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300072fb) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 76) (RestInside.exec (n := 76) (ρ' := [(0, 74), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007300) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f16 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 74), (2, 77), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007305) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f17 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 74), (2, 77), (3, 3), (4, 4), (5, 5), (7, 79), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000730d) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.out (n := 81) f18 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 82) (ρ' := [(0, 74), (2, 77), (3, 3), (4, 4), (5, 5), (6, 81), (7, 79), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007310) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 83) (RestInside.out (n := 83) f19 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 84) (ρ' := [(0, 74), (2, 77), (3, 3), (4, 83), (5, 5), (6, 81), (7, 79), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000a210) f19 (fun _ _ => rfl) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 85) (by decide) (by decide) rfl rfl

theorem block_l107298 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l107298 :=
  Rest.liftedBlock (rest_l107298 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l107298 x hx)

theorem rest_l107315_15 [Bindings] (code : CodeMap) :
    Rest (n := 539) code lifted (codeRange 0x30007315 bytes_l107315) [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]
      13 0x300079c0 bytes_l107315_15 b_l107315_15 := by
  have f300 : InstrSpec 0x300079c0 [0x44, 0x88, 0x4C, 0x28, 0x3A] (StorePre 0x300079c0 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3a)) s (0x300079c0 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300079c0 5 9 (.sib 0 (some 5) 0 (.d8 0x3a)))
      [.gpr 9, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300079c0 5 9 (.sib 0 (some 5) 0 (.d8 0x3a))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300079c0 0x44 (by decide) 1 (.sib 0 (some 5) 0 (.d8 0x3a)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f301 : InstrSpec 0x300079c5 [0x44, 0x88, 0x44, 0x28, 0x3B] (StorePre 0x300079c5 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3b)) s (0x300079c5 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300079c5 5 8 (.sib 0 (some 5) 0 (.d8 0x3b)))
      [.gpr 8, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300079c5 5 8 (.sib 0 (some 5) 0 (.d8 0x3b))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300079c5 0x44 (by decide) 0 (.sib 0 (some 5) 0 (.d8 0x3b)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f302 : InstrSpec 0x300079ca [0x40, 0x88, 0x7C, 0x28, 0x3C] (StorePre 0x300079ca 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3c)) s (0x300079ca + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300079ca 5 7 (.sib 0 (some 5) 0 (.d8 0x3c)))
      [.gpr 7, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300079ca 5 7 (.sib 0 (some 5) 0 (.d8 0x3c))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300079ca 0x40 (by decide) 7 (.sib 0 (some 5) 0 (.d8 0x3c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f303 : InstrSpec 0x300079cf [0x40, 0x88, 0x74, 0x28, 0x3D] (StorePre 0x300079cf 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3d)) s (0x300079cf + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300079cf 5 6 (.sib 0 (some 5) 0 (.d8 0x3d)))
      [.gpr 6, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300079cf 5 6 (.sib 0 (some 5) 0 (.d8 0x3d))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300079cf 0x40 (by decide) 6 (.sib 0 (some 5) 0 (.d8 0x3d)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f304 : InstrSpec 0x300079d4 [0x88, 0x54, 0x28, 0x3E] (StorePre 0x300079d4 4 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3e)) s (0x300079d4 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300079d4 4 2 (.sib 0 (some 5) 0 (.d8 0x3e)))
      [.gpr 2, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300079d4 4 2 (.sib 0 (some 5) 0 (.d8 0x3e))).toInstrSpec (mov_m8_r8_effect_step 0x300079d4 2 (by decide) (.sib 0 (some 5) 0 (.d8 0x3e)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f305 : InstrSpec 0x300079d8 [0x48, 0x89, 0xC2] (fun s => s.RIP = 0x300079d8) (movR64R64Effect 0x300079d8 2 0)
      [.gpr 0] [] [.reg 2, .rip] :=
    (movR64R64Effect_footprint 0x300079d8 2 0).toInstrSpec (mov_r64_r64_effect_step 0x300079d8 0x48 0xc2 (by decide) (by decide)) pre_rip
  have f306 : InstrSpec 0x300079db [0x88, 0x4C, 0x28, 0x3F] (StorePre 0x300079db 4 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3f)) s (0x300079db + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300079db 4 1 (.sib 0 (some 5) 0 (.d8 0x3f)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300079db 4 1 (.sib 0 (some 5) 0 (.d8 0x3f))).toInstrSpec (mov_m8_r8_effect_step 0x300079db 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x3f)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f307 : InstrSpec 0x300079df [0x48, 0x8B, 0x8C, 0x24, 0xE0, 0x00, 0x00, 0x00] (LoadPre 0x300079df (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe0)) s (0x300079df + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x300079df 1 (.sib 4 none 0 (.d32 0xe0)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movR64M64Effect_footprint 0x300079df 1 (.sib 4 none 0 (.d32 0xe0))).toInstrSpec (mov_r64_m64_effect_step 0x300079df 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0xe0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f308 : InstrSpec 0x300079e7 [0x48, 0xFF, 0xC1] (fun s => s.RIP = 0x300079e7) (incR64Effect 0x300079e7 1)
      [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 1, .flags, .rip] :=
    (incR64Effect_footprint 0x300079e7 1).toInstrSpec (inc_r64_effect_step 0x300079e7 0x48 0xc1 (by decide) (by decide) (by decide)) pre_rip
  have f309 : InstrSpec 0x300079ea [0x48, 0x89, 0x8C, 0x24, 0xE0, 0x00, 0x00, 0x00] (StorePre 0x300079ea 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe0)) s (0x300079ea + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x300079ea 1 (.sib 4 none 0 (.d32 0xe0)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300079ea 1 (.sib 4 none 0 (.d32 0xe0))).toInstrSpec (mov_m64_r64_effect_step 0x300079ea 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0xe0)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f310 : InstrSpec 0x300079f2 [0x48, 0x39, 0x8C, 0x24, 0x48, 0x01, 0x00, 0x00] (LoadPre 0x300079f2 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x148)) s (0x300079f2 + BitVec.ofNat 64 8)) 8) (cmpMREffect 0x300079f2 8 64 1 (.sib 4 none 0 (.d32 0x148)))
      [.gpr 1, .gpr 4] [] [.flags, .rip] :=
    (cmpMREffect64_footprint 0x300079f2 8 1 (.sib 4 none 0 (.d32 0x148))).toInstrSpec (cmp_m64_r64_effect_step 0x300079f2 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0x148)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f311 : InstrSpec 0x300079fa [0x4C, 0x8B, 0x8C, 0x24, 0xF8, 0x00, 0x00, 0x00] (LoadPre 0x300079fa (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xf8)) s (0x300079fa + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x300079fa 9 (.sib 4 none 0 (.d32 0xf8)))
      [.gpr 4] [] [.reg 9, .rip] :=
    (movR64M64Effect_footprint 0x300079fa 9 (.sib 4 none 0 (.d32 0xf8))).toInstrSpec (mov_r64_m64_effect_step 0x300079fa 0x4c (by decide) 1 (.sib 4 none 0 (.d32 0xf8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 539) (RestInside.exec (n := 539) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300079c5) f300 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 540) (RestInside.exec (n := 540) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300079ca) f301 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 541) (RestInside.exec (n := 541) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300079cf) f302 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 542) (RestInside.exec (n := 542) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300079d4) f303 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 543) (RestInside.exec (n := 543) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300079d8) f304 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 544) (RestInside.out (n := 544) f305 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 545) (ρ' := [(0, 375), (1, 373), (2, 544), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300079db) f305 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 546) (RestInside.exec (n := 546) (ρ' := [(0, 375), (1, 373), (2, 544), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300079df) f306 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 547) (RestInside.out (n := 547) f307 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 548) (ρ' := [(0, 375), (1, 547), (2, 544), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300079e7) f307 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 549) (RestInside.out (n := 549) f308 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 550) (ρ' := [(0, 375), (1, 549), (2, 544), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300079ea) f308 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 551) (RestInside.exec (n := 551) (ρ' := [(0, 375), (1, 549), (2, 544), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300079f2) f309 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 552) (RestInside.out (n := 552) f310 (.flag .ZF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 553) (ρ' := [(0, 375), (1, 549), (2, 544), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (19, 552), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300079fa) f310 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 554) (RestInside.out (n := 554) f311 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 555) (ρ' := [(0, 375), (1, 549), (2, 544), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 554), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (19, 552), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a02) f311 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jcc (n := 556) (jcc_rel32_effect_step 0x30007a02 4 0x657) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem rest_l107315_14 [Bindings] (code : CodeMap) :
    Rest (n := 512) code lifted (codeRange 0x30007315 bytes_l107315) [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 509), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]
      33 0x30007956 bytes_l107315_14 b_l107315_14 := by
  have f280 : InstrSpec 0x30007956 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x4E] (LoadPre 0x30007956 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4e)) s (0x30007956 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30007956 6 13 (.sib 4 none 0 (.d8 0x4e)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30007956 6 13 (.sib 4 none 0 (.d8 0x4e))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007956 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x4e)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f281 : InstrSpec 0x3000795c [0x44, 0x88, 0x6C, 0x28, 0x2D] (StorePre 0x3000795c 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2d)) s (0x3000795c + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x3000795c 5 13 (.sib 0 (some 5) 0 (.d8 0x2d)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000795c 5 13 (.sib 0 (some 5) 0 (.d8 0x2d))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000795c 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x2d)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f282 : InstrSpec 0x30007961 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x4D] (LoadPre 0x30007961 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4d)) s (0x30007961 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30007961 6 13 (.sib 4 none 0 (.d8 0x4d)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30007961 6 13 (.sib 4 none 0 (.d8 0x4d))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007961 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x4d)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f283 : InstrSpec 0x30007967 [0x44, 0x88, 0x6C, 0x28, 0x2E] (StorePre 0x30007967 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2e)) s (0x30007967 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30007967 5 13 (.sib 0 (some 5) 0 (.d8 0x2e)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007967 5 13 (.sib 0 (some 5) 0 (.d8 0x2e))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30007967 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x2e)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f284 : InstrSpec 0x3000796c [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x4C] (LoadPre 0x3000796c (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4c)) s (0x3000796c + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x3000796c 6 13 (.sib 4 none 0 (.d8 0x4c)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x3000796c 6 13 (.sib 4 none 0 (.d8 0x4c))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000796c 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x4c)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f285 : InstrSpec 0x30007972 [0x44, 0x88, 0x6C, 0x28, 0x2F] (StorePre 0x30007972 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2f)) s (0x30007972 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30007972 5 13 (.sib 0 (some 5) 0 (.d8 0x2f)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007972 5 13 (.sib 0 (some 5) 0 (.d8 0x2f))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30007972 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x2f)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f286 : InstrSpec 0x30007977 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x4B] (LoadPre 0x30007977 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4b)) s (0x30007977 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30007977 6 13 (.sib 4 none 0 (.d8 0x4b)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30007977 6 13 (.sib 4 none 0 (.d8 0x4b))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007977 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x4b)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f287 : InstrSpec 0x3000797d [0x44, 0x88, 0x6C, 0x28, 0x30] (StorePre 0x3000797d 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x30)) s (0x3000797d + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x3000797d 5 13 (.sib 0 (some 5) 0 (.d8 0x30)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000797d 5 13 (.sib 0 (some 5) 0 (.d8 0x30))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000797d 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f288 : InstrSpec 0x30007982 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x4A] (LoadPre 0x30007982 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4a)) s (0x30007982 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30007982 6 13 (.sib 4 none 0 (.d8 0x4a)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30007982 6 13 (.sib 4 none 0 (.d8 0x4a))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007982 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x4a)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f289 : InstrSpec 0x30007988 [0x44, 0x88, 0x6C, 0x28, 0x31] (StorePre 0x30007988 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x31)) s (0x30007988 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30007988 5 13 (.sib 0 (some 5) 0 (.d8 0x31)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007988 5 13 (.sib 0 (some 5) 0 (.d8 0x31))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30007988 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x31)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f290 : InstrSpec 0x3000798d [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x49] (LoadPre 0x3000798d (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x49)) s (0x3000798d + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x3000798d 6 13 (.sib 4 none 0 (.d8 0x49)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x3000798d 6 13 (.sib 4 none 0 (.d8 0x49))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000798d 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x49)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f291 : InstrSpec 0x30007993 [0x44, 0x88, 0x6C, 0x28, 0x32] (StorePre 0x30007993 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x32)) s (0x30007993 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30007993 5 13 (.sib 0 (some 5) 0 (.d8 0x32)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007993 5 13 (.sib 0 (some 5) 0 (.d8 0x32))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30007993 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x32)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f292 : InstrSpec 0x30007998 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x48] (LoadPre 0x30007998 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s (0x30007998 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30007998 6 13 (.sib 4 none 0 (.d8 0x48)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30007998 6 13 (.sib 4 none 0 (.d8 0x48))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007998 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x48)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f293 : InstrSpec 0x3000799e [0x44, 0x88, 0x6C, 0x28, 0x33] (StorePre 0x3000799e 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x33)) s (0x3000799e + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x3000799e 5 13 (.sib 0 (some 5) 0 (.d8 0x33)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000799e 5 13 (.sib 0 (some 5) 0 (.d8 0x33))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000799e 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x33)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f294 : InstrSpec 0x300079a3 [0x44, 0x88, 0x64, 0x28, 0x34] (StorePre 0x300079a3 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x34)) s (0x300079a3 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300079a3 5 12 (.sib 0 (some 5) 0 (.d8 0x34)))
      [.gpr 12, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300079a3 5 12 (.sib 0 (some 5) 0 (.d8 0x34))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300079a3 0x44 (by decide) 4 (.sib 0 (some 5) 0 (.d8 0x34)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f295 : InstrSpec 0x300079a8 [0x44, 0x88, 0x7C, 0x28, 0x35] (StorePre 0x300079a8 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x35)) s (0x300079a8 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300079a8 5 15 (.sib 0 (some 5) 0 (.d8 0x35)))
      [.gpr 15, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300079a8 5 15 (.sib 0 (some 5) 0 (.d8 0x35))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300079a8 0x44 (by decide) 7 (.sib 0 (some 5) 0 (.d8 0x35)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f296 : InstrSpec 0x300079ad [0x44, 0x88, 0x74, 0x28, 0x36] (StorePre 0x300079ad 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x36)) s (0x300079ad + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300079ad 5 14 (.sib 0 (some 5) 0 (.d8 0x36)))
      [.gpr 14, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300079ad 5 14 (.sib 0 (some 5) 0 (.d8 0x36))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300079ad 0x44 (by decide) 6 (.sib 0 (some 5) 0 (.d8 0x36)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f297 : InstrSpec 0x300079b2 [0x88, 0x5C, 0x28, 0x37] (StorePre 0x300079b2 4 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x37)) s (0x300079b2 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300079b2 4 3 (.sib 0 (some 5) 0 (.d8 0x37)))
      [.gpr 3, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300079b2 4 3 (.sib 0 (some 5) 0 (.d8 0x37))).toInstrSpec (mov_m8_r8_effect_step 0x300079b2 3 (by decide) (.sib 0 (some 5) 0 (.d8 0x37)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f298 : InstrSpec 0x300079b6 [0x44, 0x88, 0x5C, 0x28, 0x38] (StorePre 0x300079b6 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x38)) s (0x300079b6 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300079b6 5 11 (.sib 0 (some 5) 0 (.d8 0x38)))
      [.gpr 11, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300079b6 5 11 (.sib 0 (some 5) 0 (.d8 0x38))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300079b6 0x44 (by decide) 3 (.sib 0 (some 5) 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f299 : InstrSpec 0x300079bb [0x44, 0x88, 0x54, 0x28, 0x39] (StorePre 0x300079bb 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x39)) s (0x300079bb + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300079bb 5 10 (.sib 0 (some 5) 0 (.d8 0x39)))
      [.gpr 10, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300079bb 5 10 (.sib 0 (some 5) 0 (.d8 0x39))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300079bb 0x44 (by decide) 2 (.sib 0 (some 5) 0 (.d8 0x39)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 512) (RestInside.out (n := 512) f280 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 513) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 512), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000795c) f280 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 514) (RestInside.exec (n := 514) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 512), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007961) f281 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 515) (RestInside.out (n := 515) f282 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 516) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 515), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007967) f282 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 517) (RestInside.exec (n := 517) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 515), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000796c) f283 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 518) (RestInside.out (n := 518) f284 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 519) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 518), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007972) f284 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 520) (RestInside.exec (n := 520) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 518), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007977) f285 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 521) (RestInside.out (n := 521) f286 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 522) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 521), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000797d) f286 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 523) (RestInside.exec (n := 523) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 521), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007982) f287 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 524) (RestInside.out (n := 524) f288 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 525) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 524), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007988) f288 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 526) (RestInside.exec (n := 526) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 524), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000798d) f289 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 527) (RestInside.out (n := 527) f290 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 528) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 527), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007993) f290 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 529) (RestInside.exec (n := 529) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 527), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007998) f291 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 530) (RestInside.out (n := 530) f292 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 531) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000799e) f292 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 532) (RestInside.exec (n := 532) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300079a3) f293 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 533) (RestInside.exec (n := 533) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300079a8) f294 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 534) (RestInside.exec (n := 534) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300079ad) f295 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 535) (RestInside.exec (n := 535) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300079b2) f296 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 536) (RestInside.exec (n := 536) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300079b6) f297 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 537) (RestInside.exec (n := 537) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300079bb) f298 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 538) (RestInside.exec (n := 538) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300079c0) f299 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l107315_15 code

theorem rest_l107315_13 [Bindings] (code : CodeMap) :
    Rest (n := 482) code lifted (codeRange 0x30007315 bytes_l107315) [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 479), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]
      53 0x300078e8 bytes_l107315_13 b_l107315_13 := by
  have f260 : InstrSpec 0x300078e8 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x58] (LoadPre 0x300078e8 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x58)) s (0x300078e8 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300078e8 6 13 (.sib 4 none 0 (.d8 0x58)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x300078e8 6 13 (.sib 4 none 0 (.d8 0x58))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300078e8 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x58)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f261 : InstrSpec 0x300078ee [0x44, 0x88, 0x6C, 0x28, 0x23] (StorePre 0x300078ee 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x23)) s (0x300078ee + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300078ee 5 13 (.sib 0 (some 5) 0 (.d8 0x23)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300078ee 5 13 (.sib 0 (some 5) 0 (.d8 0x23))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300078ee 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x23)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f262 : InstrSpec 0x300078f3 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x57] (LoadPre 0x300078f3 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x57)) s (0x300078f3 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300078f3 6 13 (.sib 4 none 0 (.d8 0x57)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x300078f3 6 13 (.sib 4 none 0 (.d8 0x57))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300078f3 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x57)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f263 : InstrSpec 0x300078f9 [0x44, 0x88, 0x6C, 0x28, 0x24] (StorePre 0x300078f9 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x24)) s (0x300078f9 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300078f9 5 13 (.sib 0 (some 5) 0 (.d8 0x24)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300078f9 5 13 (.sib 0 (some 5) 0 (.d8 0x24))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300078f9 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x24)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f264 : InstrSpec 0x300078fe [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x56] (LoadPre 0x300078fe (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x56)) s (0x300078fe + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300078fe 6 13 (.sib 4 none 0 (.d8 0x56)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x300078fe 6 13 (.sib 4 none 0 (.d8 0x56))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300078fe 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x56)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f265 : InstrSpec 0x30007904 [0x44, 0x88, 0x6C, 0x28, 0x25] (StorePre 0x30007904 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x25)) s (0x30007904 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30007904 5 13 (.sib 0 (some 5) 0 (.d8 0x25)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007904 5 13 (.sib 0 (some 5) 0 (.d8 0x25))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30007904 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x25)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f266 : InstrSpec 0x30007909 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x55] (LoadPre 0x30007909 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x55)) s (0x30007909 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30007909 6 13 (.sib 4 none 0 (.d8 0x55)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30007909 6 13 (.sib 4 none 0 (.d8 0x55))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007909 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x55)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f267 : InstrSpec 0x3000790f [0x44, 0x88, 0x6C, 0x28, 0x26] (StorePre 0x3000790f 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x26)) s (0x3000790f + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x3000790f 5 13 (.sib 0 (some 5) 0 (.d8 0x26)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000790f 5 13 (.sib 0 (some 5) 0 (.d8 0x26))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000790f 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x26)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f268 : InstrSpec 0x30007914 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x54] (LoadPre 0x30007914 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x54)) s (0x30007914 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30007914 6 13 (.sib 4 none 0 (.d8 0x54)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30007914 6 13 (.sib 4 none 0 (.d8 0x54))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007914 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x54)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f269 : InstrSpec 0x3000791a [0x44, 0x88, 0x6C, 0x28, 0x27] (StorePre 0x3000791a 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x27)) s (0x3000791a + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x3000791a 5 13 (.sib 0 (some 5) 0 (.d8 0x27)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000791a 5 13 (.sib 0 (some 5) 0 (.d8 0x27))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000791a 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x27)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f270 : InstrSpec 0x3000791f [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x53] (LoadPre 0x3000791f (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x53)) s (0x3000791f + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x3000791f 6 13 (.sib 4 none 0 (.d8 0x53)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x3000791f 6 13 (.sib 4 none 0 (.d8 0x53))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000791f 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x53)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f271 : InstrSpec 0x30007925 [0x44, 0x88, 0x6C, 0x28, 0x28] (StorePre 0x30007925 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x28)) s (0x30007925 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30007925 5 13 (.sib 0 (some 5) 0 (.d8 0x28)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007925 5 13 (.sib 0 (some 5) 0 (.d8 0x28))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30007925 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f272 : InstrSpec 0x3000792a [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x52] (LoadPre 0x3000792a (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x52)) s (0x3000792a + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x3000792a 6 13 (.sib 4 none 0 (.d8 0x52)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x3000792a 6 13 (.sib 4 none 0 (.d8 0x52))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000792a 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x52)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f273 : InstrSpec 0x30007930 [0x44, 0x88, 0x6C, 0x28, 0x29] (StorePre 0x30007930 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x29)) s (0x30007930 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30007930 5 13 (.sib 0 (some 5) 0 (.d8 0x29)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007930 5 13 (.sib 0 (some 5) 0 (.d8 0x29))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30007930 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x29)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f274 : InstrSpec 0x30007935 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x51] (LoadPre 0x30007935 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x51)) s (0x30007935 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30007935 6 13 (.sib 4 none 0 (.d8 0x51)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30007935 6 13 (.sib 4 none 0 (.d8 0x51))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007935 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x51)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f275 : InstrSpec 0x3000793b [0x44, 0x88, 0x6C, 0x28, 0x2A] (StorePre 0x3000793b 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2a)) s (0x3000793b + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x3000793b 5 13 (.sib 0 (some 5) 0 (.d8 0x2a)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000793b 5 13 (.sib 0 (some 5) 0 (.d8 0x2a))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000793b 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x2a)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f276 : InstrSpec 0x30007940 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x50] (LoadPre 0x30007940 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x50)) s (0x30007940 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30007940 6 13 (.sib 4 none 0 (.d8 0x50)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30007940 6 13 (.sib 4 none 0 (.d8 0x50))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007940 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x50)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f277 : InstrSpec 0x30007946 [0x44, 0x88, 0x6C, 0x28, 0x2B] (StorePre 0x30007946 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2b)) s (0x30007946 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30007946 5 13 (.sib 0 (some 5) 0 (.d8 0x2b)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007946 5 13 (.sib 0 (some 5) 0 (.d8 0x2b))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30007946 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x2b)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f278 : InstrSpec 0x3000794b [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x4F] (LoadPre 0x3000794b (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4f)) s (0x3000794b + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x3000794b 6 13 (.sib 4 none 0 (.d8 0x4f)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x3000794b 6 13 (.sib 4 none 0 (.d8 0x4f))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000794b 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x4f)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f279 : InstrSpec 0x30007951 [0x44, 0x88, 0x6C, 0x28, 0x2C] (StorePre 0x30007951 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2c)) s (0x30007951 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30007951 5 13 (.sib 0 (some 5) 0 (.d8 0x2c)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007951 5 13 (.sib 0 (some 5) 0 (.d8 0x2c))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30007951 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x2c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 482) (RestInside.out (n := 482) f260 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 483) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 482), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300078ee) f260 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 484) (RestInside.exec (n := 484) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 482), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300078f3) f261 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 485) (RestInside.out (n := 485) f262 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 486) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 485), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300078f9) f262 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 487) (RestInside.exec (n := 487) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 485), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300078fe) f263 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 488) (RestInside.out (n := 488) f264 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 489) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 488), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007904) f264 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 490) (RestInside.exec (n := 490) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 488), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007909) f265 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 491) (RestInside.out (n := 491) f266 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 492) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 491), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000790f) f266 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 493) (RestInside.exec (n := 493) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 491), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007914) f267 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 494) (RestInside.out (n := 494) f268 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 495) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 494), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000791a) f268 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 496) (RestInside.exec (n := 496) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 494), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000791f) f269 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 497) (RestInside.out (n := 497) f270 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 498) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 497), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007925) f270 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 499) (RestInside.exec (n := 499) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 497), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000792a) f271 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 500) (RestInside.out (n := 500) f272 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 501) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 500), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007930) f272 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 502) (RestInside.exec (n := 502) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 500), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007935) f273 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 503) (RestInside.out (n := 503) f274 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 504) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 503), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000793b) f274 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 505) (RestInside.exec (n := 505) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 503), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007940) f275 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 506) (RestInside.out (n := 506) f276 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 507) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 506), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007946) f276 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 508) (RestInside.exec (n := 508) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 506), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000794b) f277 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 509) (RestInside.out (n := 509) f278 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 510) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 509), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007951) f278 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 511) (RestInside.exec (n := 511) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 509), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007956) f279 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l107315_14 code

theorem rest_l107315_12 [Bindings] (code : CodeMap) :
    Rest (n := 452) code lifted (codeRange 0x30007315 bytes_l107315) [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 449), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]
      73 0x3000787a bytes_l107315_12 b_l107315_12 := by
  have f240 : InstrSpec 0x3000787a [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x62] (LoadPre 0x3000787a (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x62)) s (0x3000787a + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x3000787a 6 13 (.sib 4 none 0 (.d8 0x62)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x3000787a 6 13 (.sib 4 none 0 (.d8 0x62))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000787a 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x62)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f241 : InstrSpec 0x30007880 [0x44, 0x88, 0x6C, 0x28, 0x19] (StorePre 0x30007880 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x19)) s (0x30007880 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30007880 5 13 (.sib 0 (some 5) 0 (.d8 0x19)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007880 5 13 (.sib 0 (some 5) 0 (.d8 0x19))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30007880 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x19)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f242 : InstrSpec 0x30007885 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x61] (LoadPre 0x30007885 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x61)) s (0x30007885 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30007885 6 13 (.sib 4 none 0 (.d8 0x61)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30007885 6 13 (.sib 4 none 0 (.d8 0x61))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007885 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x61)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f243 : InstrSpec 0x3000788b [0x44, 0x88, 0x6C, 0x28, 0x1A] (StorePre 0x3000788b 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1a)) s (0x3000788b + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x3000788b 5 13 (.sib 0 (some 5) 0 (.d8 0x1a)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000788b 5 13 (.sib 0 (some 5) 0 (.d8 0x1a))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000788b 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x1a)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f244 : InstrSpec 0x30007890 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x60] (LoadPre 0x30007890 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x60)) s (0x30007890 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30007890 6 13 (.sib 4 none 0 (.d8 0x60)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30007890 6 13 (.sib 4 none 0 (.d8 0x60))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007890 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x60)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f245 : InstrSpec 0x30007896 [0x44, 0x88, 0x6C, 0x28, 0x1B] (StorePre 0x30007896 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1b)) s (0x30007896 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30007896 5 13 (.sib 0 (some 5) 0 (.d8 0x1b)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007896 5 13 (.sib 0 (some 5) 0 (.d8 0x1b))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30007896 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x1b)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f246 : InstrSpec 0x3000789b [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x5F] (LoadPre 0x3000789b (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5f)) s (0x3000789b + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x3000789b 6 13 (.sib 4 none 0 (.d8 0x5f)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x3000789b 6 13 (.sib 4 none 0 (.d8 0x5f))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000789b 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x5f)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f247 : InstrSpec 0x300078a1 [0x44, 0x88, 0x6C, 0x28, 0x1C] (StorePre 0x300078a1 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1c)) s (0x300078a1 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300078a1 5 13 (.sib 0 (some 5) 0 (.d8 0x1c)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300078a1 5 13 (.sib 0 (some 5) 0 (.d8 0x1c))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300078a1 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x1c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f248 : InstrSpec 0x300078a6 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x5E] (LoadPre 0x300078a6 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5e)) s (0x300078a6 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300078a6 6 13 (.sib 4 none 0 (.d8 0x5e)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x300078a6 6 13 (.sib 4 none 0 (.d8 0x5e))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300078a6 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x5e)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f249 : InstrSpec 0x300078ac [0x44, 0x88, 0x6C, 0x28, 0x1D] (StorePre 0x300078ac 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1d)) s (0x300078ac + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300078ac 5 13 (.sib 0 (some 5) 0 (.d8 0x1d)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300078ac 5 13 (.sib 0 (some 5) 0 (.d8 0x1d))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300078ac 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x1d)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f250 : InstrSpec 0x300078b1 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x5D] (LoadPre 0x300078b1 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5d)) s (0x300078b1 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300078b1 6 13 (.sib 4 none 0 (.d8 0x5d)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x300078b1 6 13 (.sib 4 none 0 (.d8 0x5d))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300078b1 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x5d)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f251 : InstrSpec 0x300078b7 [0x44, 0x88, 0x6C, 0x28, 0x1E] (StorePre 0x300078b7 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1e)) s (0x300078b7 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300078b7 5 13 (.sib 0 (some 5) 0 (.d8 0x1e)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300078b7 5 13 (.sib 0 (some 5) 0 (.d8 0x1e))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300078b7 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x1e)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f252 : InstrSpec 0x300078bc [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x5C] (LoadPre 0x300078bc (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s (0x300078bc + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300078bc 6 13 (.sib 4 none 0 (.d8 0x5c)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x300078bc 6 13 (.sib 4 none 0 (.d8 0x5c))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300078bc 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x5c)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f253 : InstrSpec 0x300078c2 [0x44, 0x88, 0x6C, 0x28, 0x1F] (StorePre 0x300078c2 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1f)) s (0x300078c2 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300078c2 5 13 (.sib 0 (some 5) 0 (.d8 0x1f)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300078c2 5 13 (.sib 0 (some 5) 0 (.d8 0x1f))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300078c2 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x1f)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f254 : InstrSpec 0x300078c7 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x5B] (LoadPre 0x300078c7 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5b)) s (0x300078c7 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300078c7 6 13 (.sib 4 none 0 (.d8 0x5b)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x300078c7 6 13 (.sib 4 none 0 (.d8 0x5b))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300078c7 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x5b)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f255 : InstrSpec 0x300078cd [0x44, 0x88, 0x6C, 0x28, 0x20] (StorePre 0x300078cd 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x20)) s (0x300078cd + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300078cd 5 13 (.sib 0 (some 5) 0 (.d8 0x20)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300078cd 5 13 (.sib 0 (some 5) 0 (.d8 0x20))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300078cd 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f256 : InstrSpec 0x300078d2 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x5A] (LoadPre 0x300078d2 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5a)) s (0x300078d2 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300078d2 6 13 (.sib 4 none 0 (.d8 0x5a)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x300078d2 6 13 (.sib 4 none 0 (.d8 0x5a))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300078d2 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x5a)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f257 : InstrSpec 0x300078d8 [0x44, 0x88, 0x6C, 0x28, 0x21] (StorePre 0x300078d8 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x21)) s (0x300078d8 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300078d8 5 13 (.sib 0 (some 5) 0 (.d8 0x21)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300078d8 5 13 (.sib 0 (some 5) 0 (.d8 0x21))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300078d8 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x21)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f258 : InstrSpec 0x300078dd [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x59] (LoadPre 0x300078dd (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x59)) s (0x300078dd + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300078dd 6 13 (.sib 4 none 0 (.d8 0x59)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x300078dd 6 13 (.sib 4 none 0 (.d8 0x59))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300078dd 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x59)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f259 : InstrSpec 0x300078e3 [0x44, 0x88, 0x6C, 0x28, 0x22] (StorePre 0x300078e3 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x22)) s (0x300078e3 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300078e3 5 13 (.sib 0 (some 5) 0 (.d8 0x22)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300078e3 5 13 (.sib 0 (some 5) 0 (.d8 0x22))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300078e3 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x22)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 452) (RestInside.out (n := 452) f240 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 453) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 452), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007880) f240 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 454) (RestInside.exec (n := 454) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 452), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007885) f241 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 455) (RestInside.out (n := 455) f242 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 456) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 455), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000788b) f242 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 457) (RestInside.exec (n := 457) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 455), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007890) f243 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 458) (RestInside.out (n := 458) f244 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 459) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 458), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007896) f244 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 460) (RestInside.exec (n := 460) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 458), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000789b) f245 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 461) (RestInside.out (n := 461) f246 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 462) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 461), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300078a1) f246 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 463) (RestInside.exec (n := 463) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 461), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300078a6) f247 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 464) (RestInside.out (n := 464) f248 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 465) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 464), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300078ac) f248 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 466) (RestInside.exec (n := 466) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 464), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300078b1) f249 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 467) (RestInside.out (n := 467) f250 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 468) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 467), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300078b7) f250 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 469) (RestInside.exec (n := 469) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 467), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300078bc) f251 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 470) (RestInside.out (n := 470) f252 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 471) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 470), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300078c2) f252 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 472) (RestInside.exec (n := 472) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 470), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300078c7) f253 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 473) (RestInside.out (n := 473) f254 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 474) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 473), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300078cd) f254 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 475) (RestInside.exec (n := 475) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 473), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300078d2) f255 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 476) (RestInside.out (n := 476) f256 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 477) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 476), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300078d8) f256 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 478) (RestInside.exec (n := 478) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 476), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300078dd) f257 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 479) (RestInside.out (n := 479) f258 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 480) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 479), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300078e3) f258 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 481) (RestInside.exec (n := 481) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 479), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300078e8) f259 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l107315_13 code

theorem rest_l107315_11 [Bindings] (code : CodeMap) :
    Rest (n := 422) code lifted (codeRange 0x30007315 bytes_l107315) [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 419), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]
      93 0x30007809 bytes_l107315_11 b_l107315_11 := by
  have f220 : InstrSpec 0x30007809 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x78] (LoadPre 0x30007809 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x30007809 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30007809 6 13 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30007809 6 13 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007809 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f221 : InstrSpec 0x3000780f [0x44, 0x88, 0x6C, 0x28, 0x0F] (StorePre 0x3000780f 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xf)) s (0x3000780f + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x3000780f 5 13 (.sib 0 (some 5) 0 (.d8 0xf)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000780f 5 13 (.sib 0 (some 5) 0 (.d8 0xf))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000780f 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0xf)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f222 : InstrSpec 0x30007814 [0x44, 0x0F, 0xB6, 0xAC, 0x24, 0x90, 0x00, 0x00, 0x00] (LoadPre 0x30007814 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s (0x30007814 + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x30007814 9 13 (.sib 4 none 0 (.d32 0x90)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30007814 9 13 (.sib 4 none 0 (.d32 0x90))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007814 0x44 (by decide) 5 (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f223 : InstrSpec 0x3000781d [0x44, 0x88, 0x6C, 0x28, 0x10] (StorePre 0x3000781d 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x10)) s (0x3000781d + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x3000781d 5 13 (.sib 0 (some 5) 0 (.d8 0x10)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000781d 5 13 (.sib 0 (some 5) 0 (.d8 0x10))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000781d 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f224 : InstrSpec 0x30007822 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x6A] (LoadPre 0x30007822 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6a)) s (0x30007822 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30007822 6 13 (.sib 4 none 0 (.d8 0x6a)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30007822 6 13 (.sib 4 none 0 (.d8 0x6a))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007822 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x6a)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f225 : InstrSpec 0x30007828 [0x44, 0x88, 0x6C, 0x28, 0x11] (StorePre 0x30007828 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x11)) s (0x30007828 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30007828 5 13 (.sib 0 (some 5) 0 (.d8 0x11)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007828 5 13 (.sib 0 (some 5) 0 (.d8 0x11))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30007828 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x11)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f226 : InstrSpec 0x3000782d [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x69] (LoadPre 0x3000782d (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x69)) s (0x3000782d + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x3000782d 6 13 (.sib 4 none 0 (.d8 0x69)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x3000782d 6 13 (.sib 4 none 0 (.d8 0x69))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000782d 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x69)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f227 : InstrSpec 0x30007833 [0x44, 0x88, 0x6C, 0x28, 0x12] (StorePre 0x30007833 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x12)) s (0x30007833 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30007833 5 13 (.sib 0 (some 5) 0 (.d8 0x12)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007833 5 13 (.sib 0 (some 5) 0 (.d8 0x12))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30007833 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x12)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f228 : InstrSpec 0x30007838 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x68] (LoadPre 0x30007838 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x68)) s (0x30007838 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30007838 6 13 (.sib 4 none 0 (.d8 0x68)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30007838 6 13 (.sib 4 none 0 (.d8 0x68))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007838 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x68)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f229 : InstrSpec 0x3000783e [0x44, 0x88, 0x6C, 0x28, 0x13] (StorePre 0x3000783e 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x13)) s (0x3000783e + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x3000783e 5 13 (.sib 0 (some 5) 0 (.d8 0x13)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000783e 5 13 (.sib 0 (some 5) 0 (.d8 0x13))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000783e 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x13)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f230 : InstrSpec 0x30007843 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x67] (LoadPre 0x30007843 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x67)) s (0x30007843 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30007843 6 13 (.sib 4 none 0 (.d8 0x67)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30007843 6 13 (.sib 4 none 0 (.d8 0x67))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007843 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x67)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f231 : InstrSpec 0x30007849 [0x44, 0x88, 0x6C, 0x28, 0x14] (StorePre 0x30007849 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x14)) s (0x30007849 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30007849 5 13 (.sib 0 (some 5) 0 (.d8 0x14)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007849 5 13 (.sib 0 (some 5) 0 (.d8 0x14))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30007849 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x14)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f232 : InstrSpec 0x3000784e [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x66] (LoadPre 0x3000784e (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x66)) s (0x3000784e + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x3000784e 6 13 (.sib 4 none 0 (.d8 0x66)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x3000784e 6 13 (.sib 4 none 0 (.d8 0x66))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000784e 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x66)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f233 : InstrSpec 0x30007854 [0x44, 0x88, 0x6C, 0x28, 0x15] (StorePre 0x30007854 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x15)) s (0x30007854 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30007854 5 13 (.sib 0 (some 5) 0 (.d8 0x15)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007854 5 13 (.sib 0 (some 5) 0 (.d8 0x15))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30007854 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x15)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f234 : InstrSpec 0x30007859 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x65] (LoadPre 0x30007859 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x65)) s (0x30007859 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30007859 6 13 (.sib 4 none 0 (.d8 0x65)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30007859 6 13 (.sib 4 none 0 (.d8 0x65))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007859 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x65)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f235 : InstrSpec 0x3000785f [0x44, 0x88, 0x6C, 0x28, 0x16] (StorePre 0x3000785f 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x16)) s (0x3000785f + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x3000785f 5 13 (.sib 0 (some 5) 0 (.d8 0x16)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000785f 5 13 (.sib 0 (some 5) 0 (.d8 0x16))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000785f 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x16)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f236 : InstrSpec 0x30007864 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x64] (LoadPre 0x30007864 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x64)) s (0x30007864 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30007864 6 13 (.sib 4 none 0 (.d8 0x64)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30007864 6 13 (.sib 4 none 0 (.d8 0x64))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007864 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x64)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f237 : InstrSpec 0x3000786a [0x44, 0x88, 0x6C, 0x28, 0x17] (StorePre 0x3000786a 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x17)) s (0x3000786a + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x3000786a 5 13 (.sib 0 (some 5) 0 (.d8 0x17)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000786a 5 13 (.sib 0 (some 5) 0 (.d8 0x17))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000786a 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x17)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f238 : InstrSpec 0x3000786f [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x63] (LoadPre 0x3000786f (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x63)) s (0x3000786f + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x3000786f 6 13 (.sib 4 none 0 (.d8 0x63)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x3000786f 6 13 (.sib 4 none 0 (.d8 0x63))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000786f 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x63)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f239 : InstrSpec 0x30007875 [0x44, 0x88, 0x6C, 0x28, 0x18] (StorePre 0x30007875 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x18)) s (0x30007875 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30007875 5 13 (.sib 0 (some 5) 0 (.d8 0x18)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007875 5 13 (.sib 0 (some 5) 0 (.d8 0x18))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30007875 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 422) (RestInside.out (n := 422) f220 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 423) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 422), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000780f) f220 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 424) (RestInside.exec (n := 424) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 422), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007814) f221 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 425) (RestInside.out (n := 425) f222 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 426) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 425), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000781d) f222 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 427) (RestInside.exec (n := 427) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 425), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007822) f223 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 428) (RestInside.out (n := 428) f224 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 429) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 428), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007828) f224 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 430) (RestInside.exec (n := 430) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 428), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000782d) f225 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 431) (RestInside.out (n := 431) f226 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 432) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 431), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007833) f226 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 433) (RestInside.exec (n := 433) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 431), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007838) f227 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 434) (RestInside.out (n := 434) f228 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 435) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 434), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000783e) f228 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 436) (RestInside.exec (n := 436) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 434), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007843) f229 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 437) (RestInside.out (n := 437) f230 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 438) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 437), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007849) f230 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 439) (RestInside.exec (n := 439) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 437), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000784e) f231 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 440) (RestInside.out (n := 440) f232 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 441) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 440), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007854) f232 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 442) (RestInside.exec (n := 442) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 440), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007859) f233 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 443) (RestInside.out (n := 443) f234 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 444) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 443), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000785f) f234 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 445) (RestInside.exec (n := 445) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 443), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007864) f235 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 446) (RestInside.out (n := 446) f236 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 447) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 446), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000786a) f236 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 448) (RestInside.exec (n := 448) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 446), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000786f) f237 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 449) (RestInside.out (n := 449) f238 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 450) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 449), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007875) f238 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 451) (RestInside.exec (n := 451) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 449), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000787a) f239 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l107315_12 code

theorem rest_l107315_10 [Bindings] (code : CodeMap) :
    Rest (n := 392) code lifted (codeRange 0x30007315 bytes_l107315) [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 389), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]
      113 0x30007795 bytes_l107315_10 b_l107315_10 := by
  have f200 : InstrSpec 0x30007795 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x72] (LoadPre 0x30007795 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x72)) s (0x30007795 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30007795 6 13 (.sib 4 none 0 (.d8 0x72)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30007795 6 13 (.sib 4 none 0 (.d8 0x72))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007795 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x72)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f201 : InstrSpec 0x3000779b [0x44, 0x88, 0x6C, 0x28, 0x05] (StorePre 0x3000779b 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x5)) s (0x3000779b + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x3000779b 5 13 (.sib 0 (some 5) 0 (.d8 0x5)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000779b 5 13 (.sib 0 (some 5) 0 (.d8 0x5))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000779b 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x5)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f202 : InstrSpec 0x300077a0 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x71] (LoadPre 0x300077a0 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x71)) s (0x300077a0 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300077a0 6 13 (.sib 4 none 0 (.d8 0x71)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x300077a0 6 13 (.sib 4 none 0 (.d8 0x71))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300077a0 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x71)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f203 : InstrSpec 0x300077a6 [0x44, 0x88, 0x6C, 0x28, 0x06] (StorePre 0x300077a6 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x6)) s (0x300077a6 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300077a6 5 13 (.sib 0 (some 5) 0 (.d8 0x6)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300077a6 5 13 (.sib 0 (some 5) 0 (.d8 0x6))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300077a6 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x6)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f204 : InstrSpec 0x300077ab [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x70] (LoadPre 0x300077ab (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s (0x300077ab + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300077ab 6 13 (.sib 4 none 0 (.d8 0x70)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x300077ab 6 13 (.sib 4 none 0 (.d8 0x70))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300077ab 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x70)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f205 : InstrSpec 0x300077b1 [0x44, 0x88, 0x6C, 0x28, 0x07] (StorePre 0x300077b1 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x7)) s (0x300077b1 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300077b1 5 13 (.sib 0 (some 5) 0 (.d8 0x7)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300077b1 5 13 (.sib 0 (some 5) 0 (.d8 0x7))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300077b1 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x7)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f206 : InstrSpec 0x300077b6 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x6F] (LoadPre 0x300077b6 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6f)) s (0x300077b6 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300077b6 6 13 (.sib 4 none 0 (.d8 0x6f)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x300077b6 6 13 (.sib 4 none 0 (.d8 0x6f))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300077b6 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x6f)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f207 : InstrSpec 0x300077bc [0x44, 0x88, 0x6C, 0x28, 0x08] (StorePre 0x300077bc 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x8)) s (0x300077bc + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300077bc 5 13 (.sib 0 (some 5) 0 (.d8 0x8)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300077bc 5 13 (.sib 0 (some 5) 0 (.d8 0x8))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300077bc 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f208 : InstrSpec 0x300077c1 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x6E] (LoadPre 0x300077c1 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6e)) s (0x300077c1 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300077c1 6 13 (.sib 4 none 0 (.d8 0x6e)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x300077c1 6 13 (.sib 4 none 0 (.d8 0x6e))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300077c1 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x6e)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f209 : InstrSpec 0x300077c7 [0x44, 0x88, 0x6C, 0x28, 0x09] (StorePre 0x300077c7 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x9)) s (0x300077c7 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300077c7 5 13 (.sib 0 (some 5) 0 (.d8 0x9)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300077c7 5 13 (.sib 0 (some 5) 0 (.d8 0x9))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300077c7 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x9)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f210 : InstrSpec 0x300077cc [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x6D] (LoadPre 0x300077cc (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6d)) s (0x300077cc + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300077cc 6 13 (.sib 4 none 0 (.d8 0x6d)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x300077cc 6 13 (.sib 4 none 0 (.d8 0x6d))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300077cc 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x6d)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f211 : InstrSpec 0x300077d2 [0x44, 0x88, 0x6C, 0x28, 0x0A] (StorePre 0x300077d2 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xa)) s (0x300077d2 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300077d2 5 13 (.sib 0 (some 5) 0 (.d8 0xa)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300077d2 5 13 (.sib 0 (some 5) 0 (.d8 0xa))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300077d2 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0xa)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f212 : InstrSpec 0x300077d7 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x6C] (LoadPre 0x300077d7 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6c)) s (0x300077d7 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300077d7 6 13 (.sib 4 none 0 (.d8 0x6c)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x300077d7 6 13 (.sib 4 none 0 (.d8 0x6c))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300077d7 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x6c)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f213 : InstrSpec 0x300077dd [0x44, 0x88, 0x6C, 0x28, 0x0B] (StorePre 0x300077dd 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xb)) s (0x300077dd + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300077dd 5 13 (.sib 0 (some 5) 0 (.d8 0xb)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300077dd 5 13 (.sib 0 (some 5) 0 (.d8 0xb))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300077dd 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0xb)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f214 : InstrSpec 0x300077e2 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x6B] (LoadPre 0x300077e2 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6b)) s (0x300077e2 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300077e2 6 13 (.sib 4 none 0 (.d8 0x6b)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x300077e2 6 13 (.sib 4 none 0 (.d8 0x6b))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300077e2 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x6b)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f215 : InstrSpec 0x300077e8 [0x44, 0x88, 0x6C, 0x28, 0x0C] (StorePre 0x300077e8 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xc)) s (0x300077e8 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300077e8 5 13 (.sib 0 (some 5) 0 (.d8 0xc)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300077e8 5 13 (.sib 0 (some 5) 0 (.d8 0xc))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300077e8 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0xc)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f216 : InstrSpec 0x300077ed [0x44, 0x0F, 0xB6, 0xAC, 0x24, 0x88, 0x00, 0x00, 0x00] (LoadPre 0x300077ed (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x300077ed + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x300077ed 9 13 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x300077ed 9 13 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300077ed 0x44 (by decide) 5 (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f217 : InstrSpec 0x300077f6 [0x44, 0x88, 0x6C, 0x28, 0x0D] (StorePre 0x300077f6 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xd)) s (0x300077f6 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300077f6 5 13 (.sib 0 (some 5) 0 (.d8 0xd)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x300077f6 5 13 (.sib 0 (some 5) 0 (.d8 0xd))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300077f6 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0xd)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f218 : InstrSpec 0x300077fb [0x44, 0x0F, 0xB6, 0xAC, 0x24, 0x80, 0x00, 0x00, 0x00] (LoadPre 0x300077fb (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x300077fb + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x300077fb 9 13 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x300077fb 9 13 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300077fb 0x44 (by decide) 5 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f219 : InstrSpec 0x30007804 [0x44, 0x88, 0x6C, 0x28, 0x0E] (StorePre 0x30007804 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xe)) s (0x30007804 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30007804 5 13 (.sib 0 (some 5) 0 (.d8 0xe)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007804 5 13 (.sib 0 (some 5) 0 (.d8 0xe))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30007804 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0xe)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 392) (RestInside.out (n := 392) f200 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 393) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 392), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000779b) f200 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 394) (RestInside.exec (n := 394) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 392), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300077a0) f201 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 395) (RestInside.out (n := 395) f202 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 396) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 395), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300077a6) f202 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 397) (RestInside.exec (n := 397) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 395), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300077ab) f203 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 398) (RestInside.out (n := 398) f204 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 399) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 398), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300077b1) f204 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 400) (RestInside.exec (n := 400) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 398), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300077b6) f205 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 401) (RestInside.out (n := 401) f206 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 402) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 401), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300077bc) f206 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 403) (RestInside.exec (n := 403) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 401), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300077c1) f207 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 404) (RestInside.out (n := 404) f208 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 405) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 404), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300077c7) f208 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 406) (RestInside.exec (n := 406) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 404), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300077cc) f209 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 407) (RestInside.out (n := 407) f210 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 408) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 407), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300077d2) f210 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 409) (RestInside.exec (n := 409) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 407), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300077d7) f211 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 410) (RestInside.out (n := 410) f212 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 411) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 410), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300077dd) f212 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 412) (RestInside.exec (n := 412) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 410), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300077e2) f213 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 413) (RestInside.out (n := 413) f214 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 414) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 413), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300077e8) f214 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 415) (RestInside.exec (n := 415) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 413), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300077ed) f215 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 416) (RestInside.out (n := 416) f216 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 417) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 416), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300077f6) f216 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 418) (RestInside.exec (n := 418) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 416), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300077fb) f217 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 419) (RestInside.out (n := 419) f218 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 420) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 419), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007804) f218 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 421) (RestInside.exec (n := 421) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 419), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007809) f219 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l107315_11 code

theorem rest_l107315_9 [Bindings] (code : CodeMap) :
    Rest (n := 357) code lifted (codeRange 0x30007315 bytes_l107315) [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 102), (8, 355), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]
      133 0x30007720 bytes_l107315_9 b_l107315_9 := by
  have f180 : InstrSpec 0x30007720 [0x44, 0x32, 0x44, 0x28, 0x3B] (LoadPre 0x30007720 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3b)) s (0x30007720 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x30007720 5 8 (.sib 0 (some 5) 0 (.d8 0x3b)))
      [.gpr 8, .gpr 0, .gpr 5] [] [.reg 8, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30007720 5 8 (.sib 0 (some 5) 0 (.d8 0x3b))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30007720 0x44 (by decide) 0 (.sib 0 (some 5) 0 (.d8 0x3b)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f181 : InstrSpec 0x30007725 [0x0F, 0xB6, 0xBC, 0x24, 0xD4, 0x00, 0x00, 0x00] (LoadPre 0x30007725 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd4)) s (0x30007725 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007725 8 7 (.sib 4 none 0 (.d32 0xd4)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (movzxR32M8Effect_footprint 0x30007725 8 7 (.sib 4 none 0 (.d32 0xd4))).toInstrSpec (movzx_r32_m8_effect_step 0x30007725 7 (.sib 4 none 0 (.d32 0xd4)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f182 : InstrSpec 0x3000772d [0x40, 0x32, 0x7C, 0x28, 0x3C] (LoadPre 0x3000772d (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3c)) s (0x3000772d + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x3000772d 5 7 (.sib 0 (some 5) 0 (.d8 0x3c)))
      [.gpr 7, .gpr 0, .gpr 5] [] [.reg 7, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000772d 5 7 (.sib 0 (some 5) 0 (.d8 0x3c))).toInstrSpec (xor_r8_m8_rex_effect_step 0x3000772d 0x40 (by decide) 7 (.sib 0 (some 5) 0 (.d8 0x3c)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f183 : InstrSpec 0x30007732 [0x0F, 0xB6, 0xB4, 0x24, 0xD5, 0x00, 0x00, 0x00] (LoadPre 0x30007732 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd5)) s (0x30007732 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007732 8 6 (.sib 4 none 0 (.d32 0xd5)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x30007732 8 6 (.sib 4 none 0 (.d32 0xd5))).toInstrSpec (movzx_r32_m8_effect_step 0x30007732 6 (.sib 4 none 0 (.d32 0xd5)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f184 : InstrSpec 0x3000773a [0x40, 0x32, 0x74, 0x28, 0x3D] (LoadPre 0x3000773a (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3d)) s (0x3000773a + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x3000773a 5 6 (.sib 0 (some 5) 0 (.d8 0x3d)))
      [.gpr 6, .gpr 0, .gpr 5] [] [.reg 6, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000773a 5 6 (.sib 0 (some 5) 0 (.d8 0x3d))).toInstrSpec (xor_r8_m8_rex_effect_step 0x3000773a 0x40 (by decide) 6 (.sib 0 (some 5) 0 (.d8 0x3d)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f185 : InstrSpec 0x3000773f [0x0F, 0xB6, 0x94, 0x24, 0xD6, 0x00, 0x00, 0x00] (LoadPre 0x3000773f (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd6)) s (0x3000773f + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x3000773f 8 2 (.sib 4 none 0 (.d32 0xd6)))
      [.gpr 4] [] [.reg 2, .rip] :=
    (movzxR32M8Effect_footprint 0x3000773f 8 2 (.sib 4 none 0 (.d32 0xd6))).toInstrSpec (movzx_r32_m8_effect_step 0x3000773f 2 (.sib 4 none 0 (.d32 0xd6)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f186 : InstrSpec 0x30007747 [0x32, 0x54, 0x28, 0x3E] (LoadPre 0x30007747 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3e)) s (0x30007747 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30007747 4 2 (.sib 0 (some 5) 0 (.d8 0x3e)))
      [.gpr 2, .gpr 0, .gpr 5] [] [.reg 2, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30007747 4 2 (.sib 0 (some 5) 0 (.d8 0x3e))).toInstrSpec (xor_r8_m8_effect_step 0x30007747 2 (by decide) (.sib 0 (some 5) 0 (.d8 0x3e)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f187 : InstrSpec 0x3000774b [0x0F, 0xB6, 0x8C, 0x24, 0xD7, 0x00, 0x00, 0x00] (LoadPre 0x3000774b (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd7)) s (0x3000774b + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x3000774b 8 1 (.sib 4 none 0 (.d32 0xd7)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x3000774b 8 1 (.sib 4 none 0 (.d32 0xd7))).toInstrSpec (movzx_r32_m8_effect_step 0x3000774b 1 (.sib 4 none 0 (.d32 0xd7)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f188 : InstrSpec 0x30007753 [0x32, 0x4C, 0x28, 0x3F] (LoadPre 0x30007753 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3f)) s (0x30007753 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30007753 4 1 (.sib 0 (some 5) 0 (.d8 0x3f)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30007753 4 1 (.sib 0 (some 5) 0 (.d8 0x3f))).toInstrSpec (xor_r8_m8_effect_step 0x30007753 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x3f)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f189 : InstrSpec 0x30007757 [0x48, 0x8B, 0x84, 0x24, 0xD8, 0x00, 0x00, 0x00] (LoadPre 0x30007757 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd8)) s (0x30007757 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30007757 0 (.sib 4 none 0 (.d32 0xd8)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30007757 0 (.sib 4 none 0 (.d32 0xd8))).toInstrSpec (mov_r64_m64_effect_step 0x30007757 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0xd8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f190 : InstrSpec 0x3000775f [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x77] (LoadPre 0x3000775f (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x77)) s (0x3000775f + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x3000775f 6 13 (.sib 4 none 0 (.d8 0x77)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x3000775f 6 13 (.sib 4 none 0 (.d8 0x77))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000775f 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x77)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f191 : InstrSpec 0x30007765 [0x44, 0x88, 0x2C, 0x28] (StorePre 0x30007765 4 (fun s => AddrMode.addr (.sib 0 (some 5) 0 .none) s (0x30007765 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007765 4 13 (.sib 0 (some 5) 0 .none))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007765 4 13 (.sib 0 (some 5) 0 .none)).toInstrSpec (mov_m8_r8_rex_effect_step 0x30007765 0x44 (by decide) 5 (.sib 0 (some 5) 0 .none) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f192 : InstrSpec 0x30007769 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x76] (LoadPre 0x30007769 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x76)) s (0x30007769 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30007769 6 13 (.sib 4 none 0 (.d8 0x76)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30007769 6 13 (.sib 4 none 0 (.d8 0x76))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007769 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x76)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f193 : InstrSpec 0x3000776f [0x44, 0x88, 0x6C, 0x28, 0x01] (StorePre 0x3000776f 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1)) s (0x3000776f + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x3000776f 5 13 (.sib 0 (some 5) 0 (.d8 0x1)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000776f 5 13 (.sib 0 (some 5) 0 (.d8 0x1))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000776f 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x1)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f194 : InstrSpec 0x30007774 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x75] (LoadPre 0x30007774 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x75)) s (0x30007774 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30007774 6 13 (.sib 4 none 0 (.d8 0x75)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30007774 6 13 (.sib 4 none 0 (.d8 0x75))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007774 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x75)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f195 : InstrSpec 0x3000777a [0x44, 0x88, 0x6C, 0x28, 0x02] (StorePre 0x3000777a 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2)) s (0x3000777a + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x3000777a 5 13 (.sib 0 (some 5) 0 (.d8 0x2)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000777a 5 13 (.sib 0 (some 5) 0 (.d8 0x2))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000777a 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x2)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f196 : InstrSpec 0x3000777f [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x74] (LoadPre 0x3000777f (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x74)) s (0x3000777f + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x3000777f 6 13 (.sib 4 none 0 (.d8 0x74)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x3000777f 6 13 (.sib 4 none 0 (.d8 0x74))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000777f 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x74)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f197 : InstrSpec 0x30007785 [0x44, 0x88, 0x6C, 0x28, 0x03] (StorePre 0x30007785 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3)) s (0x30007785 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30007785 5 13 (.sib 0 (some 5) 0 (.d8 0x3)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007785 5 13 (.sib 0 (some 5) 0 (.d8 0x3))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30007785 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x3)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f198 : InstrSpec 0x3000778a [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x73] (LoadPre 0x3000778a (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x73)) s (0x3000778a + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x3000778a 6 13 (.sib 4 none 0 (.d8 0x73)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x3000778a 6 13 (.sib 4 none 0 (.d8 0x73))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000778a 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x73)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f199 : InstrSpec 0x30007790 [0x44, 0x88, 0x6C, 0x28, 0x04] (StorePre 0x30007790 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x4)) s (0x30007790 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30007790 5 13 (.sib 0 (some 5) 0 (.d8 0x4)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007790 5 13 (.sib 0 (some 5) 0 (.d8 0x4))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30007790 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x4)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 357) (RestInside.out (n := 357) f180 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 358) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 102), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007725) f180 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 359) (RestInside.out (n := 359) f181 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 360) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 359), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000772d) f181 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 361) (RestInside.out (n := 361) f182 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 362) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007732) f182 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 363) (RestInside.out (n := 363) f183 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 364) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 363), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000773a) f183 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 365) (RestInside.out (n := 365) f184 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 366) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000773f) f184 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 367) (RestInside.out (n := 367) f185 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 368) (ρ' := [(0, 91), (1, 324), (2, 367), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007747) f185 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 369) (RestInside.out (n := 369) f186 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 370) (ρ' := [(0, 91), (1, 324), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000774b) f186 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 371) (RestInside.out (n := 371) f187 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 372) (ρ' := [(0, 91), (1, 371), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007753) f187 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 373) (RestInside.out (n := 373) f188 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 374) (ρ' := [(0, 91), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007757) f188 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 375) (RestInside.out (n := 375) f189 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 376) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000775f) f189 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 377) (RestInside.out (n := 377) f190 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 378) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 377), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007765) f190 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 379) (RestInside.exec (n := 379) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 377), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007769) f191 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 380) (RestInside.out (n := 380) f192 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 381) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 380), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000776f) f192 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 382) (RestInside.exec (n := 382) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 380), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007774) f193 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 383) (RestInside.out (n := 383) f194 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 384) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 383), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000777a) f194 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 385) (RestInside.exec (n := 385) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 383), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000777f) f195 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 386) (RestInside.out (n := 386) f196 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 387) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 386), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007785) f196 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 388) (RestInside.exec (n := 388) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 386), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000778a) f197 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 389) (RestInside.out (n := 389) f198 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 390) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 389), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007790) f198 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 391) (RestInside.exec (n := 391) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 389), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007795) f199 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l107315_10 code

theorem rest_l107315_8 [Bindings] (code : CodeMap) :
    Rest (n := 319) code lifted (codeRange 0x30007315 bytes_l107315) [(0, 91), (1, 317), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]
      153 0x3000769f bytes_l107315_8 b_l107315_8 := by
  have f160 : InstrSpec 0x3000769f [0x32, 0x4C, 0x28, 0x32] (LoadPre 0x3000769f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x32)) s (0x3000769f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000769f 4 1 (.sib 0 (some 5) 0 (.d8 0x32)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000769f 4 1 (.sib 0 (some 5) 0 (.d8 0x32))).toInstrSpec (xor_r8_m8_effect_step 0x3000769f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x32)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f161 : InstrSpec 0x300076a3 [0x88, 0x4C, 0x24, 0x49] (StorePre 0x300076a3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x49)) s (0x300076a3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300076a3 4 1 (.sib 4 none 0 (.d8 0x49)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300076a3 4 1 (.sib 4 none 0 (.d8 0x49))).toInstrSpec (mov_m8_r8_effect_step 0x300076a3 1 (by decide) (.sib 4 none 0 (.d8 0x49)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f162 : InstrSpec 0x300076a7 [0x0F, 0xB6, 0x8C, 0x24, 0xCB, 0x00, 0x00, 0x00] (LoadPre 0x300076a7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xcb)) s (0x300076a7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300076a7 8 1 (.sib 4 none 0 (.d32 0xcb)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300076a7 8 1 (.sib 4 none 0 (.d32 0xcb))).toInstrSpec (movzx_r32_m8_effect_step 0x300076a7 1 (.sib 4 none 0 (.d32 0xcb)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f163 : InstrSpec 0x300076af [0x32, 0x4C, 0x28, 0x33] (LoadPre 0x300076af (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x33)) s (0x300076af + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300076af 4 1 (.sib 0 (some 5) 0 (.d8 0x33)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300076af 4 1 (.sib 0 (some 5) 0 (.d8 0x33))).toInstrSpec (xor_r8_m8_effect_step 0x300076af 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x33)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f164 : InstrSpec 0x300076b3 [0x88, 0x4C, 0x24, 0x48] (StorePre 0x300076b3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s (0x300076b3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300076b3 4 1 (.sib 4 none 0 (.d8 0x48)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300076b3 4 1 (.sib 4 none 0 (.d8 0x48))).toInstrSpec (mov_m8_r8_effect_step 0x300076b3 1 (by decide) (.sib 4 none 0 (.d8 0x48)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f165 : InstrSpec 0x300076b7 [0x44, 0x0F, 0xB6, 0xA4, 0x24, 0xCC, 0x00, 0x00, 0x00] (LoadPre 0x300076b7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xcc)) s (0x300076b7 + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x300076b7 9 12 (.sib 4 none 0 (.d32 0xcc)))
      [.gpr 4] [] [.reg 12, .rip] :=
    (movzxR32M8Effect_footprint 0x300076b7 9 12 (.sib 4 none 0 (.d32 0xcc))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300076b7 0x44 (by decide) 4 (.sib 4 none 0 (.d32 0xcc)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f166 : InstrSpec 0x300076c0 [0x44, 0x32, 0x64, 0x28, 0x34] (LoadPre 0x300076c0 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x34)) s (0x300076c0 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x300076c0 5 12 (.sib 0 (some 5) 0 (.d8 0x34)))
      [.gpr 12, .gpr 0, .gpr 5] [] [.reg 12, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300076c0 5 12 (.sib 0 (some 5) 0 (.d8 0x34))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300076c0 0x44 (by decide) 4 (.sib 0 (some 5) 0 (.d8 0x34)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f167 : InstrSpec 0x300076c5 [0x44, 0x0F, 0xB6, 0xBC, 0x24, 0xCD, 0x00, 0x00, 0x00] (LoadPre 0x300076c5 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xcd)) s (0x300076c5 + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x300076c5 9 15 (.sib 4 none 0 (.d32 0xcd)))
      [.gpr 4] [] [.reg 15, .rip] :=
    (movzxR32M8Effect_footprint 0x300076c5 9 15 (.sib 4 none 0 (.d32 0xcd))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300076c5 0x44 (by decide) 7 (.sib 4 none 0 (.d32 0xcd)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f168 : InstrSpec 0x300076ce [0x44, 0x32, 0x7C, 0x28, 0x35] (LoadPre 0x300076ce (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x35)) s (0x300076ce + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x300076ce 5 15 (.sib 0 (some 5) 0 (.d8 0x35)))
      [.gpr 15, .gpr 0, .gpr 5] [] [.reg 15, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300076ce 5 15 (.sib 0 (some 5) 0 (.d8 0x35))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300076ce 0x44 (by decide) 7 (.sib 0 (some 5) 0 (.d8 0x35)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f169 : InstrSpec 0x300076d3 [0x44, 0x0F, 0xB6, 0xB4, 0x24, 0xCE, 0x00, 0x00, 0x00] (LoadPre 0x300076d3 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xce)) s (0x300076d3 + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x300076d3 9 14 (.sib 4 none 0 (.d32 0xce)))
      [.gpr 4] [] [.reg 14, .rip] :=
    (movzxR32M8Effect_footprint 0x300076d3 9 14 (.sib 4 none 0 (.d32 0xce))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300076d3 0x44 (by decide) 6 (.sib 4 none 0 (.d32 0xce)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f170 : InstrSpec 0x300076dc [0x44, 0x32, 0x74, 0x28, 0x36] (LoadPre 0x300076dc (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x36)) s (0x300076dc + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x300076dc 5 14 (.sib 0 (some 5) 0 (.d8 0x36)))
      [.gpr 14, .gpr 0, .gpr 5] [] [.reg 14, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300076dc 5 14 (.sib 0 (some 5) 0 (.d8 0x36))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300076dc 0x44 (by decide) 6 (.sib 0 (some 5) 0 (.d8 0x36)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f171 : InstrSpec 0x300076e1 [0x0F, 0xB6, 0x9C, 0x24, 0xCF, 0x00, 0x00, 0x00] (LoadPre 0x300076e1 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xcf)) s (0x300076e1 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300076e1 8 3 (.sib 4 none 0 (.d32 0xcf)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (movzxR32M8Effect_footprint 0x300076e1 8 3 (.sib 4 none 0 (.d32 0xcf))).toInstrSpec (movzx_r32_m8_effect_step 0x300076e1 3 (.sib 4 none 0 (.d32 0xcf)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f172 : InstrSpec 0x300076e9 [0x32, 0x5C, 0x28, 0x37] (LoadPre 0x300076e9 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x37)) s (0x300076e9 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300076e9 4 3 (.sib 0 (some 5) 0 (.d8 0x37)))
      [.gpr 3, .gpr 0, .gpr 5] [] [.reg 3, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300076e9 4 3 (.sib 0 (some 5) 0 (.d8 0x37))).toInstrSpec (xor_r8_m8_effect_step 0x300076e9 3 (by decide) (.sib 0 (some 5) 0 (.d8 0x37)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f173 : InstrSpec 0x300076ed [0x44, 0x0F, 0xB6, 0x9C, 0x24, 0xD0, 0x00, 0x00, 0x00] (LoadPre 0x300076ed (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd0)) s (0x300076ed + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x300076ed 9 11 (.sib 4 none 0 (.d32 0xd0)))
      [.gpr 4] [] [.reg 11, .rip] :=
    (movzxR32M8Effect_footprint 0x300076ed 9 11 (.sib 4 none 0 (.d32 0xd0))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300076ed 0x44 (by decide) 3 (.sib 4 none 0 (.d32 0xd0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f174 : InstrSpec 0x300076f6 [0x44, 0x32, 0x5C, 0x28, 0x38] (LoadPre 0x300076f6 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x38)) s (0x300076f6 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x300076f6 5 11 (.sib 0 (some 5) 0 (.d8 0x38)))
      [.gpr 11, .gpr 0, .gpr 5] [] [.reg 11, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300076f6 5 11 (.sib 0 (some 5) 0 (.d8 0x38))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300076f6 0x44 (by decide) 3 (.sib 0 (some 5) 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f175 : InstrSpec 0x300076fb [0x44, 0x0F, 0xB6, 0x94, 0x24, 0xD1, 0x00, 0x00, 0x00] (LoadPre 0x300076fb (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd1)) s (0x300076fb + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x300076fb 9 10 (.sib 4 none 0 (.d32 0xd1)))
      [.gpr 4] [] [.reg 10, .rip] :=
    (movzxR32M8Effect_footprint 0x300076fb 9 10 (.sib 4 none 0 (.d32 0xd1))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300076fb 0x44 (by decide) 2 (.sib 4 none 0 (.d32 0xd1)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f176 : InstrSpec 0x30007704 [0x44, 0x32, 0x54, 0x28, 0x39] (LoadPre 0x30007704 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x39)) s (0x30007704 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x30007704 5 10 (.sib 0 (some 5) 0 (.d8 0x39)))
      [.gpr 10, .gpr 0, .gpr 5] [] [.reg 10, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30007704 5 10 (.sib 0 (some 5) 0 (.d8 0x39))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30007704 0x44 (by decide) 2 (.sib 0 (some 5) 0 (.d8 0x39)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f177 : InstrSpec 0x30007709 [0x44, 0x0F, 0xB6, 0x8C, 0x24, 0xD2, 0x00, 0x00, 0x00] (LoadPre 0x30007709 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd2)) s (0x30007709 + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x30007709 9 9 (.sib 4 none 0 (.d32 0xd2)))
      [.gpr 4] [] [.reg 9, .rip] :=
    (movzxR32M8Effect_footprint 0x30007709 9 9 (.sib 4 none 0 (.d32 0xd2))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007709 0x44 (by decide) 1 (.sib 4 none 0 (.d32 0xd2)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f178 : InstrSpec 0x30007712 [0x44, 0x32, 0x4C, 0x28, 0x3A] (LoadPre 0x30007712 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3a)) s (0x30007712 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x30007712 5 9 (.sib 0 (some 5) 0 (.d8 0x3a)))
      [.gpr 9, .gpr 0, .gpr 5] [] [.reg 9, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30007712 5 9 (.sib 0 (some 5) 0 (.d8 0x3a))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30007712 0x44 (by decide) 1 (.sib 0 (some 5) 0 (.d8 0x3a)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f179 : InstrSpec 0x30007717 [0x44, 0x0F, 0xB6, 0x84, 0x24, 0xD3, 0x00, 0x00, 0x00] (LoadPre 0x30007717 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd3)) s (0x30007717 + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x30007717 9 8 (.sib 4 none 0 (.d32 0xd3)))
      [.gpr 4] [] [.reg 8, .rip] :=
    (movzxR32M8Effect_footprint 0x30007717 9 8 (.sib 4 none 0 (.d32 0xd3))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007717 0x44 (by decide) 0 (.sib 4 none 0 (.d32 0xd3)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 319) (RestInside.out (n := 319) f160 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 320) (ρ' := [(0, 91), (1, 319), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300076a3) f160 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 321) (RestInside.exec (n := 321) (ρ' := [(0, 91), (1, 319), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300076a7) f161 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 322) (RestInside.out (n := 322) f162 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 323) (ρ' := [(0, 91), (1, 322), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300076af) f162 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 324) (RestInside.out (n := 324) f163 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 325) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300076b3) f163 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 326) (RestInside.exec (n := 326) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300076b7) f164 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 327) (RestInside.out (n := 327) f165 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 328) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 327), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300076c0) f165 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 329) (RestInside.out (n := 329) f166 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 330) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 329), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300076c5) f166 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 331) (RestInside.out (n := 331) f167 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 332) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 329), (13, 129), (14, 120), (15, 331), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300076ce) f167 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 333) (RestInside.out (n := 333) f168 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 334) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 329), (13, 129), (14, 120), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300076d3) f168 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 335) (RestInside.out (n := 335) f169 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 336) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 329), (13, 129), (14, 335), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300076dc) f169 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 337) (RestInside.out (n := 337) f170 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 338) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300076e1) f170 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 339) (RestInside.out (n := 339) f171 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 340) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 339), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300076e9) f171 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 341) (RestInside.out (n := 341) f172 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 342) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300076ed) f172 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 343) (RestInside.out (n := 343) f173 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 344) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 343), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300076f6) f173 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 345) (RestInside.out (n := 345) f174 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 346) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300076fb) f174 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 347) (RestInside.out (n := 347) f175 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 348) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 347), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007704) f175 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 349) (RestInside.out (n := 349) f176 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 350) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007709) f176 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 351) (RestInside.out (n := 351) f177 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 352) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 351), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007712) f177 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 353) (RestInside.out (n := 353) f178 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 354) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007717) f178 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 355) (RestInside.out (n := 355) f179 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 356) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 102), (8, 355), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007720) f179 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l107315_9 code

theorem rest_l107315_7 [Bindings] (code : CodeMap) :
    Rest (n := 286) code lifted (codeRange 0x30007315 bytes_l107315) [(0, 91), (1, 284), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]
      173 0x30007633 bytes_l107315_7 b_l107315_7 := by
  have f140 : InstrSpec 0x30007633 [0x88, 0x4C, 0x24, 0x50] (StorePre 0x30007633 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x50)) s (0x30007633 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007633 4 1 (.sib 4 none 0 (.d8 0x50)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007633 4 1 (.sib 4 none 0 (.d8 0x50))).toInstrSpec (mov_m8_r8_effect_step 0x30007633 1 (by decide) (.sib 4 none 0 (.d8 0x50)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f141 : InstrSpec 0x30007637 [0x0F, 0xB6, 0x8C, 0x24, 0xC4, 0x00, 0x00, 0x00] (LoadPre 0x30007637 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc4)) s (0x30007637 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007637 8 1 (.sib 4 none 0 (.d32 0xc4)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007637 8 1 (.sib 4 none 0 (.d32 0xc4))).toInstrSpec (movzx_r32_m8_effect_step 0x30007637 1 (.sib 4 none 0 (.d32 0xc4)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f142 : InstrSpec 0x3000763f [0x32, 0x4C, 0x28, 0x2C] (LoadPre 0x3000763f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2c)) s (0x3000763f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000763f 4 1 (.sib 0 (some 5) 0 (.d8 0x2c)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000763f 4 1 (.sib 0 (some 5) 0 (.d8 0x2c))).toInstrSpec (xor_r8_m8_effect_step 0x3000763f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x2c)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f143 : InstrSpec 0x30007643 [0x88, 0x4C, 0x24, 0x4F] (StorePre 0x30007643 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4f)) s (0x30007643 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007643 4 1 (.sib 4 none 0 (.d8 0x4f)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007643 4 1 (.sib 4 none 0 (.d8 0x4f))).toInstrSpec (mov_m8_r8_effect_step 0x30007643 1 (by decide) (.sib 4 none 0 (.d8 0x4f)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f144 : InstrSpec 0x30007647 [0x0F, 0xB6, 0x8C, 0x24, 0xC5, 0x00, 0x00, 0x00] (LoadPre 0x30007647 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc5)) s (0x30007647 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007647 8 1 (.sib 4 none 0 (.d32 0xc5)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007647 8 1 (.sib 4 none 0 (.d32 0xc5))).toInstrSpec (movzx_r32_m8_effect_step 0x30007647 1 (.sib 4 none 0 (.d32 0xc5)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f145 : InstrSpec 0x3000764f [0x32, 0x4C, 0x28, 0x2D] (LoadPre 0x3000764f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2d)) s (0x3000764f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000764f 4 1 (.sib 0 (some 5) 0 (.d8 0x2d)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000764f 4 1 (.sib 0 (some 5) 0 (.d8 0x2d))).toInstrSpec (xor_r8_m8_effect_step 0x3000764f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x2d)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f146 : InstrSpec 0x30007653 [0x88, 0x4C, 0x24, 0x4E] (StorePre 0x30007653 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4e)) s (0x30007653 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007653 4 1 (.sib 4 none 0 (.d8 0x4e)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007653 4 1 (.sib 4 none 0 (.d8 0x4e))).toInstrSpec (mov_m8_r8_effect_step 0x30007653 1 (by decide) (.sib 4 none 0 (.d8 0x4e)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f147 : InstrSpec 0x30007657 [0x0F, 0xB6, 0x8C, 0x24, 0xC6, 0x00, 0x00, 0x00] (LoadPre 0x30007657 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc6)) s (0x30007657 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007657 8 1 (.sib 4 none 0 (.d32 0xc6)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007657 8 1 (.sib 4 none 0 (.d32 0xc6))).toInstrSpec (movzx_r32_m8_effect_step 0x30007657 1 (.sib 4 none 0 (.d32 0xc6)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f148 : InstrSpec 0x3000765f [0x32, 0x4C, 0x28, 0x2E] (LoadPre 0x3000765f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2e)) s (0x3000765f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000765f 4 1 (.sib 0 (some 5) 0 (.d8 0x2e)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000765f 4 1 (.sib 0 (some 5) 0 (.d8 0x2e))).toInstrSpec (xor_r8_m8_effect_step 0x3000765f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x2e)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f149 : InstrSpec 0x30007663 [0x88, 0x4C, 0x24, 0x4D] (StorePre 0x30007663 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4d)) s (0x30007663 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007663 4 1 (.sib 4 none 0 (.d8 0x4d)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007663 4 1 (.sib 4 none 0 (.d8 0x4d))).toInstrSpec (mov_m8_r8_effect_step 0x30007663 1 (by decide) (.sib 4 none 0 (.d8 0x4d)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f150 : InstrSpec 0x30007667 [0x0F, 0xB6, 0x8C, 0x24, 0xC7, 0x00, 0x00, 0x00] (LoadPre 0x30007667 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc7)) s (0x30007667 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007667 8 1 (.sib 4 none 0 (.d32 0xc7)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007667 8 1 (.sib 4 none 0 (.d32 0xc7))).toInstrSpec (movzx_r32_m8_effect_step 0x30007667 1 (.sib 4 none 0 (.d32 0xc7)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f151 : InstrSpec 0x3000766f [0x32, 0x4C, 0x28, 0x2F] (LoadPre 0x3000766f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2f)) s (0x3000766f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000766f 4 1 (.sib 0 (some 5) 0 (.d8 0x2f)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000766f 4 1 (.sib 0 (some 5) 0 (.d8 0x2f))).toInstrSpec (xor_r8_m8_effect_step 0x3000766f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x2f)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f152 : InstrSpec 0x30007673 [0x88, 0x4C, 0x24, 0x4C] (StorePre 0x30007673 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4c)) s (0x30007673 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007673 4 1 (.sib 4 none 0 (.d8 0x4c)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007673 4 1 (.sib 4 none 0 (.d8 0x4c))).toInstrSpec (mov_m8_r8_effect_step 0x30007673 1 (by decide) (.sib 4 none 0 (.d8 0x4c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f153 : InstrSpec 0x30007677 [0x0F, 0xB6, 0x8C, 0x24, 0xC8, 0x00, 0x00, 0x00] (LoadPre 0x30007677 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc8)) s (0x30007677 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007677 8 1 (.sib 4 none 0 (.d32 0xc8)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007677 8 1 (.sib 4 none 0 (.d32 0xc8))).toInstrSpec (movzx_r32_m8_effect_step 0x30007677 1 (.sib 4 none 0 (.d32 0xc8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f154 : InstrSpec 0x3000767f [0x32, 0x4C, 0x28, 0x30] (LoadPre 0x3000767f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x30)) s (0x3000767f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000767f 4 1 (.sib 0 (some 5) 0 (.d8 0x30)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000767f 4 1 (.sib 0 (some 5) 0 (.d8 0x30))).toInstrSpec (xor_r8_m8_effect_step 0x3000767f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f155 : InstrSpec 0x30007683 [0x88, 0x4C, 0x24, 0x4B] (StorePre 0x30007683 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4b)) s (0x30007683 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007683 4 1 (.sib 4 none 0 (.d8 0x4b)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007683 4 1 (.sib 4 none 0 (.d8 0x4b))).toInstrSpec (mov_m8_r8_effect_step 0x30007683 1 (by decide) (.sib 4 none 0 (.d8 0x4b)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f156 : InstrSpec 0x30007687 [0x0F, 0xB6, 0x8C, 0x24, 0xC9, 0x00, 0x00, 0x00] (LoadPre 0x30007687 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc9)) s (0x30007687 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007687 8 1 (.sib 4 none 0 (.d32 0xc9)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007687 8 1 (.sib 4 none 0 (.d32 0xc9))).toInstrSpec (movzx_r32_m8_effect_step 0x30007687 1 (.sib 4 none 0 (.d32 0xc9)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f157 : InstrSpec 0x3000768f [0x32, 0x4C, 0x28, 0x31] (LoadPre 0x3000768f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x31)) s (0x3000768f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000768f 4 1 (.sib 0 (some 5) 0 (.d8 0x31)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000768f 4 1 (.sib 0 (some 5) 0 (.d8 0x31))).toInstrSpec (xor_r8_m8_effect_step 0x3000768f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x31)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f158 : InstrSpec 0x30007693 [0x88, 0x4C, 0x24, 0x4A] (StorePre 0x30007693 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4a)) s (0x30007693 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007693 4 1 (.sib 4 none 0 (.d8 0x4a)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007693 4 1 (.sib 4 none 0 (.d8 0x4a))).toInstrSpec (mov_m8_r8_effect_step 0x30007693 1 (by decide) (.sib 4 none 0 (.d8 0x4a)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f159 : InstrSpec 0x30007697 [0x0F, 0xB6, 0x8C, 0x24, 0xCA, 0x00, 0x00, 0x00] (LoadPre 0x30007697 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xca)) s (0x30007697 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007697 8 1 (.sib 4 none 0 (.d32 0xca)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007697 8 1 (.sib 4 none 0 (.d32 0xca))).toInstrSpec (movzx_r32_m8_effect_step 0x30007697 1 (.sib 4 none 0 (.d32 0xca)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 286) (RestInside.exec (n := 286) (ρ' := [(0, 91), (1, 284), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007637) f140 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 287) (RestInside.out (n := 287) f141 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 288) (ρ' := [(0, 91), (1, 287), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000763f) f141 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 289) (RestInside.out (n := 289) f142 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 290) (ρ' := [(0, 91), (1, 289), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007643) f142 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 291) (RestInside.exec (n := 291) (ρ' := [(0, 91), (1, 289), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007647) f143 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 292) (RestInside.out (n := 292) f144 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 293) (ρ' := [(0, 91), (1, 292), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000764f) f144 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 294) (RestInside.out (n := 294) f145 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 295) (ρ' := [(0, 91), (1, 294), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007653) f145 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 296) (RestInside.exec (n := 296) (ρ' := [(0, 91), (1, 294), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007657) f146 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 297) (RestInside.out (n := 297) f147 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 298) (ρ' := [(0, 91), (1, 297), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000765f) f147 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 299) (RestInside.out (n := 299) f148 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 300) (ρ' := [(0, 91), (1, 299), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007663) f148 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 301) (RestInside.exec (n := 301) (ρ' := [(0, 91), (1, 299), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007667) f149 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 302) (RestInside.out (n := 302) f150 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 303) (ρ' := [(0, 91), (1, 302), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000766f) f150 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 304) (RestInside.out (n := 304) f151 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 305) (ρ' := [(0, 91), (1, 304), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007673) f151 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 306) (RestInside.exec (n := 306) (ρ' := [(0, 91), (1, 304), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007677) f152 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 307) (RestInside.out (n := 307) f153 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 308) (ρ' := [(0, 91), (1, 307), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000767f) f153 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 309) (RestInside.out (n := 309) f154 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 310) (ρ' := [(0, 91), (1, 309), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007683) f154 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 311) (RestInside.exec (n := 311) (ρ' := [(0, 91), (1, 309), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007687) f155 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 312) (RestInside.out (n := 312) f156 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 313) (ρ' := [(0, 91), (1, 312), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000768f) f156 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 314) (RestInside.out (n := 314) f157 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 315) (ρ' := [(0, 91), (1, 314), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007693) f157 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 316) (RestInside.exec (n := 316) (ρ' := [(0, 91), (1, 314), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007697) f158 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 317) (RestInside.out (n := 317) f159 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 318) (ρ' := [(0, 91), (1, 317), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000769f) f159 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l107315_8 code

theorem rest_l107315_6 [Bindings] (code : CodeMap) :
    Rest (n := 252) code lifted (codeRange 0x30007315 bytes_l107315) [(0, 91), (1, 249), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]
      193 0x300075c7 bytes_l107315_6 b_l107315_6 := by
  have f120 : InstrSpec 0x300075c7 [0x0F, 0xB6, 0x8C, 0x24, 0xBD, 0x00, 0x00, 0x00] (LoadPre 0x300075c7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xbd)) s (0x300075c7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300075c7 8 1 (.sib 4 none 0 (.d32 0xbd)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300075c7 8 1 (.sib 4 none 0 (.d32 0xbd))).toInstrSpec (movzx_r32_m8_effect_step 0x300075c7 1 (.sib 4 none 0 (.d32 0xbd)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f121 : InstrSpec 0x300075cf [0x32, 0x4C, 0x28, 0x25] (LoadPre 0x300075cf (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x25)) s (0x300075cf + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300075cf 4 1 (.sib 0 (some 5) 0 (.d8 0x25)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300075cf 4 1 (.sib 0 (some 5) 0 (.d8 0x25))).toInstrSpec (xor_r8_m8_effect_step 0x300075cf 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x25)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f122 : InstrSpec 0x300075d3 [0x88, 0x4C, 0x24, 0x56] (StorePre 0x300075d3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x56)) s (0x300075d3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300075d3 4 1 (.sib 4 none 0 (.d8 0x56)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300075d3 4 1 (.sib 4 none 0 (.d8 0x56))).toInstrSpec (mov_m8_r8_effect_step 0x300075d3 1 (by decide) (.sib 4 none 0 (.d8 0x56)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f123 : InstrSpec 0x300075d7 [0x0F, 0xB6, 0x8C, 0x24, 0xBE, 0x00, 0x00, 0x00] (LoadPre 0x300075d7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xbe)) s (0x300075d7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300075d7 8 1 (.sib 4 none 0 (.d32 0xbe)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300075d7 8 1 (.sib 4 none 0 (.d32 0xbe))).toInstrSpec (movzx_r32_m8_effect_step 0x300075d7 1 (.sib 4 none 0 (.d32 0xbe)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f124 : InstrSpec 0x300075df [0x32, 0x4C, 0x28, 0x26] (LoadPre 0x300075df (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x26)) s (0x300075df + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300075df 4 1 (.sib 0 (some 5) 0 (.d8 0x26)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300075df 4 1 (.sib 0 (some 5) 0 (.d8 0x26))).toInstrSpec (xor_r8_m8_effect_step 0x300075df 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x26)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f125 : InstrSpec 0x300075e3 [0x88, 0x4C, 0x24, 0x55] (StorePre 0x300075e3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x55)) s (0x300075e3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300075e3 4 1 (.sib 4 none 0 (.d8 0x55)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300075e3 4 1 (.sib 4 none 0 (.d8 0x55))).toInstrSpec (mov_m8_r8_effect_step 0x300075e3 1 (by decide) (.sib 4 none 0 (.d8 0x55)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f126 : InstrSpec 0x300075e7 [0x0F, 0xB6, 0x8C, 0x24, 0xBF, 0x00, 0x00, 0x00] (LoadPre 0x300075e7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xbf)) s (0x300075e7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300075e7 8 1 (.sib 4 none 0 (.d32 0xbf)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300075e7 8 1 (.sib 4 none 0 (.d32 0xbf))).toInstrSpec (movzx_r32_m8_effect_step 0x300075e7 1 (.sib 4 none 0 (.d32 0xbf)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f127 : InstrSpec 0x300075ef [0x32, 0x4C, 0x28, 0x27] (LoadPre 0x300075ef (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x27)) s (0x300075ef + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300075ef 4 1 (.sib 0 (some 5) 0 (.d8 0x27)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300075ef 4 1 (.sib 0 (some 5) 0 (.d8 0x27))).toInstrSpec (xor_r8_m8_effect_step 0x300075ef 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x27)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f128 : InstrSpec 0x300075f3 [0x88, 0x4C, 0x24, 0x54] (StorePre 0x300075f3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x54)) s (0x300075f3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300075f3 4 1 (.sib 4 none 0 (.d8 0x54)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300075f3 4 1 (.sib 4 none 0 (.d8 0x54))).toInstrSpec (mov_m8_r8_effect_step 0x300075f3 1 (by decide) (.sib 4 none 0 (.d8 0x54)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f129 : InstrSpec 0x300075f7 [0x0F, 0xB6, 0x8C, 0x24, 0xC0, 0x00, 0x00, 0x00] (LoadPre 0x300075f7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc0)) s (0x300075f7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300075f7 8 1 (.sib 4 none 0 (.d32 0xc0)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300075f7 8 1 (.sib 4 none 0 (.d32 0xc0))).toInstrSpec (movzx_r32_m8_effect_step 0x300075f7 1 (.sib 4 none 0 (.d32 0xc0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f130 : InstrSpec 0x300075ff [0x32, 0x4C, 0x28, 0x28] (LoadPre 0x300075ff (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x28)) s (0x300075ff + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300075ff 4 1 (.sib 0 (some 5) 0 (.d8 0x28)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300075ff 4 1 (.sib 0 (some 5) 0 (.d8 0x28))).toInstrSpec (xor_r8_m8_effect_step 0x300075ff 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f131 : InstrSpec 0x30007603 [0x88, 0x4C, 0x24, 0x53] (StorePre 0x30007603 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x53)) s (0x30007603 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007603 4 1 (.sib 4 none 0 (.d8 0x53)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007603 4 1 (.sib 4 none 0 (.d8 0x53))).toInstrSpec (mov_m8_r8_effect_step 0x30007603 1 (by decide) (.sib 4 none 0 (.d8 0x53)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f132 : InstrSpec 0x30007607 [0x0F, 0xB6, 0x8C, 0x24, 0xC1, 0x00, 0x00, 0x00] (LoadPre 0x30007607 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc1)) s (0x30007607 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007607 8 1 (.sib 4 none 0 (.d32 0xc1)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007607 8 1 (.sib 4 none 0 (.d32 0xc1))).toInstrSpec (movzx_r32_m8_effect_step 0x30007607 1 (.sib 4 none 0 (.d32 0xc1)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f133 : InstrSpec 0x3000760f [0x32, 0x4C, 0x28, 0x29] (LoadPre 0x3000760f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x29)) s (0x3000760f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000760f 4 1 (.sib 0 (some 5) 0 (.d8 0x29)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000760f 4 1 (.sib 0 (some 5) 0 (.d8 0x29))).toInstrSpec (xor_r8_m8_effect_step 0x3000760f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x29)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f134 : InstrSpec 0x30007613 [0x88, 0x4C, 0x24, 0x52] (StorePre 0x30007613 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x52)) s (0x30007613 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007613 4 1 (.sib 4 none 0 (.d8 0x52)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007613 4 1 (.sib 4 none 0 (.d8 0x52))).toInstrSpec (mov_m8_r8_effect_step 0x30007613 1 (by decide) (.sib 4 none 0 (.d8 0x52)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f135 : InstrSpec 0x30007617 [0x0F, 0xB6, 0x8C, 0x24, 0xC2, 0x00, 0x00, 0x00] (LoadPre 0x30007617 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc2)) s (0x30007617 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007617 8 1 (.sib 4 none 0 (.d32 0xc2)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007617 8 1 (.sib 4 none 0 (.d32 0xc2))).toInstrSpec (movzx_r32_m8_effect_step 0x30007617 1 (.sib 4 none 0 (.d32 0xc2)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f136 : InstrSpec 0x3000761f [0x32, 0x4C, 0x28, 0x2A] (LoadPre 0x3000761f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2a)) s (0x3000761f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000761f 4 1 (.sib 0 (some 5) 0 (.d8 0x2a)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000761f 4 1 (.sib 0 (some 5) 0 (.d8 0x2a))).toInstrSpec (xor_r8_m8_effect_step 0x3000761f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x2a)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f137 : InstrSpec 0x30007623 [0x88, 0x4C, 0x24, 0x51] (StorePre 0x30007623 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x51)) s (0x30007623 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007623 4 1 (.sib 4 none 0 (.d8 0x51)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007623 4 1 (.sib 4 none 0 (.d8 0x51))).toInstrSpec (mov_m8_r8_effect_step 0x30007623 1 (by decide) (.sib 4 none 0 (.d8 0x51)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f138 : InstrSpec 0x30007627 [0x0F, 0xB6, 0x8C, 0x24, 0xC3, 0x00, 0x00, 0x00] (LoadPre 0x30007627 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc3)) s (0x30007627 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007627 8 1 (.sib 4 none 0 (.d32 0xc3)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007627 8 1 (.sib 4 none 0 (.d32 0xc3))).toInstrSpec (movzx_r32_m8_effect_step 0x30007627 1 (.sib 4 none 0 (.d32 0xc3)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f139 : InstrSpec 0x3000762f [0x32, 0x4C, 0x28, 0x2B] (LoadPre 0x3000762f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2b)) s (0x3000762f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000762f 4 1 (.sib 0 (some 5) 0 (.d8 0x2b)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000762f 4 1 (.sib 0 (some 5) 0 (.d8 0x2b))).toInstrSpec (xor_r8_m8_effect_step 0x3000762f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x2b)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 252) (RestInside.out (n := 252) f120 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 253) (ρ' := [(0, 91), (1, 252), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300075cf) f120 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 254) (RestInside.out (n := 254) f121 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 255) (ρ' := [(0, 91), (1, 254), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300075d3) f121 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 256) (RestInside.exec (n := 256) (ρ' := [(0, 91), (1, 254), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300075d7) f122 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 257) (RestInside.out (n := 257) f123 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 258) (ρ' := [(0, 91), (1, 257), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300075df) f123 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 259) (RestInside.out (n := 259) f124 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 260) (ρ' := [(0, 91), (1, 259), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300075e3) f124 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 261) (RestInside.exec (n := 261) (ρ' := [(0, 91), (1, 259), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300075e7) f125 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 262) (RestInside.out (n := 262) f126 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 263) (ρ' := [(0, 91), (1, 262), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300075ef) f126 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 264) (RestInside.out (n := 264) f127 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 265) (ρ' := [(0, 91), (1, 264), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300075f3) f127 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 266) (RestInside.exec (n := 266) (ρ' := [(0, 91), (1, 264), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300075f7) f128 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 267) (RestInside.out (n := 267) f129 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 268) (ρ' := [(0, 91), (1, 267), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300075ff) f129 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 269) (RestInside.out (n := 269) f130 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 270) (ρ' := [(0, 91), (1, 269), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007603) f130 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 271) (RestInside.exec (n := 271) (ρ' := [(0, 91), (1, 269), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007607) f131 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 272) (RestInside.out (n := 272) f132 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 273) (ρ' := [(0, 91), (1, 272), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000760f) f132 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 274) (RestInside.out (n := 274) f133 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 275) (ρ' := [(0, 91), (1, 274), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007613) f133 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 276) (RestInside.exec (n := 276) (ρ' := [(0, 91), (1, 274), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007617) f134 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 277) (RestInside.out (n := 277) f135 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 278) (ρ' := [(0, 91), (1, 277), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000761f) f135 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 279) (RestInside.out (n := 279) f136 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 280) (ρ' := [(0, 91), (1, 279), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007623) f136 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 281) (RestInside.exec (n := 281) (ρ' := [(0, 91), (1, 279), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007627) f137 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 282) (RestInside.out (n := 282) f138 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 283) (ρ' := [(0, 91), (1, 282), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000762f) f138 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 284) (RestInside.out (n := 284) f139 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 285) (ρ' := [(0, 91), (1, 284), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007633) f139 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l107315_7 code

theorem rest_l107315_5 [Bindings] (code : CodeMap) :
    Rest (n := 219) code lifted (codeRange 0x30007315 bytes_l107315) [(0, 91), (1, 217), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]
      213 0x3000755f bytes_l107315_5 b_l107315_5 := by
  have f100 : InstrSpec 0x3000755f [0x32, 0x4C, 0x28, 0x1E] (LoadPre 0x3000755f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1e)) s (0x3000755f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000755f 4 1 (.sib 0 (some 5) 0 (.d8 0x1e)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000755f 4 1 (.sib 0 (some 5) 0 (.d8 0x1e))).toInstrSpec (xor_r8_m8_effect_step 0x3000755f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x1e)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f101 : InstrSpec 0x30007563 [0x88, 0x4C, 0x24, 0x5D] (StorePre 0x30007563 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5d)) s (0x30007563 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007563 4 1 (.sib 4 none 0 (.d8 0x5d)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007563 4 1 (.sib 4 none 0 (.d8 0x5d))).toInstrSpec (mov_m8_r8_effect_step 0x30007563 1 (by decide) (.sib 4 none 0 (.d8 0x5d)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f102 : InstrSpec 0x30007567 [0x0F, 0xB6, 0x8C, 0x24, 0xB7, 0x00, 0x00, 0x00] (LoadPre 0x30007567 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb7)) s (0x30007567 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007567 8 1 (.sib 4 none 0 (.d32 0xb7)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007567 8 1 (.sib 4 none 0 (.d32 0xb7))).toInstrSpec (movzx_r32_m8_effect_step 0x30007567 1 (.sib 4 none 0 (.d32 0xb7)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f103 : InstrSpec 0x3000756f [0x32, 0x4C, 0x28, 0x1F] (LoadPre 0x3000756f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1f)) s (0x3000756f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000756f 4 1 (.sib 0 (some 5) 0 (.d8 0x1f)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000756f 4 1 (.sib 0 (some 5) 0 (.d8 0x1f))).toInstrSpec (xor_r8_m8_effect_step 0x3000756f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x1f)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f104 : InstrSpec 0x30007573 [0x88, 0x4C, 0x24, 0x5C] (StorePre 0x30007573 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s (0x30007573 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007573 4 1 (.sib 4 none 0 (.d8 0x5c)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007573 4 1 (.sib 4 none 0 (.d8 0x5c))).toInstrSpec (mov_m8_r8_effect_step 0x30007573 1 (by decide) (.sib 4 none 0 (.d8 0x5c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f105 : InstrSpec 0x30007577 [0x0F, 0xB6, 0x8C, 0x24, 0xB8, 0x00, 0x00, 0x00] (LoadPre 0x30007577 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb8)) s (0x30007577 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007577 8 1 (.sib 4 none 0 (.d32 0xb8)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007577 8 1 (.sib 4 none 0 (.d32 0xb8))).toInstrSpec (movzx_r32_m8_effect_step 0x30007577 1 (.sib 4 none 0 (.d32 0xb8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f106 : InstrSpec 0x3000757f [0x32, 0x4C, 0x28, 0x20] (LoadPre 0x3000757f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x20)) s (0x3000757f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000757f 4 1 (.sib 0 (some 5) 0 (.d8 0x20)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000757f 4 1 (.sib 0 (some 5) 0 (.d8 0x20))).toInstrSpec (xor_r8_m8_effect_step 0x3000757f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f107 : InstrSpec 0x30007583 [0x88, 0x4C, 0x24, 0x5B] (StorePre 0x30007583 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5b)) s (0x30007583 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007583 4 1 (.sib 4 none 0 (.d8 0x5b)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007583 4 1 (.sib 4 none 0 (.d8 0x5b))).toInstrSpec (mov_m8_r8_effect_step 0x30007583 1 (by decide) (.sib 4 none 0 (.d8 0x5b)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f108 : InstrSpec 0x30007587 [0x0F, 0xB6, 0x8C, 0x24, 0xB9, 0x00, 0x00, 0x00] (LoadPre 0x30007587 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb9)) s (0x30007587 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007587 8 1 (.sib 4 none 0 (.d32 0xb9)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007587 8 1 (.sib 4 none 0 (.d32 0xb9))).toInstrSpec (movzx_r32_m8_effect_step 0x30007587 1 (.sib 4 none 0 (.d32 0xb9)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f109 : InstrSpec 0x3000758f [0x32, 0x4C, 0x28, 0x21] (LoadPre 0x3000758f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x21)) s (0x3000758f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000758f 4 1 (.sib 0 (some 5) 0 (.d8 0x21)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000758f 4 1 (.sib 0 (some 5) 0 (.d8 0x21))).toInstrSpec (xor_r8_m8_effect_step 0x3000758f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x21)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f110 : InstrSpec 0x30007593 [0x88, 0x4C, 0x24, 0x5A] (StorePre 0x30007593 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5a)) s (0x30007593 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007593 4 1 (.sib 4 none 0 (.d8 0x5a)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007593 4 1 (.sib 4 none 0 (.d8 0x5a))).toInstrSpec (mov_m8_r8_effect_step 0x30007593 1 (by decide) (.sib 4 none 0 (.d8 0x5a)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f111 : InstrSpec 0x30007597 [0x0F, 0xB6, 0x8C, 0x24, 0xBA, 0x00, 0x00, 0x00] (LoadPre 0x30007597 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xba)) s (0x30007597 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007597 8 1 (.sib 4 none 0 (.d32 0xba)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007597 8 1 (.sib 4 none 0 (.d32 0xba))).toInstrSpec (movzx_r32_m8_effect_step 0x30007597 1 (.sib 4 none 0 (.d32 0xba)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f112 : InstrSpec 0x3000759f [0x32, 0x4C, 0x28, 0x22] (LoadPre 0x3000759f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x22)) s (0x3000759f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000759f 4 1 (.sib 0 (some 5) 0 (.d8 0x22)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000759f 4 1 (.sib 0 (some 5) 0 (.d8 0x22))).toInstrSpec (xor_r8_m8_effect_step 0x3000759f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x22)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f113 : InstrSpec 0x300075a3 [0x88, 0x4C, 0x24, 0x59] (StorePre 0x300075a3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x59)) s (0x300075a3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300075a3 4 1 (.sib 4 none 0 (.d8 0x59)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300075a3 4 1 (.sib 4 none 0 (.d8 0x59))).toInstrSpec (mov_m8_r8_effect_step 0x300075a3 1 (by decide) (.sib 4 none 0 (.d8 0x59)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f114 : InstrSpec 0x300075a7 [0x0F, 0xB6, 0x8C, 0x24, 0xBB, 0x00, 0x00, 0x00] (LoadPre 0x300075a7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xbb)) s (0x300075a7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300075a7 8 1 (.sib 4 none 0 (.d32 0xbb)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300075a7 8 1 (.sib 4 none 0 (.d32 0xbb))).toInstrSpec (movzx_r32_m8_effect_step 0x300075a7 1 (.sib 4 none 0 (.d32 0xbb)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f115 : InstrSpec 0x300075af [0x32, 0x4C, 0x28, 0x23] (LoadPre 0x300075af (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x23)) s (0x300075af + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300075af 4 1 (.sib 0 (some 5) 0 (.d8 0x23)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300075af 4 1 (.sib 0 (some 5) 0 (.d8 0x23))).toInstrSpec (xor_r8_m8_effect_step 0x300075af 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x23)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f116 : InstrSpec 0x300075b3 [0x88, 0x4C, 0x24, 0x58] (StorePre 0x300075b3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x58)) s (0x300075b3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300075b3 4 1 (.sib 4 none 0 (.d8 0x58)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300075b3 4 1 (.sib 4 none 0 (.d8 0x58))).toInstrSpec (mov_m8_r8_effect_step 0x300075b3 1 (by decide) (.sib 4 none 0 (.d8 0x58)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f117 : InstrSpec 0x300075b7 [0x0F, 0xB6, 0x8C, 0x24, 0xBC, 0x00, 0x00, 0x00] (LoadPre 0x300075b7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xbc)) s (0x300075b7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300075b7 8 1 (.sib 4 none 0 (.d32 0xbc)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300075b7 8 1 (.sib 4 none 0 (.d32 0xbc))).toInstrSpec (movzx_r32_m8_effect_step 0x300075b7 1 (.sib 4 none 0 (.d32 0xbc)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f118 : InstrSpec 0x300075bf [0x32, 0x4C, 0x28, 0x24] (LoadPre 0x300075bf (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x24)) s (0x300075bf + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300075bf 4 1 (.sib 0 (some 5) 0 (.d8 0x24)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300075bf 4 1 (.sib 0 (some 5) 0 (.d8 0x24))).toInstrSpec (xor_r8_m8_effect_step 0x300075bf 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x24)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f119 : InstrSpec 0x300075c3 [0x88, 0x4C, 0x24, 0x57] (StorePre 0x300075c3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x57)) s (0x300075c3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300075c3 4 1 (.sib 4 none 0 (.d8 0x57)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300075c3 4 1 (.sib 4 none 0 (.d8 0x57))).toInstrSpec (mov_m8_r8_effect_step 0x300075c3 1 (by decide) (.sib 4 none 0 (.d8 0x57)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 219) (RestInside.out (n := 219) f100 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 220) (ρ' := [(0, 91), (1, 219), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007563) f100 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 221) (RestInside.exec (n := 221) (ρ' := [(0, 91), (1, 219), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007567) f101 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 222) (RestInside.out (n := 222) f102 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 223) (ρ' := [(0, 91), (1, 222), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000756f) f102 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 224) (RestInside.out (n := 224) f103 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 225) (ρ' := [(0, 91), (1, 224), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007573) f103 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 226) (RestInside.exec (n := 226) (ρ' := [(0, 91), (1, 224), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007577) f104 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 227) (RestInside.out (n := 227) f105 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 228) (ρ' := [(0, 91), (1, 227), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000757f) f105 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 229) (RestInside.out (n := 229) f106 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 230) (ρ' := [(0, 91), (1, 229), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007583) f106 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 231) (RestInside.exec (n := 231) (ρ' := [(0, 91), (1, 229), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007587) f107 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 232) (RestInside.out (n := 232) f108 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 233) (ρ' := [(0, 91), (1, 232), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000758f) f108 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 234) (RestInside.out (n := 234) f109 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 235) (ρ' := [(0, 91), (1, 234), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007593) f109 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 236) (RestInside.exec (n := 236) (ρ' := [(0, 91), (1, 234), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007597) f110 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 237) (RestInside.out (n := 237) f111 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 238) (ρ' := [(0, 91), (1, 237), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000759f) f111 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 239) (RestInside.out (n := 239) f112 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 240) (ρ' := [(0, 91), (1, 239), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300075a3) f112 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 241) (RestInside.exec (n := 241) (ρ' := [(0, 91), (1, 239), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300075a7) f113 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 242) (RestInside.out (n := 242) f114 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 243) (ρ' := [(0, 91), (1, 242), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300075af) f114 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 244) (RestInside.out (n := 244) f115 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 245) (ρ' := [(0, 91), (1, 244), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300075b3) f115 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 246) (RestInside.exec (n := 246) (ρ' := [(0, 91), (1, 244), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300075b7) f116 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 247) (RestInside.out (n := 247) f117 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 248) (ρ' := [(0, 91), (1, 247), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300075bf) f117 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 249) (RestInside.out (n := 249) f118 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 250) (ρ' := [(0, 91), (1, 249), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300075c3) f118 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 251) (RestInside.exec (n := 251) (ρ' := [(0, 91), (1, 249), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300075c7) f119 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l107315_6 code

theorem rest_l107315_4 [Bindings] (code : CodeMap) :
    Rest (n := 186) code lifted (codeRange 0x30007315 bytes_l107315) [(0, 91), (1, 184), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]
      233 0x300074f3 bytes_l107315_4 b_l107315_4 := by
  have f80 : InstrSpec 0x300074f3 [0x88, 0x4C, 0x24, 0x64] (StorePre 0x300074f3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x64)) s (0x300074f3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300074f3 4 1 (.sib 4 none 0 (.d8 0x64)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300074f3 4 1 (.sib 4 none 0 (.d8 0x64))).toInstrSpec (mov_m8_r8_effect_step 0x300074f3 1 (by decide) (.sib 4 none 0 (.d8 0x64)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f81 : InstrSpec 0x300074f7 [0x0F, 0xB6, 0x8C, 0x24, 0xB0, 0x00, 0x00, 0x00] (LoadPre 0x300074f7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb0)) s (0x300074f7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300074f7 8 1 (.sib 4 none 0 (.d32 0xb0)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300074f7 8 1 (.sib 4 none 0 (.d32 0xb0))).toInstrSpec (movzx_r32_m8_effect_step 0x300074f7 1 (.sib 4 none 0 (.d32 0xb0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f82 : InstrSpec 0x300074ff [0x32, 0x4C, 0x28, 0x18] (LoadPre 0x300074ff (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x18)) s (0x300074ff + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300074ff 4 1 (.sib 0 (some 5) 0 (.d8 0x18)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300074ff 4 1 (.sib 0 (some 5) 0 (.d8 0x18))).toInstrSpec (xor_r8_m8_effect_step 0x300074ff 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f83 : InstrSpec 0x30007503 [0x88, 0x4C, 0x24, 0x63] (StorePre 0x30007503 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x63)) s (0x30007503 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007503 4 1 (.sib 4 none 0 (.d8 0x63)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007503 4 1 (.sib 4 none 0 (.d8 0x63))).toInstrSpec (mov_m8_r8_effect_step 0x30007503 1 (by decide) (.sib 4 none 0 (.d8 0x63)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f84 : InstrSpec 0x30007507 [0x0F, 0xB6, 0x8C, 0x24, 0xB1, 0x00, 0x00, 0x00] (LoadPre 0x30007507 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb1)) s (0x30007507 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007507 8 1 (.sib 4 none 0 (.d32 0xb1)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007507 8 1 (.sib 4 none 0 (.d32 0xb1))).toInstrSpec (movzx_r32_m8_effect_step 0x30007507 1 (.sib 4 none 0 (.d32 0xb1)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f85 : InstrSpec 0x3000750f [0x32, 0x4C, 0x28, 0x19] (LoadPre 0x3000750f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x19)) s (0x3000750f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000750f 4 1 (.sib 0 (some 5) 0 (.d8 0x19)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000750f 4 1 (.sib 0 (some 5) 0 (.d8 0x19))).toInstrSpec (xor_r8_m8_effect_step 0x3000750f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x19)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f86 : InstrSpec 0x30007513 [0x88, 0x4C, 0x24, 0x62] (StorePre 0x30007513 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x62)) s (0x30007513 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007513 4 1 (.sib 4 none 0 (.d8 0x62)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007513 4 1 (.sib 4 none 0 (.d8 0x62))).toInstrSpec (mov_m8_r8_effect_step 0x30007513 1 (by decide) (.sib 4 none 0 (.d8 0x62)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f87 : InstrSpec 0x30007517 [0x0F, 0xB6, 0x8C, 0x24, 0xB2, 0x00, 0x00, 0x00] (LoadPre 0x30007517 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb2)) s (0x30007517 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007517 8 1 (.sib 4 none 0 (.d32 0xb2)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007517 8 1 (.sib 4 none 0 (.d32 0xb2))).toInstrSpec (movzx_r32_m8_effect_step 0x30007517 1 (.sib 4 none 0 (.d32 0xb2)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f88 : InstrSpec 0x3000751f [0x32, 0x4C, 0x28, 0x1A] (LoadPre 0x3000751f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1a)) s (0x3000751f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000751f 4 1 (.sib 0 (some 5) 0 (.d8 0x1a)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000751f 4 1 (.sib 0 (some 5) 0 (.d8 0x1a))).toInstrSpec (xor_r8_m8_effect_step 0x3000751f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x1a)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f89 : InstrSpec 0x30007523 [0x88, 0x4C, 0x24, 0x61] (StorePre 0x30007523 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x61)) s (0x30007523 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007523 4 1 (.sib 4 none 0 (.d8 0x61)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007523 4 1 (.sib 4 none 0 (.d8 0x61))).toInstrSpec (mov_m8_r8_effect_step 0x30007523 1 (by decide) (.sib 4 none 0 (.d8 0x61)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f90 : InstrSpec 0x30007527 [0x0F, 0xB6, 0x8C, 0x24, 0xB3, 0x00, 0x00, 0x00] (LoadPre 0x30007527 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb3)) s (0x30007527 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007527 8 1 (.sib 4 none 0 (.d32 0xb3)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007527 8 1 (.sib 4 none 0 (.d32 0xb3))).toInstrSpec (movzx_r32_m8_effect_step 0x30007527 1 (.sib 4 none 0 (.d32 0xb3)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f91 : InstrSpec 0x3000752f [0x32, 0x4C, 0x28, 0x1B] (LoadPre 0x3000752f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1b)) s (0x3000752f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000752f 4 1 (.sib 0 (some 5) 0 (.d8 0x1b)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000752f 4 1 (.sib 0 (some 5) 0 (.d8 0x1b))).toInstrSpec (xor_r8_m8_effect_step 0x3000752f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x1b)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f92 : InstrSpec 0x30007533 [0x88, 0x4C, 0x24, 0x60] (StorePre 0x30007533 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x60)) s (0x30007533 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007533 4 1 (.sib 4 none 0 (.d8 0x60)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007533 4 1 (.sib 4 none 0 (.d8 0x60))).toInstrSpec (mov_m8_r8_effect_step 0x30007533 1 (by decide) (.sib 4 none 0 (.d8 0x60)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f93 : InstrSpec 0x30007537 [0x0F, 0xB6, 0x8C, 0x24, 0xB4, 0x00, 0x00, 0x00] (LoadPre 0x30007537 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb4)) s (0x30007537 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007537 8 1 (.sib 4 none 0 (.d32 0xb4)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007537 8 1 (.sib 4 none 0 (.d32 0xb4))).toInstrSpec (movzx_r32_m8_effect_step 0x30007537 1 (.sib 4 none 0 (.d32 0xb4)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f94 : InstrSpec 0x3000753f [0x32, 0x4C, 0x28, 0x1C] (LoadPre 0x3000753f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1c)) s (0x3000753f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000753f 4 1 (.sib 0 (some 5) 0 (.d8 0x1c)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000753f 4 1 (.sib 0 (some 5) 0 (.d8 0x1c))).toInstrSpec (xor_r8_m8_effect_step 0x3000753f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x1c)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f95 : InstrSpec 0x30007543 [0x88, 0x4C, 0x24, 0x5F] (StorePre 0x30007543 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5f)) s (0x30007543 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007543 4 1 (.sib 4 none 0 (.d8 0x5f)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007543 4 1 (.sib 4 none 0 (.d8 0x5f))).toInstrSpec (mov_m8_r8_effect_step 0x30007543 1 (by decide) (.sib 4 none 0 (.d8 0x5f)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f96 : InstrSpec 0x30007547 [0x0F, 0xB6, 0x8C, 0x24, 0xB5, 0x00, 0x00, 0x00] (LoadPre 0x30007547 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb5)) s (0x30007547 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007547 8 1 (.sib 4 none 0 (.d32 0xb5)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007547 8 1 (.sib 4 none 0 (.d32 0xb5))).toInstrSpec (movzx_r32_m8_effect_step 0x30007547 1 (.sib 4 none 0 (.d32 0xb5)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f97 : InstrSpec 0x3000754f [0x32, 0x4C, 0x28, 0x1D] (LoadPre 0x3000754f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1d)) s (0x3000754f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000754f 4 1 (.sib 0 (some 5) 0 (.d8 0x1d)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000754f 4 1 (.sib 0 (some 5) 0 (.d8 0x1d))).toInstrSpec (xor_r8_m8_effect_step 0x3000754f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x1d)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f98 : InstrSpec 0x30007553 [0x88, 0x4C, 0x24, 0x5E] (StorePre 0x30007553 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5e)) s (0x30007553 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007553 4 1 (.sib 4 none 0 (.d8 0x5e)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007553 4 1 (.sib 4 none 0 (.d8 0x5e))).toInstrSpec (mov_m8_r8_effect_step 0x30007553 1 (by decide) (.sib 4 none 0 (.d8 0x5e)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f99 : InstrSpec 0x30007557 [0x0F, 0xB6, 0x8C, 0x24, 0xB6, 0x00, 0x00, 0x00] (LoadPre 0x30007557 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb6)) s (0x30007557 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007557 8 1 (.sib 4 none 0 (.d32 0xb6)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007557 8 1 (.sib 4 none 0 (.d32 0xb6))).toInstrSpec (movzx_r32_m8_effect_step 0x30007557 1 (.sib 4 none 0 (.d32 0xb6)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 186) (RestInside.exec (n := 186) (ρ' := [(0, 91), (1, 184), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300074f7) f80 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 187) (RestInside.out (n := 187) f81 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 188) (ρ' := [(0, 91), (1, 187), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300074ff) f81 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 189) (RestInside.out (n := 189) f82 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 190) (ρ' := [(0, 91), (1, 189), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007503) f82 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 191) (RestInside.exec (n := 191) (ρ' := [(0, 91), (1, 189), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007507) f83 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 192) (RestInside.out (n := 192) f84 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 193) (ρ' := [(0, 91), (1, 192), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000750f) f84 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 194) (RestInside.out (n := 194) f85 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 195) (ρ' := [(0, 91), (1, 194), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007513) f85 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 196) (RestInside.exec (n := 196) (ρ' := [(0, 91), (1, 194), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007517) f86 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 197) (RestInside.out (n := 197) f87 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 198) (ρ' := [(0, 91), (1, 197), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000751f) f87 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 199) (RestInside.out (n := 199) f88 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 200) (ρ' := [(0, 91), (1, 199), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007523) f88 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 201) (RestInside.exec (n := 201) (ρ' := [(0, 91), (1, 199), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007527) f89 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 202) (RestInside.out (n := 202) f90 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 203) (ρ' := [(0, 91), (1, 202), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000752f) f90 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 204) (RestInside.out (n := 204) f91 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 205) (ρ' := [(0, 91), (1, 204), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007533) f91 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 206) (RestInside.exec (n := 206) (ρ' := [(0, 91), (1, 204), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007537) f92 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 207) (RestInside.out (n := 207) f93 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 208) (ρ' := [(0, 91), (1, 207), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000753f) f93 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 209) (RestInside.out (n := 209) f94 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 210) (ρ' := [(0, 91), (1, 209), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007543) f94 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 211) (RestInside.exec (n := 211) (ρ' := [(0, 91), (1, 209), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007547) f95 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 212) (RestInside.out (n := 212) f96 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 213) (ρ' := [(0, 91), (1, 212), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000754f) f96 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 214) (RestInside.out (n := 214) f97 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 215) (ρ' := [(0, 91), (1, 214), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007553) f97 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 216) (RestInside.exec (n := 216) (ρ' := [(0, 91), (1, 214), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007557) f98 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 217) (RestInside.out (n := 217) f99 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 218) (ρ' := [(0, 91), (1, 217), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000755f) f99 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l107315_5 code

theorem rest_l107315_3 [Bindings] (code : CodeMap) :
    Rest (n := 152) code lifted (codeRange 0x30007315 bytes_l107315) [(0, 91), (1, 149), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]
      253 0x30007487 bytes_l107315_3 b_l107315_3 := by
  have f60 : InstrSpec 0x30007487 [0x0F, 0xB6, 0x8C, 0x24, 0xA9, 0x00, 0x00, 0x00] (LoadPre 0x30007487 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa9)) s (0x30007487 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007487 8 1 (.sib 4 none 0 (.d32 0xa9)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007487 8 1 (.sib 4 none 0 (.d32 0xa9))).toInstrSpec (movzx_r32_m8_effect_step 0x30007487 1 (.sib 4 none 0 (.d32 0xa9)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f61 : InstrSpec 0x3000748f [0x32, 0x4C, 0x28, 0x11] (LoadPre 0x3000748f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x11)) s (0x3000748f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000748f 4 1 (.sib 0 (some 5) 0 (.d8 0x11)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000748f 4 1 (.sib 0 (some 5) 0 (.d8 0x11))).toInstrSpec (xor_r8_m8_effect_step 0x3000748f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x11)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f62 : InstrSpec 0x30007493 [0x88, 0x4C, 0x24, 0x6A] (StorePre 0x30007493 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6a)) s (0x30007493 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007493 4 1 (.sib 4 none 0 (.d8 0x6a)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007493 4 1 (.sib 4 none 0 (.d8 0x6a))).toInstrSpec (mov_m8_r8_effect_step 0x30007493 1 (by decide) (.sib 4 none 0 (.d8 0x6a)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f63 : InstrSpec 0x30007497 [0x0F, 0xB6, 0x8C, 0x24, 0xAA, 0x00, 0x00, 0x00] (LoadPre 0x30007497 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xaa)) s (0x30007497 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007497 8 1 (.sib 4 none 0 (.d32 0xaa)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007497 8 1 (.sib 4 none 0 (.d32 0xaa))).toInstrSpec (movzx_r32_m8_effect_step 0x30007497 1 (.sib 4 none 0 (.d32 0xaa)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f64 : InstrSpec 0x3000749f [0x32, 0x4C, 0x28, 0x12] (LoadPre 0x3000749f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x12)) s (0x3000749f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000749f 4 1 (.sib 0 (some 5) 0 (.d8 0x12)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000749f 4 1 (.sib 0 (some 5) 0 (.d8 0x12))).toInstrSpec (xor_r8_m8_effect_step 0x3000749f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x12)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f65 : InstrSpec 0x300074a3 [0x88, 0x4C, 0x24, 0x69] (StorePre 0x300074a3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x69)) s (0x300074a3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300074a3 4 1 (.sib 4 none 0 (.d8 0x69)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300074a3 4 1 (.sib 4 none 0 (.d8 0x69))).toInstrSpec (mov_m8_r8_effect_step 0x300074a3 1 (by decide) (.sib 4 none 0 (.d8 0x69)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f66 : InstrSpec 0x300074a7 [0x0F, 0xB6, 0x8C, 0x24, 0xAB, 0x00, 0x00, 0x00] (LoadPre 0x300074a7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xab)) s (0x300074a7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300074a7 8 1 (.sib 4 none 0 (.d32 0xab)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300074a7 8 1 (.sib 4 none 0 (.d32 0xab))).toInstrSpec (movzx_r32_m8_effect_step 0x300074a7 1 (.sib 4 none 0 (.d32 0xab)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f67 : InstrSpec 0x300074af [0x32, 0x4C, 0x28, 0x13] (LoadPre 0x300074af (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x13)) s (0x300074af + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300074af 4 1 (.sib 0 (some 5) 0 (.d8 0x13)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300074af 4 1 (.sib 0 (some 5) 0 (.d8 0x13))).toInstrSpec (xor_r8_m8_effect_step 0x300074af 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x13)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f68 : InstrSpec 0x300074b3 [0x88, 0x4C, 0x24, 0x68] (StorePre 0x300074b3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x68)) s (0x300074b3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300074b3 4 1 (.sib 4 none 0 (.d8 0x68)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300074b3 4 1 (.sib 4 none 0 (.d8 0x68))).toInstrSpec (mov_m8_r8_effect_step 0x300074b3 1 (by decide) (.sib 4 none 0 (.d8 0x68)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f69 : InstrSpec 0x300074b7 [0x0F, 0xB6, 0x8C, 0x24, 0xAC, 0x00, 0x00, 0x00] (LoadPre 0x300074b7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xac)) s (0x300074b7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300074b7 8 1 (.sib 4 none 0 (.d32 0xac)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300074b7 8 1 (.sib 4 none 0 (.d32 0xac))).toInstrSpec (movzx_r32_m8_effect_step 0x300074b7 1 (.sib 4 none 0 (.d32 0xac)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f70 : InstrSpec 0x300074bf [0x32, 0x4C, 0x28, 0x14] (LoadPre 0x300074bf (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x14)) s (0x300074bf + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300074bf 4 1 (.sib 0 (some 5) 0 (.d8 0x14)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300074bf 4 1 (.sib 0 (some 5) 0 (.d8 0x14))).toInstrSpec (xor_r8_m8_effect_step 0x300074bf 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x14)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f71 : InstrSpec 0x300074c3 [0x88, 0x4C, 0x24, 0x67] (StorePre 0x300074c3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x67)) s (0x300074c3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300074c3 4 1 (.sib 4 none 0 (.d8 0x67)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300074c3 4 1 (.sib 4 none 0 (.d8 0x67))).toInstrSpec (mov_m8_r8_effect_step 0x300074c3 1 (by decide) (.sib 4 none 0 (.d8 0x67)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f72 : InstrSpec 0x300074c7 [0x0F, 0xB6, 0x8C, 0x24, 0xAD, 0x00, 0x00, 0x00] (LoadPre 0x300074c7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xad)) s (0x300074c7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300074c7 8 1 (.sib 4 none 0 (.d32 0xad)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300074c7 8 1 (.sib 4 none 0 (.d32 0xad))).toInstrSpec (movzx_r32_m8_effect_step 0x300074c7 1 (.sib 4 none 0 (.d32 0xad)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f73 : InstrSpec 0x300074cf [0x32, 0x4C, 0x28, 0x15] (LoadPre 0x300074cf (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x15)) s (0x300074cf + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300074cf 4 1 (.sib 0 (some 5) 0 (.d8 0x15)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300074cf 4 1 (.sib 0 (some 5) 0 (.d8 0x15))).toInstrSpec (xor_r8_m8_effect_step 0x300074cf 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x15)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f74 : InstrSpec 0x300074d3 [0x88, 0x4C, 0x24, 0x66] (StorePre 0x300074d3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x66)) s (0x300074d3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300074d3 4 1 (.sib 4 none 0 (.d8 0x66)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300074d3 4 1 (.sib 4 none 0 (.d8 0x66))).toInstrSpec (mov_m8_r8_effect_step 0x300074d3 1 (by decide) (.sib 4 none 0 (.d8 0x66)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f75 : InstrSpec 0x300074d7 [0x0F, 0xB6, 0x8C, 0x24, 0xAE, 0x00, 0x00, 0x00] (LoadPre 0x300074d7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xae)) s (0x300074d7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300074d7 8 1 (.sib 4 none 0 (.d32 0xae)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300074d7 8 1 (.sib 4 none 0 (.d32 0xae))).toInstrSpec (movzx_r32_m8_effect_step 0x300074d7 1 (.sib 4 none 0 (.d32 0xae)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f76 : InstrSpec 0x300074df [0x32, 0x4C, 0x28, 0x16] (LoadPre 0x300074df (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x16)) s (0x300074df + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300074df 4 1 (.sib 0 (some 5) 0 (.d8 0x16)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300074df 4 1 (.sib 0 (some 5) 0 (.d8 0x16))).toInstrSpec (xor_r8_m8_effect_step 0x300074df 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x16)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f77 : InstrSpec 0x300074e3 [0x88, 0x4C, 0x24, 0x65] (StorePre 0x300074e3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x65)) s (0x300074e3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300074e3 4 1 (.sib 4 none 0 (.d8 0x65)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300074e3 4 1 (.sib 4 none 0 (.d8 0x65))).toInstrSpec (mov_m8_r8_effect_step 0x300074e3 1 (by decide) (.sib 4 none 0 (.d8 0x65)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f78 : InstrSpec 0x300074e7 [0x0F, 0xB6, 0x8C, 0x24, 0xAF, 0x00, 0x00, 0x00] (LoadPre 0x300074e7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xaf)) s (0x300074e7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300074e7 8 1 (.sib 4 none 0 (.d32 0xaf)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300074e7 8 1 (.sib 4 none 0 (.d32 0xaf))).toInstrSpec (movzx_r32_m8_effect_step 0x300074e7 1 (.sib 4 none 0 (.d32 0xaf)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f79 : InstrSpec 0x300074ef [0x32, 0x4C, 0x28, 0x17] (LoadPre 0x300074ef (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x17)) s (0x300074ef + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300074ef 4 1 (.sib 0 (some 5) 0 (.d8 0x17)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300074ef 4 1 (.sib 0 (some 5) 0 (.d8 0x17))).toInstrSpec (xor_r8_m8_effect_step 0x300074ef 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x17)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 152) (RestInside.out (n := 152) f60 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 153) (ρ' := [(0, 91), (1, 152), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000748f) f60 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 154) (RestInside.out (n := 154) f61 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 155) (ρ' := [(0, 91), (1, 154), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007493) f61 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 156) (RestInside.exec (n := 156) (ρ' := [(0, 91), (1, 154), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007497) f62 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 157) (RestInside.out (n := 157) f63 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 158) (ρ' := [(0, 91), (1, 157), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000749f) f63 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 159) (RestInside.out (n := 159) f64 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 160) (ρ' := [(0, 91), (1, 159), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300074a3) f64 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 161) (RestInside.exec (n := 161) (ρ' := [(0, 91), (1, 159), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300074a7) f65 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 162) (RestInside.out (n := 162) f66 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 163) (ρ' := [(0, 91), (1, 162), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300074af) f66 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 164) (RestInside.out (n := 164) f67 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 165) (ρ' := [(0, 91), (1, 164), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300074b3) f67 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 166) (RestInside.exec (n := 166) (ρ' := [(0, 91), (1, 164), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300074b7) f68 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 167) (RestInside.out (n := 167) f69 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 168) (ρ' := [(0, 91), (1, 167), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300074bf) f69 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 169) (RestInside.out (n := 169) f70 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 170) (ρ' := [(0, 91), (1, 169), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300074c3) f70 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 171) (RestInside.exec (n := 171) (ρ' := [(0, 91), (1, 169), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300074c7) f71 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 172) (RestInside.out (n := 172) f72 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 173) (ρ' := [(0, 91), (1, 172), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300074cf) f72 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 174) (RestInside.out (n := 174) f73 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 175) (ρ' := [(0, 91), (1, 174), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300074d3) f73 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 176) (RestInside.exec (n := 176) (ρ' := [(0, 91), (1, 174), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300074d7) f74 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 177) (RestInside.out (n := 177) f75 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 178) (ρ' := [(0, 91), (1, 177), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300074df) f75 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 179) (RestInside.out (n := 179) f76 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 180) (ρ' := [(0, 91), (1, 179), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300074e3) f76 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 181) (RestInside.exec (n := 181) (ρ' := [(0, 91), (1, 179), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300074e7) f77 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 182) (RestInside.out (n := 182) f78 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 183) (ρ' := [(0, 91), (1, 182), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300074ef) f78 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 184) (RestInside.out (n := 184) f79 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 185) (ρ' := [(0, 91), (1, 184), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300074f3) f79 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l107315_4 code

theorem rest_l107315_2 [Bindings] (code : CodeMap) :
    Rest (n := 120) code lifted (codeRange 0x30007315 bytes_l107315) [(0, 91), (1, 93), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]
      273 0x30007419 bytes_l107315_2 b_l107315_2 := by
  have f40 : InstrSpec 0x30007419 [0x44, 0x32, 0x74, 0x28, 0x09] (LoadPre 0x30007419 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x9)) s (0x30007419 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x30007419 5 14 (.sib 0 (some 5) 0 (.d8 0x9)))
      [.gpr 14, .gpr 0, .gpr 5] [] [.reg 14, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30007419 5 14 (.sib 0 (some 5) 0 (.d8 0x9))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30007419 0x44 (by decide) 6 (.sib 0 (some 5) 0 (.d8 0x9)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f41 : InstrSpec 0x3000741e [0x44, 0x88, 0x74, 0x24, 0x6E] (StorePre 0x3000741e 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6e)) s (0x3000741e + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x3000741e 5 14 (.sib 4 none 0 (.d8 0x6e)))
      [.gpr 14, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000741e 5 14 (.sib 4 none 0 (.d8 0x6e))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000741e 0x44 (by decide) 6 (.sib 4 none 0 (.d8 0x6e)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f42 : InstrSpec 0x30007423 [0x44, 0x32, 0x7C, 0x28, 0x0A] (LoadPre 0x30007423 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xa)) s (0x30007423 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x30007423 5 15 (.sib 0 (some 5) 0 (.d8 0xa)))
      [.gpr 15, .gpr 0, .gpr 5] [] [.reg 15, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30007423 5 15 (.sib 0 (some 5) 0 (.d8 0xa))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30007423 0x44 (by decide) 7 (.sib 0 (some 5) 0 (.d8 0xa)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f43 : InstrSpec 0x30007428 [0x44, 0x88, 0x7C, 0x24, 0x6D] (StorePre 0x30007428 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6d)) s (0x30007428 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30007428 5 15 (.sib 4 none 0 (.d8 0x6d)))
      [.gpr 15, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007428 5 15 (.sib 4 none 0 (.d8 0x6d))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30007428 0x44 (by decide) 7 (.sib 4 none 0 (.d8 0x6d)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f44 : InstrSpec 0x3000742d [0x44, 0x32, 0x64, 0x28, 0x0B] (LoadPre 0x3000742d (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xb)) s (0x3000742d + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x3000742d 5 12 (.sib 0 (some 5) 0 (.d8 0xb)))
      [.gpr 12, .gpr 0, .gpr 5] [] [.reg 12, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000742d 5 12 (.sib 0 (some 5) 0 (.d8 0xb))).toInstrSpec (xor_r8_m8_rex_effect_step 0x3000742d 0x44 (by decide) 4 (.sib 0 (some 5) 0 (.d8 0xb)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f45 : InstrSpec 0x30007432 [0x44, 0x88, 0x64, 0x24, 0x6C] (StorePre 0x30007432 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6c)) s (0x30007432 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30007432 5 12 (.sib 4 none 0 (.d8 0x6c)))
      [.gpr 12, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007432 5 12 (.sib 4 none 0 (.d8 0x6c))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30007432 0x44 (by decide) 4 (.sib 4 none 0 (.d8 0x6c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f46 : InstrSpec 0x30007437 [0x44, 0x32, 0x6C, 0x28, 0x0C] (LoadPre 0x30007437 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xc)) s (0x30007437 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x30007437 5 13 (.sib 0 (some 5) 0 (.d8 0xc)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.reg 13, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30007437 5 13 (.sib 0 (some 5) 0 (.d8 0xc))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30007437 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0xc)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f47 : InstrSpec 0x3000743c [0x44, 0x88, 0x6C, 0x24, 0x6B] (StorePre 0x3000743c 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6b)) s (0x3000743c + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x3000743c 5 13 (.sib 4 none 0 (.d8 0x6b)))
      [.gpr 13, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000743c 5 13 (.sib 4 none 0 (.d8 0x6b))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000743c 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x6b)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f48 : InstrSpec 0x30007441 [0x0F, 0xB6, 0x8C, 0x24, 0x88, 0x00, 0x00, 0x00] (LoadPre 0x30007441 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x30007441 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007441 8 1 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007441 8 1 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (movzx_r32_m8_effect_step 0x30007441 1 (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f49 : InstrSpec 0x30007449 [0x32, 0x4C, 0x28, 0x0D] (LoadPre 0x30007449 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xd)) s (0x30007449 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30007449 4 1 (.sib 0 (some 5) 0 (.d8 0xd)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30007449 4 1 (.sib 0 (some 5) 0 (.d8 0xd))).toInstrSpec (xor_r8_m8_effect_step 0x30007449 1 (by decide) (.sib 0 (some 5) 0 (.d8 0xd)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f50 : InstrSpec 0x3000744d [0x88, 0x8C, 0x24, 0x88, 0x00, 0x00, 0x00] (StorePre 0x3000744d 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x3000744d + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x3000744d 7 1 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000744d 7 1 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (mov_m8_r8_effect_step 0x3000744d 1 (by decide) (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f51 : InstrSpec 0x30007454 [0x0F, 0xB6, 0x8C, 0x24, 0x80, 0x00, 0x00, 0x00] (LoadPre 0x30007454 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x30007454 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007454 8 1 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007454 8 1 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (movzx_r32_m8_effect_step 0x30007454 1 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f52 : InstrSpec 0x3000745c [0x32, 0x4C, 0x28, 0x0E] (LoadPre 0x3000745c (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xe)) s (0x3000745c + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000745c 4 1 (.sib 0 (some 5) 0 (.d8 0xe)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000745c 4 1 (.sib 0 (some 5) 0 (.d8 0xe))).toInstrSpec (xor_r8_m8_effect_step 0x3000745c 1 (by decide) (.sib 0 (some 5) 0 (.d8 0xe)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f53 : InstrSpec 0x30007460 [0x88, 0x8C, 0x24, 0x80, 0x00, 0x00, 0x00] (StorePre 0x30007460 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x30007460 + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x30007460 7 1 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007460 7 1 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (mov_m8_r8_effect_step 0x30007460 1 (by decide) (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f54 : InstrSpec 0x30007467 [0x0F, 0xB6, 0x4C, 0x24, 0x78] (LoadPre 0x30007467 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x30007467 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30007467 5 1 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007467 5 1 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (movzx_r32_m8_effect_step 0x30007467 1 (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f55 : InstrSpec 0x3000746c [0x32, 0x4C, 0x28, 0x0F] (LoadPre 0x3000746c (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xf)) s (0x3000746c + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000746c 4 1 (.sib 0 (some 5) 0 (.d8 0xf)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000746c 4 1 (.sib 0 (some 5) 0 (.d8 0xf))).toInstrSpec (xor_r8_m8_effect_step 0x3000746c 1 (by decide) (.sib 0 (some 5) 0 (.d8 0xf)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f56 : InstrSpec 0x30007470 [0x88, 0x4C, 0x24, 0x78] (StorePre 0x30007470 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x30007470 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007470 4 1 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007470 4 1 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (mov_m8_r8_effect_step 0x30007470 1 (by decide) (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f57 : InstrSpec 0x30007474 [0x0F, 0xB6, 0x8C, 0x24, 0x90, 0x00, 0x00, 0x00] (LoadPre 0x30007474 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s (0x30007474 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007474 8 1 (.sib 4 none 0 (.d32 0x90)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007474 8 1 (.sib 4 none 0 (.d32 0x90))).toInstrSpec (movzx_r32_m8_effect_step 0x30007474 1 (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f58 : InstrSpec 0x3000747c [0x32, 0x4C, 0x28, 0x10] (LoadPre 0x3000747c (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x10)) s (0x3000747c + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000747c 4 1 (.sib 0 (some 5) 0 (.d8 0x10)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000747c 4 1 (.sib 0 (some 5) 0 (.d8 0x10))).toInstrSpec (xor_r8_m8_effect_step 0x3000747c 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f59 : InstrSpec 0x30007480 [0x88, 0x8C, 0x24, 0x90, 0x00, 0x00, 0x00] (StorePre 0x30007480 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s (0x30007480 + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x30007480 7 1 (.sib 4 none 0 (.d32 0x90)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007480 7 1 (.sib 4 none 0 (.d32 0x90))).toInstrSpec (mov_m8_r8_effect_step 0x30007480 1 (by decide) (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 120) (RestInside.out (n := 120) f40 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 121) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 75), (13, 77), (14, 120), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000741e) f40 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 122) (RestInside.exec (n := 122) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 75), (13, 77), (14, 120), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007423) f41 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 123) (RestInside.out (n := 123) f42 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 124) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 75), (13, 77), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007428) f42 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 125) (RestInside.exec (n := 125) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 75), (13, 77), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000742d) f43 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 126) (RestInside.out (n := 126) f44 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 127) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 77), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007432) f44 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 128) (RestInside.exec (n := 128) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 77), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007437) f45 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 129) (RestInside.out (n := 129) f46 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 130) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000743c) f46 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 131) (RestInside.exec (n := 131) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007441) f47 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 132) (RestInside.out (n := 132) f48 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 133) (ρ' := [(0, 91), (1, 132), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007449) f48 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 134) (RestInside.out (n := 134) f49 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 135) (ρ' := [(0, 91), (1, 134), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000744d) f49 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 136) (RestInside.exec (n := 136) (ρ' := [(0, 91), (1, 134), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007454) f50 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 137) (RestInside.out (n := 137) f51 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 138) (ρ' := [(0, 91), (1, 137), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000745c) f51 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 139) (RestInside.out (n := 139) f52 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 140) (ρ' := [(0, 91), (1, 139), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007460) f52 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 141) (RestInside.exec (n := 141) (ρ' := [(0, 91), (1, 139), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007467) f53 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 142) (RestInside.out (n := 142) f54 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 143) (ρ' := [(0, 91), (1, 142), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000746c) f54 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 144) (RestInside.out (n := 144) f55 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 145) (ρ' := [(0, 91), (1, 144), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007470) f55 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 146) (RestInside.exec (n := 146) (ρ' := [(0, 91), (1, 144), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007474) f56 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 147) (RestInside.out (n := 147) f57 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 148) (ρ' := [(0, 91), (1, 147), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000747c) f57 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 149) (RestInside.out (n := 149) f58 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 150) (ρ' := [(0, 91), (1, 149), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007480) f58 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 151) (RestInside.exec (n := 151) (ρ' := [(0, 91), (1, 149), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007487) f59 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l107315_3 code

theorem rest_l107315_1 [Bindings] (code : CodeMap) :
    Rest (n := 90) code lifted (codeRange 0x30007315 bytes_l107315) [(0, 88), (1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]
      293 0x300073b7 bytes_l107315_1 b_l107315_1 := by
  have f20 : InstrSpec 0x300073b7 [0x88, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00] (StorePre 0x300073b7 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s (0x300073b7 + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x300073b7 7 0 (.sib 4 none 0 (.d32 0x90)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300073b7 7 0 (.sib 4 none 0 (.d32 0x90))).toInstrSpec (mov_m8_r8_effect_step 0x300073b7 0 (by decide) (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f21 : InstrSpec 0x300073be [0x48, 0x8B, 0x84, 0x24, 0xF0, 0x00, 0x00, 0x00] (LoadPre 0x300073be (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xf0)) s (0x300073be + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x300073be 0 (.sib 4 none 0 (.d32 0xf0)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x300073be 0 (.sib 4 none 0 (.d32 0xf0))).toInstrSpec (mov_r64_m64_effect_step 0x300073be 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0xf0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f22 : InstrSpec 0x300073c6 [0x32, 0x0C, 0x28] (LoadPre 0x300073c6 (fun s => AddrMode.addr (.sib 0 (some 5) 0 .none) s (0x300073c6 + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x300073c6 3 1 (.sib 0 (some 5) 0 .none))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300073c6 3 1 (.sib 0 (some 5) 0 .none)).toInstrSpec (xor_r8_m8_effect_step 0x300073c6 1 (by decide) (.sib 0 (some 5) 0 .none) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f23 : InstrSpec 0x300073c9 [0x88, 0x4C, 0x24, 0x77] (StorePre 0x300073c9 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x77)) s (0x300073c9 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300073c9 4 1 (.sib 4 none 0 (.d8 0x77)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300073c9 4 1 (.sib 4 none 0 (.d8 0x77))).toInstrSpec (mov_m8_r8_effect_step 0x300073c9 1 (by decide) (.sib 4 none 0 (.d8 0x77)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f24 : InstrSpec 0x300073cd [0x32, 0x54, 0x28, 0x01] (LoadPre 0x300073cd (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1)) s (0x300073cd + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300073cd 4 2 (.sib 0 (some 5) 0 (.d8 0x1)))
      [.gpr 2, .gpr 0, .gpr 5] [] [.reg 2, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300073cd 4 2 (.sib 0 (some 5) 0 (.d8 0x1))).toInstrSpec (xor_r8_m8_effect_step 0x300073cd 2 (by decide) (.sib 0 (some 5) 0 (.d8 0x1)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f25 : InstrSpec 0x300073d1 [0x88, 0x54, 0x24, 0x76] (StorePre 0x300073d1 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x76)) s (0x300073d1 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300073d1 4 2 (.sib 4 none 0 (.d8 0x76)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300073d1 4 2 (.sib 4 none 0 (.d8 0x76))).toInstrSpec (mov_m8_r8_effect_step 0x300073d1 2 (by decide) (.sib 4 none 0 (.d8 0x76)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f26 : InstrSpec 0x300073d5 [0x40, 0x32, 0x74, 0x28, 0x02] (LoadPre 0x300073d5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2)) s (0x300073d5 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x300073d5 5 6 (.sib 0 (some 5) 0 (.d8 0x2)))
      [.gpr 6, .gpr 0, .gpr 5] [] [.reg 6, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300073d5 5 6 (.sib 0 (some 5) 0 (.d8 0x2))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300073d5 0x40 (by decide) 6 (.sib 0 (some 5) 0 (.d8 0x2)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f27 : InstrSpec 0x300073da [0x40, 0x88, 0x74, 0x24, 0x75] (StorePre 0x300073da 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x75)) s (0x300073da + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300073da 5 6 (.sib 4 none 0 (.d8 0x75)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300073da 5 6 (.sib 4 none 0 (.d8 0x75))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300073da 0x40 (by decide) 6 (.sib 4 none 0 (.d8 0x75)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f28 : InstrSpec 0x300073df [0x40, 0x32, 0x7C, 0x28, 0x03] (LoadPre 0x300073df (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3)) s (0x300073df + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x300073df 5 7 (.sib 0 (some 5) 0 (.d8 0x3)))
      [.gpr 7, .gpr 0, .gpr 5] [] [.reg 7, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300073df 5 7 (.sib 0 (some 5) 0 (.d8 0x3))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300073df 0x40 (by decide) 7 (.sib 0 (some 5) 0 (.d8 0x3)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f29 : InstrSpec 0x300073e4 [0x40, 0x88, 0x7C, 0x24, 0x74] (StorePre 0x300073e4 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x74)) s (0x300073e4 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300073e4 5 7 (.sib 4 none 0 (.d8 0x74)))
      [.gpr 7, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300073e4 5 7 (.sib 4 none 0 (.d8 0x74))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300073e4 0x40 (by decide) 7 (.sib 4 none 0 (.d8 0x74)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f30 : InstrSpec 0x300073e9 [0x44, 0x32, 0x44, 0x28, 0x04] (LoadPre 0x300073e9 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x4)) s (0x300073e9 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x300073e9 5 8 (.sib 0 (some 5) 0 (.d8 0x4)))
      [.gpr 8, .gpr 0, .gpr 5] [] [.reg 8, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300073e9 5 8 (.sib 0 (some 5) 0 (.d8 0x4))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300073e9 0x44 (by decide) 0 (.sib 0 (some 5) 0 (.d8 0x4)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f31 : InstrSpec 0x300073ee [0x44, 0x88, 0x44, 0x24, 0x73] (StorePre 0x300073ee 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x73)) s (0x300073ee + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300073ee 5 8 (.sib 4 none 0 (.d8 0x73)))
      [.gpr 8, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300073ee 5 8 (.sib 4 none 0 (.d8 0x73))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300073ee 0x44 (by decide) 0 (.sib 4 none 0 (.d8 0x73)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f32 : InstrSpec 0x300073f3 [0x44, 0x32, 0x4C, 0x28, 0x05] (LoadPre 0x300073f3 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x5)) s (0x300073f3 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x300073f3 5 9 (.sib 0 (some 5) 0 (.d8 0x5)))
      [.gpr 9, .gpr 0, .gpr 5] [] [.reg 9, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300073f3 5 9 (.sib 0 (some 5) 0 (.d8 0x5))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300073f3 0x44 (by decide) 1 (.sib 0 (some 5) 0 (.d8 0x5)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f33 : InstrSpec 0x300073f8 [0x44, 0x88, 0x4C, 0x24, 0x72] (StorePre 0x300073f8 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x72)) s (0x300073f8 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300073f8 5 9 (.sib 4 none 0 (.d8 0x72)))
      [.gpr 9, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300073f8 5 9 (.sib 4 none 0 (.d8 0x72))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300073f8 0x44 (by decide) 1 (.sib 4 none 0 (.d8 0x72)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f34 : InstrSpec 0x300073fd [0x44, 0x32, 0x54, 0x28, 0x06] (LoadPre 0x300073fd (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x6)) s (0x300073fd + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x300073fd 5 10 (.sib 0 (some 5) 0 (.d8 0x6)))
      [.gpr 10, .gpr 0, .gpr 5] [] [.reg 10, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300073fd 5 10 (.sib 0 (some 5) 0 (.d8 0x6))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300073fd 0x44 (by decide) 2 (.sib 0 (some 5) 0 (.d8 0x6)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f35 : InstrSpec 0x30007402 [0x44, 0x88, 0x54, 0x24, 0x71] (StorePre 0x30007402 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x71)) s (0x30007402 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30007402 5 10 (.sib 4 none 0 (.d8 0x71)))
      [.gpr 10, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007402 5 10 (.sib 4 none 0 (.d8 0x71))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30007402 0x44 (by decide) 2 (.sib 4 none 0 (.d8 0x71)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f36 : InstrSpec 0x30007407 [0x44, 0x32, 0x5C, 0x28, 0x07] (LoadPre 0x30007407 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x7)) s (0x30007407 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x30007407 5 11 (.sib 0 (some 5) 0 (.d8 0x7)))
      [.gpr 11, .gpr 0, .gpr 5] [] [.reg 11, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30007407 5 11 (.sib 0 (some 5) 0 (.d8 0x7))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30007407 0x44 (by decide) 3 (.sib 0 (some 5) 0 (.d8 0x7)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f37 : InstrSpec 0x3000740c [0x44, 0x88, 0x5C, 0x24, 0x70] (StorePre 0x3000740c 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s (0x3000740c + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x3000740c 5 11 (.sib 4 none 0 (.d8 0x70)))
      [.gpr 11, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000740c 5 11 (.sib 4 none 0 (.d8 0x70))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000740c 0x44 (by decide) 3 (.sib 4 none 0 (.d8 0x70)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f38 : InstrSpec 0x30007411 [0x32, 0x5C, 0x28, 0x08] (LoadPre 0x30007411 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x8)) s (0x30007411 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30007411 4 3 (.sib 0 (some 5) 0 (.d8 0x8)))
      [.gpr 3, .gpr 0, .gpr 5] [] [.reg 3, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30007411 4 3 (.sib 0 (some 5) 0 (.d8 0x8))).toInstrSpec (xor_r8_m8_effect_step 0x30007411 3 (by decide) (.sib 0 (some 5) 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f39 : InstrSpec 0x30007415 [0x88, 0x5C, 0x24, 0x6F] (StorePre 0x30007415 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6f)) s (0x30007415 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30007415 4 3 (.sib 4 none 0 (.d8 0x6f)))
      [.gpr 3, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30007415 4 3 (.sib 4 none 0 (.d8 0x6f))).toInstrSpec (mov_m8_r8_effect_step 0x30007415 3 (by decide) (.sib 4 none 0 (.d8 0x6f)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 90) (RestInside.exec (n := 90) (ρ' := [(0, 88), (1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300073be) f20 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 91) (RestInside.out (n := 91) f21 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 92) (ρ' := [(0, 91), (1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300073c6) f21 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 93) (RestInside.out (n := 93) f22 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 94) (ρ' := [(0, 91), (1, 93), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300073c9) f22 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 95) (RestInside.exec (n := 95) (ρ' := [(0, 91), (1, 93), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300073cd) f23 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 96) (RestInside.out (n := 96) f24 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 97) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300073d1) f24 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 98) (RestInside.exec (n := 98) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300073d5) f25 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 99) (RestInside.out (n := 99) f26 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 100) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300073da) f26 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 101) (RestInside.exec (n := 101) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300073df) f27 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 102) (RestInside.out (n := 102) f28 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 103) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 102), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300073e4) f28 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 104) (RestInside.exec (n := 104) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 102), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300073e9) f29 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 105) (RestInside.out (n := 105) f30 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 106) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300073ee) f30 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 107) (RestInside.exec (n := 107) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300073f3) f31 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 108) (RestInside.out (n := 108) f32 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 109) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300073f8) f32 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 110) (RestInside.exec (n := 110) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300073fd) f33 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 111) (RestInside.out (n := 111) f34 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 112) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007402) f34 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 113) (RestInside.exec (n := 113) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007407) f35 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 114) (RestInside.out (n := 114) f36 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 115) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000740c) f36 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 116) (RestInside.exec (n := 116) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007411) f37 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 117) (RestInside.out (n := 117) f38 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 118) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007415) f38 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 119) (RestInside.exec (n := 119) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007419) f39 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l107315_2 code

theorem rest_l107315 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30007315 bytes_l107315) (entryMap (live .l107315))
      313 0x30007315 bytes_l107315 b_l107315 := by
  have f0 : InstrSpec 0x30007315 [0x0F, 0xB6, 0x8C, 0x24, 0x98, 0x00, 0x00, 0x00] (LoadPre 0x30007315 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x98)) s (0x30007315 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007315 8 1 (.sib 4 none 0 (.d32 0x98)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30007315 8 1 (.sib 4 none 0 (.d32 0x98))).toInstrSpec (movzx_r32_m8_effect_step 0x30007315 1 (.sib 4 none 0 (.d32 0x98)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x3000731d [0x0F, 0xB6, 0x94, 0x24, 0x99, 0x00, 0x00, 0x00] (LoadPre 0x3000731d (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x99)) s (0x3000731d + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x3000731d 8 2 (.sib 4 none 0 (.d32 0x99)))
      [.gpr 4] [] [.reg 2, .rip] :=
    (movzxR32M8Effect_footprint 0x3000731d 8 2 (.sib 4 none 0 (.d32 0x99))).toInstrSpec (movzx_r32_m8_effect_step 0x3000731d 2 (.sib 4 none 0 (.d32 0x99)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f2 : InstrSpec 0x30007325 [0x0F, 0xB6, 0xB4, 0x24, 0x9A, 0x00, 0x00, 0x00] (LoadPre 0x30007325 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x9a)) s (0x30007325 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007325 8 6 (.sib 4 none 0 (.d32 0x9a)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x30007325 8 6 (.sib 4 none 0 (.d32 0x9a))).toInstrSpec (movzx_r32_m8_effect_step 0x30007325 6 (.sib 4 none 0 (.d32 0x9a)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x3000732d [0x0F, 0xB6, 0xBC, 0x24, 0x9B, 0x00, 0x00, 0x00] (LoadPre 0x3000732d (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x9b)) s (0x3000732d + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x3000732d 8 7 (.sib 4 none 0 (.d32 0x9b)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (movzxR32M8Effect_footprint 0x3000732d 8 7 (.sib 4 none 0 (.d32 0x9b))).toInstrSpec (movzx_r32_m8_effect_step 0x3000732d 7 (.sib 4 none 0 (.d32 0x9b)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f4 : InstrSpec 0x30007335 [0x44, 0x0F, 0xB6, 0x84, 0x24, 0x9C, 0x00, 0x00, 0x00] (LoadPre 0x30007335 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x9c)) s (0x30007335 + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x30007335 9 8 (.sib 4 none 0 (.d32 0x9c)))
      [.gpr 4] [] [.reg 8, .rip] :=
    (movzxR32M8Effect_footprint 0x30007335 9 8 (.sib 4 none 0 (.d32 0x9c))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007335 0x44 (by decide) 0 (.sib 4 none 0 (.d32 0x9c)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x3000733e [0x44, 0x0F, 0xB6, 0x8C, 0x24, 0x9D, 0x00, 0x00, 0x00] (LoadPre 0x3000733e (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x9d)) s (0x3000733e + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x3000733e 9 9 (.sib 4 none 0 (.d32 0x9d)))
      [.gpr 4] [] [.reg 9, .rip] :=
    (movzxR32M8Effect_footprint 0x3000733e 9 9 (.sib 4 none 0 (.d32 0x9d))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000733e 0x44 (by decide) 1 (.sib 4 none 0 (.d32 0x9d)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f6 : InstrSpec 0x30007347 [0x44, 0x0F, 0xB6, 0x94, 0x24, 0x9E, 0x00, 0x00, 0x00] (LoadPre 0x30007347 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x9e)) s (0x30007347 + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x30007347 9 10 (.sib 4 none 0 (.d32 0x9e)))
      [.gpr 4] [] [.reg 10, .rip] :=
    (movzxR32M8Effect_footprint 0x30007347 9 10 (.sib 4 none 0 (.d32 0x9e))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007347 0x44 (by decide) 2 (.sib 4 none 0 (.d32 0x9e)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f7 : InstrSpec 0x30007350 [0x44, 0x0F, 0xB6, 0x9C, 0x24, 0x9F, 0x00, 0x00, 0x00] (LoadPre 0x30007350 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x9f)) s (0x30007350 + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x30007350 9 11 (.sib 4 none 0 (.d32 0x9f)))
      [.gpr 4] [] [.reg 11, .rip] :=
    (movzxR32M8Effect_footprint 0x30007350 9 11 (.sib 4 none 0 (.d32 0x9f))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007350 0x44 (by decide) 3 (.sib 4 none 0 (.d32 0x9f)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f8 : InstrSpec 0x30007359 [0x0F, 0xB6, 0x9C, 0x24, 0xA0, 0x00, 0x00, 0x00] (LoadPre 0x30007359 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa0)) s (0x30007359 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007359 8 3 (.sib 4 none 0 (.d32 0xa0)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (movzxR32M8Effect_footprint 0x30007359 8 3 (.sib 4 none 0 (.d32 0xa0))).toInstrSpec (movzx_r32_m8_effect_step 0x30007359 3 (.sib 4 none 0 (.d32 0xa0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f9 : InstrSpec 0x30007361 [0x44, 0x0F, 0xB6, 0xB4, 0x24, 0xA1, 0x00, 0x00, 0x00] (LoadPre 0x30007361 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa1)) s (0x30007361 + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x30007361 9 14 (.sib 4 none 0 (.d32 0xa1)))
      [.gpr 4] [] [.reg 14, .rip] :=
    (movzxR32M8Effect_footprint 0x30007361 9 14 (.sib 4 none 0 (.d32 0xa1))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007361 0x44 (by decide) 6 (.sib 4 none 0 (.d32 0xa1)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f10 : InstrSpec 0x3000736a [0x44, 0x0F, 0xB6, 0xBC, 0x24, 0xA2, 0x00, 0x00, 0x00] (LoadPre 0x3000736a (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa2)) s (0x3000736a + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x3000736a 9 15 (.sib 4 none 0 (.d32 0xa2)))
      [.gpr 4] [] [.reg 15, .rip] :=
    (movzxR32M8Effect_footprint 0x3000736a 9 15 (.sib 4 none 0 (.d32 0xa2))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000736a 0x44 (by decide) 7 (.sib 4 none 0 (.d32 0xa2)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f11 : InstrSpec 0x30007373 [0x44, 0x0F, 0xB6, 0xA4, 0x24, 0xA3, 0x00, 0x00, 0x00] (LoadPre 0x30007373 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa3)) s (0x30007373 + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x30007373 9 12 (.sib 4 none 0 (.d32 0xa3)))
      [.gpr 4] [] [.reg 12, .rip] :=
    (movzxR32M8Effect_footprint 0x30007373 9 12 (.sib 4 none 0 (.d32 0xa3))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30007373 0x44 (by decide) 4 (.sib 4 none 0 (.d32 0xa3)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f12 : InstrSpec 0x3000737c [0x44, 0x0F, 0xB6, 0xAC, 0x24, 0xA4, 0x00, 0x00, 0x00] (LoadPre 0x3000737c (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa4)) s (0x3000737c + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x3000737c 9 13 (.sib 4 none 0 (.d32 0xa4)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x3000737c 9 13 (.sib 4 none 0 (.d32 0xa4))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000737c 0x44 (by decide) 5 (.sib 4 none 0 (.d32 0xa4)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f13 : InstrSpec 0x30007385 [0x0F, 0xB6, 0x84, 0x24, 0xA5, 0x00, 0x00, 0x00] (LoadPre 0x30007385 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa5)) s (0x30007385 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007385 8 0 (.sib 4 none 0 (.d32 0xa5)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movzxR32M8Effect_footprint 0x30007385 8 0 (.sib 4 none 0 (.d32 0xa5))).toInstrSpec (movzx_r32_m8_effect_step 0x30007385 0 (.sib 4 none 0 (.d32 0xa5)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f14 : InstrSpec 0x3000738d [0x88, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00] (StorePre 0x3000738d 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x3000738d + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x3000738d 7 0 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000738d 7 0 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (mov_m8_r8_effect_step 0x3000738d 0 (by decide) (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f15 : InstrSpec 0x30007394 [0x0F, 0xB6, 0x84, 0x24, 0xA6, 0x00, 0x00, 0x00] (LoadPre 0x30007394 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa6)) s (0x30007394 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30007394 8 0 (.sib 4 none 0 (.d32 0xa6)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movzxR32M8Effect_footprint 0x30007394 8 0 (.sib 4 none 0 (.d32 0xa6))).toInstrSpec (movzx_r32_m8_effect_step 0x30007394 0 (.sib 4 none 0 (.d32 0xa6)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f16 : InstrSpec 0x3000739c [0x88, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00] (StorePre 0x3000739c 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x3000739c + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x3000739c 7 0 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000739c 7 0 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (mov_m8_r8_effect_step 0x3000739c 0 (by decide) (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f17 : InstrSpec 0x300073a3 [0x0F, 0xB6, 0x84, 0x24, 0xA7, 0x00, 0x00, 0x00] (LoadPre 0x300073a3 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa7)) s (0x300073a3 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300073a3 8 0 (.sib 4 none 0 (.d32 0xa7)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movzxR32M8Effect_footprint 0x300073a3 8 0 (.sib 4 none 0 (.d32 0xa7))).toInstrSpec (movzx_r32_m8_effect_step 0x300073a3 0 (.sib 4 none 0 (.d32 0xa7)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f18 : InstrSpec 0x300073ab [0x88, 0x44, 0x24, 0x78] (StorePre 0x300073ab 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x300073ab + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300073ab 4 0 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300073ab 4 0 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (mov_m8_r8_effect_step 0x300073ab 0 (by decide) (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f19 : InstrSpec 0x300073af [0x0F, 0xB6, 0x84, 0x24, 0xA8, 0x00, 0x00, 0x00] (LoadPre 0x300073af (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa8)) s (0x300073af + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300073af 8 0 (.sib 4 none 0 (.d32 0xa8)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movzxR32M8Effect_footprint 0x300073af 8 0 (.sib 4 none 0 (.d32 0xa8))).toInstrSpec (movzx_r32_m8_effect_step 0x300073af 0 (.sib 4 none 0 (.d32 0xa8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(1, 53), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000731d) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(1, 53), (2, 55), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007325) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(1, 53), (2, 55), (4, 4), (5, 5), (6, 57), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000732d) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(1, 53), (2, 55), (4, 4), (5, 5), (6, 57), (7, 59), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007335) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(1, 53), (2, 55), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000733e) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(1, 53), (2, 55), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007347) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f6 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(1, 53), (2, 55), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007350) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f7 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 68) (ρ' := [(1, 53), (2, 55), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007359) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 69) (RestInside.out (n := 69) f8 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 70) (ρ' := [(1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007361) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f9 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (14, 71), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000736a) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f10 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007373) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f11 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000737c) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f12 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007385) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f13 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 79), (1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000738d) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.exec (n := 81) (ρ' := [(0, 79), (1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007394) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 82) (RestInside.out (n := 82) f15 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 83) (ρ' := [(0, 82), (1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000739c) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 84) (RestInside.exec (n := 84) (ρ' := [(0, 82), (1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300073a3) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 85) (RestInside.out (n := 85) f17 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 86) (ρ' := [(0, 85), (1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300073ab) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 87) (RestInside.exec (n := 87) (ρ' := [(0, 85), (1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300073af) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 88) (RestInside.out (n := 88) f19 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 89) (ρ' := [(0, 88), (1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300073b7) f19 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l107315_1 code

theorem block_l107315 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l107315 :=
  Rest.liftedBlock (rest_l107315 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l107315 x hx)

theorem rest_l107a08_2 [Bindings] (code : CodeMap) :
    Rest (n := 108) code lifted (codeRange 0x30007a08 bytes_l107a08) [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]
      4 0x30007afb bytes_l107a08_2 b_l107a08_2 := by
  have f40 : InstrSpec 0x30007afb [0xBE, 0x08, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30007afb) (movR32Imm32Effect 0x30007afb 5 6 0x8)
      [] [] [.reg 6, .rip] :=
    (movR32Imm32Effect_footprint 0x30007afb 5 6 0x8).toInstrSpec (mov_r32_imm32_effect_step 0x30007afb 0xbe (by decide) 0x8) pre_rip
  have f41 : InstrSpec 0x30007b00 [0x48, 0x8D, 0x7C, 0x24, 0x08] (fun s => s.RIP = 0x30007b00) (leaR64Effect 0x30007b00 7 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (leaR64Effect_footprint 0x30007b00 7 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (lea_r64_effect_step 0x30007b00 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) pre_rip
  have f42 : InstrSpec 0x30007b05 [0x48, 0x8D, 0x94, 0x24, 0x00, 0x01, 0x00, 0x00] (fun s => s.RIP = 0x30007b05) (leaR64Effect 0x30007b05 2 (.sib 4 none 0 (.d32 0x100)))
      [.gpr 4] [] [.reg 2, .rip] :=
    (leaR64Effect_footprint 0x30007b05 2 (.sib 4 none 0 (.d32 0x100))).toInstrSpec (lea_r64_effect_step 0x30007b05 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x100)) (by decide) (by decide) (by decide)) pre_rip
  have f43 : InstrSpec 0x30007b0d [0xE8, 0x7E, 0x2B, 0x00, 0x00] (PushPre 0x30007b0d 5) (callEffect (fun _ => 0x3000a690) 0x30007b12)
      [.gpr 4] [] [.reg 4, .rip] :=
    (callEffect_footprint 0x30007b0d 0x3000a690 0x30007b12).toInstrSpec (call_rel32_effect_step 0x30007b0d 0x2b7e (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 108) (RestInside.out (n := 108) f40 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 109) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 108), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b00) f40 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 110) (RestInside.out (n := 110) f41 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 111) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 108), (7, 110), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b05) f41 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 112) (RestInside.out (n := 112) f42 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 113) (ρ' := [(0, 93), (1, 57), (2, 112), (3, 3), (4, 4), (5, 5), (6, 108), (7, 110), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b0d) f42 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 114) (RestInside.out (n := 114) f43 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 115) (ρ' := [(0, 93), (1, 57), (2, 112), (3, 3), (4, 114), (5, 5), (6, 108), (7, 110), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000a690) f43 (fun _ _ => rfl) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 116) (by decide) (by decide) rfl rfl

theorem rest_l107a08_1 [Bindings] (code : CodeMap) :
    Rest (n := 84) code lifted (codeRange 0x30007a08 bytes_l107a08) [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]
      24 0x30007a73 bytes_l107a08_1 b_l107a08_1 := by
  have f20 : InstrSpec 0x30007a73 [0x89, 0x94, 0x24, 0x24, 0x01, 0x00, 0x00] (StorePre 0x30007a73 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x124)) s (0x30007a73 + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30007a73 2 (.sib 4 none 0 (.d32 0x124)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30007a73 2 (.sib 4 none 0 (.d32 0x124))).toInstrSpec (mov_m32_r32_low_effect_step 0x30007a73 2 (.sib 4 none 0 (.d32 0x124)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f21 : InstrSpec 0x30007a7a [0x89, 0xB4, 0x24, 0x28, 0x01, 0x00, 0x00] (StorePre 0x30007a7a 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x128)) s (0x30007a7a + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30007a7a 6 (.sib 4 none 0 (.d32 0x128)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30007a7a 6 (.sib 4 none 0 (.d32 0x128))).toInstrSpec (mov_m32_r32_low_effect_step 0x30007a7a 6 (.sib 4 none 0 (.d32 0x128)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f22 : InstrSpec 0x30007a81 [0x44, 0x89, 0x84, 0x24, 0x2C, 0x01, 0x00, 0x00] (StorePre 0x30007a81 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x12c)) s (0x30007a81 + BitVec.ofNat 64 8)) 4) (movM32R32Effect 0x30007a81 8 (.sib 4 none 0 (.d32 0x12c)))
      [.gpr 8, .gpr 4] [] [.rip] :=
    (movM32R32Effect_footprint 0x30007a81 8 (.sib 4 none 0 (.d32 0x12c))).toInstrSpec (mov_m32_r32_effect_step 0x30007a81 0x44 (by decide) 0 (.sib 4 none 0 (.d32 0x12c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f23 : InstrSpec 0x30007a89 [0x01, 0xC7] (fun s => s.RIP = 0x30007a89) (addR32R32Effect 0x30007a89 2 7 0)
      [.gpr 7, .gpr 0] [] [.reg 7, .flags, .rip] :=
    (addR32R32Effect_footprint 0x30007a89 2 7 0).toInstrSpec (add_r32_r32_effect_step 0x30007a89 0xc7 (by decide)) pre_rip
  have f24 : InstrSpec 0x30007a8b [0x83, 0xC7, 0x03] (fun s => s.RIP = 0x30007a8b) (addR32Imm8Effect 0x30007a8b 3 7 0x3)
      [.gpr 7] [] [.reg 7, .flags, .rip] :=
    (addR32Imm8Effect_footprint 0x30007a8b 3 7 0x3).toInstrSpec (add_r32_imm8_effect_step 0x30007a8b 0xc7 0x3 (by decide) (by decide)) pre_rip
  have f25 : InstrSpec 0x30007a8e [0x0F, 0xCF] (fun s => s.RIP = 0x30007a8e) (bswapR32Effect 0x30007a8e 2 7)
      [.gpr 7] [] [.reg 7, .rip] :=
    (bswapR32Effect_footprint 0x30007a8e 2 7).toInstrSpec (bswap_r32_effect_step 0x30007a8e 0xcf (by decide)) pre_rip
  have f26 : InstrSpec 0x30007a90 [0x83, 0xC0, 0x04] (fun s => s.RIP = 0x30007a90) (addR32Imm8Effect 0x30007a90 3 0 0x4)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    (addR32Imm8Effect_footprint 0x30007a90 3 0 0x4).toInstrSpec (add_r32_imm8_effect_step 0x30007a90 0xc0 0x4 (by decide) (by decide)) pre_rip
  have f27 : InstrSpec 0x30007a93 [0x41, 0x89, 0x41, 0x10] (StorePre 0x30007a93 4 (fun s => AddrMode.addr (.base 9 (.d8 0x10)) s (0x30007a93 + BitVec.ofNat 64 4)) 4) (movM32R32Effect 0x30007a93 0 (.base 9 (.d8 0x10)))
      [.gpr 0, .gpr 9] [] [.rip] :=
    (movM32R32Effect_footprint 0x30007a93 0 (.base 9 (.d8 0x10))).toInstrSpec (mov_m32_r32_effect_step 0x30007a93 0x41 (by decide) 0 (.base 9 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f28 : InstrSpec 0x30007a97 [0x89, 0x8C, 0x24, 0x30, 0x01, 0x00, 0x00] (StorePre 0x30007a97 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x130)) s (0x30007a97 + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30007a97 1 (.sib 4 none 0 (.d32 0x130)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30007a97 1 (.sib 4 none 0 (.d32 0x130))).toInstrSpec (mov_m32_r32_low_effect_step 0x30007a97 1 (.sib 4 none 0 (.d32 0x130)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f29 : InstrSpec 0x30007a9e [0x89, 0x94, 0x24, 0x34, 0x01, 0x00, 0x00] (StorePre 0x30007a9e 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x134)) s (0x30007a9e + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30007a9e 2 (.sib 4 none 0 (.d32 0x134)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30007a9e 2 (.sib 4 none 0 (.d32 0x134))).toInstrSpec (mov_m32_r32_low_effect_step 0x30007a9e 2 (.sib 4 none 0 (.d32 0x134)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f30 : InstrSpec 0x30007aa5 [0x89, 0xB4, 0x24, 0x38, 0x01, 0x00, 0x00] (StorePre 0x30007aa5 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x138)) s (0x30007aa5 + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30007aa5 6 (.sib 4 none 0 (.d32 0x138)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30007aa5 6 (.sib 4 none 0 (.d32 0x138))).toInstrSpec (mov_m32_r32_low_effect_step 0x30007aa5 6 (.sib 4 none 0 (.d32 0x138)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f31 : InstrSpec 0x30007aac [0x89, 0xBC, 0x24, 0x3C, 0x01, 0x00, 0x00] (StorePre 0x30007aac 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x13c)) s (0x30007aac + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30007aac 7 (.sib 4 none 0 (.d32 0x13c)))
      [.gpr 7, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30007aac 7 (.sib 4 none 0 (.d32 0x13c))).toInstrSpec (mov_m32_r32_low_effect_step 0x30007aac 7 (.sib 4 none 0 (.d32 0x13c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f32 : InstrSpec 0x30007ab3 [0x48, 0xC7, 0x44, 0x24, 0x40, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30007ab3 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x30007ab3 + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30007ab3 (.sib 4 none 0 (.d8 0x40)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30007ab3 (.sib 4 none 0 (.d8 0x40)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30007ab3 0x48 (by decide) (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f33 : InstrSpec 0x30007abc [0x48, 0xC7, 0x44, 0x24, 0x38, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30007abc 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x30007abc + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30007abc (.sib 4 none 0 (.d8 0x38)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30007abc (.sib 4 none 0 (.d8 0x38)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30007abc 0x48 (by decide) (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f34 : InstrSpec 0x30007ac5 [0x48, 0xC7, 0x44, 0x24, 0x30, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30007ac5 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x30007ac5 + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30007ac5 (.sib 4 none 0 (.d8 0x30)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30007ac5 (.sib 4 none 0 (.d8 0x30)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30007ac5 0x48 (by decide) (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f35 : InstrSpec 0x30007ace [0x48, 0xC7, 0x44, 0x24, 0x28, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30007ace 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x30007ace + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30007ace (.sib 4 none 0 (.d8 0x28)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30007ace (.sib 4 none 0 (.d8 0x28)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30007ace 0x48 (by decide) (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f36 : InstrSpec 0x30007ad7 [0x48, 0xC7, 0x44, 0x24, 0x20, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30007ad7 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x30007ad7 + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30007ad7 (.sib 4 none 0 (.d8 0x20)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30007ad7 (.sib 4 none 0 (.d8 0x20)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30007ad7 0x48 (by decide) (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f37 : InstrSpec 0x30007ae0 [0x48, 0xC7, 0x44, 0x24, 0x18, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30007ae0 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x30007ae0 + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30007ae0 (.sib 4 none 0 (.d8 0x18)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30007ae0 (.sib 4 none 0 (.d8 0x18)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30007ae0 0x48 (by decide) (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f38 : InstrSpec 0x30007ae9 [0x48, 0xC7, 0x44, 0x24, 0x10, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30007ae9 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x30007ae9 + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30007ae9 (.sib 4 none 0 (.d8 0x10)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30007ae9 (.sib 4 none 0 (.d8 0x10)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30007ae9 0x48 (by decide) (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f39 : InstrSpec 0x30007af2 [0x48, 0xC7, 0x44, 0x24, 0x08, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30007af2 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x30007af2 + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30007af2 (.sib 4 none 0 (.d8 0x8)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30007af2 (.sib 4 none 0 (.d8 0x8)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30007af2 0x48 (by decide) (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 84) (RestInside.exec (n := 84) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a7a) f20 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 85) (RestInside.exec (n := 85) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a81) f21 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 86) (RestInside.exec (n := 86) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a89) f22 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 87) (RestInside.out (n := 87) f23 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 88) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 87), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a8b) f23 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 89) (RestInside.out (n := 89) f24 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 90) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 89), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a8e) f24 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 91) (RestInside.out (n := 91) f25 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 92) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a90) f25 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 93) (RestInside.out (n := 93) f26 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 94) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a93) f26 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 95) (RestInside.exec (n := 95) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a97) f27 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 96) (RestInside.exec (n := 96) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a9e) f28 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 97) (RestInside.exec (n := 97) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007aa5) f29 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 98) (RestInside.exec (n := 98) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007aac) f30 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 99) (RestInside.exec (n := 99) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ab3) f31 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 100) (RestInside.exec (n := 100) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007abc) f32 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 101) (RestInside.exec (n := 101) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ac5) f33 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 102) (RestInside.exec (n := 102) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ace) f34 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 103) (RestInside.exec (n := 103) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ad7) f35 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 104) (RestInside.exec (n := 104) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ae0) f36 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 105) (RestInside.exec (n := 105) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ae9) f37 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 106) (RestInside.exec (n := 106) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007af2) f38 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 107) (RestInside.exec (n := 107) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007afb) f39 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l107a08_2 code

theorem rest_l107a08 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30007a08 bytes_l107a08) (entryMap (live .l107a08))
      44 0x30007a08 bytes_l107a08 b_l107a08 := by
  have f0 : InstrSpec 0x30007a08 [0x41, 0x8B, 0x41, 0x10] (LoadPre 0x30007a08 (fun s => AddrMode.addr (.base 9 (.d8 0x10)) s (0x30007a08 + BitVec.ofNat 64 4)) 4) (movR32M32Effect 0x30007a08 0 (.base 9 (.d8 0x10)))
      [.gpr 9] [] [.reg 0, .rip] :=
    (movR32M32Effect_footprint 0x30007a08 0 (.base 9 (.d8 0x10))).toInstrSpec (mov_r32_m32_effect_step 0x30007a08 0x41 (by decide) 0 (.base 9 (.d8 0x10)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x30007a0c [0x41, 0x8B, 0x79, 0x0C] (LoadPre 0x30007a0c (fun s => AddrMode.addr (.base 9 (.d8 0xc)) s (0x30007a0c + BitVec.ofNat 64 4)) 4) (movR32M32Effect 0x30007a0c 7 (.base 9 (.d8 0xc)))
      [.gpr 9] [] [.reg 7, .rip] :=
    (movR32M32Effect_footprint 0x30007a0c 7 (.base 9 (.d8 0xc))).toInstrSpec (mov_r32_m32_effect_step 0x30007a0c 0x41 (by decide) 7 (.base 9 (.d8 0xc)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f2 : InstrSpec 0x30007a10 [0x41, 0x8B, 0x09] (LoadPre 0x30007a10 (fun s => AddrMode.addr (.base 9 .none) s (0x30007a10 + BitVec.ofNat 64 3)) 4) (movR32M32Effect 0x30007a10 1 (.base 9 .none))
      [.gpr 9] [] [.reg 1, .rip] :=
    (movR32M32Effect_footprint 0x30007a10 1 (.base 9 .none)).toInstrSpec (mov_r32_m32_effect_step 0x30007a10 0x41 (by decide) 1 (.base 9 .none) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x30007a13 [0x41, 0x8B, 0x51, 0x04] (LoadPre 0x30007a13 (fun s => AddrMode.addr (.base 9 (.d8 0x4)) s (0x30007a13 + BitVec.ofNat 64 4)) 4) (movR32M32Effect 0x30007a13 2 (.base 9 (.d8 0x4)))
      [.gpr 9] [] [.reg 2, .rip] :=
    (movR32M32Effect_footprint 0x30007a13 2 (.base 9 (.d8 0x4))).toInstrSpec (mov_r32_m32_effect_step 0x30007a13 0x41 (by decide) 2 (.base 9 (.d8 0x4)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f4 : InstrSpec 0x30007a17 [0x41, 0x8B, 0x71, 0x08] (LoadPre 0x30007a17 (fun s => AddrMode.addr (.base 9 (.d8 0x8)) s (0x30007a17 + BitVec.ofNat 64 4)) 4) (movR32M32Effect 0x30007a17 6 (.base 9 (.d8 0x8)))
      [.gpr 9] [] [.reg 6, .rip] :=
    (movR32M32Effect_footprint 0x30007a17 6 (.base 9 (.d8 0x8))).toInstrSpec (mov_r32_m32_effect_step 0x30007a17 0x41 (by decide) 6 (.base 9 (.d8 0x8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x30007a1b [0x44, 0x8D, 0x04, 0x07] (fun s => s.RIP = 0x30007a1b) (leaR32Effect 0x30007a1b 4 8 (.sib 7 (some 0) 0 .none))
      [.gpr 7, .gpr 0] [] [.reg 8, .rip] :=
    (leaR32Effect_footprint 0x30007a1b 4 8 (.sib 7 (some 0) 0 .none)).toInstrSpec (lea_r32_rex_effect_step 0x30007a1b 0x44 (by decide) 0 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide)) pre_rip
  have f6 : InstrSpec 0x30007a1f [0x41, 0x0F, 0xC8] (fun s => s.RIP = 0x30007a1f) (bswapR32Effect 0x30007a1f 3 8)
      [.gpr 8] [] [.reg 8, .rip] :=
    (bswapR32Effect_footprint 0x30007a1f 3 8).toInstrSpec (bswap_r32_rex_effect_step 0x30007a1f 0x41 (by decide) 0xc8 (by decide)) pre_rip
  have f7 : InstrSpec 0x30007a22 [0x89, 0x8C, 0x24, 0x00, 0x01, 0x00, 0x00] (StorePre 0x30007a22 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x100)) s (0x30007a22 + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30007a22 1 (.sib 4 none 0 (.d32 0x100)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30007a22 1 (.sib 4 none 0 (.d32 0x100))).toInstrSpec (mov_m32_r32_low_effect_step 0x30007a22 1 (.sib 4 none 0 (.d32 0x100)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f8 : InstrSpec 0x30007a29 [0x89, 0x94, 0x24, 0x04, 0x01, 0x00, 0x00] (StorePre 0x30007a29 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x104)) s (0x30007a29 + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30007a29 2 (.sib 4 none 0 (.d32 0x104)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30007a29 2 (.sib 4 none 0 (.d32 0x104))).toInstrSpec (mov_m32_r32_low_effect_step 0x30007a29 2 (.sib 4 none 0 (.d32 0x104)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f9 : InstrSpec 0x30007a30 [0x89, 0xB4, 0x24, 0x08, 0x01, 0x00, 0x00] (StorePre 0x30007a30 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x108)) s (0x30007a30 + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30007a30 6 (.sib 4 none 0 (.d32 0x108)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30007a30 6 (.sib 4 none 0 (.d32 0x108))).toInstrSpec (mov_m32_r32_low_effect_step 0x30007a30 6 (.sib 4 none 0 (.d32 0x108)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f10 : InstrSpec 0x30007a37 [0x44, 0x89, 0x84, 0x24, 0x0C, 0x01, 0x00, 0x00] (StorePre 0x30007a37 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x10c)) s (0x30007a37 + BitVec.ofNat 64 8)) 4) (movM32R32Effect 0x30007a37 8 (.sib 4 none 0 (.d32 0x10c)))
      [.gpr 8, .gpr 4] [] [.rip] :=
    (movM32R32Effect_footprint 0x30007a37 8 (.sib 4 none 0 (.d32 0x10c))).toInstrSpec (mov_m32_r32_effect_step 0x30007a37 0x44 (by decide) 0 (.sib 4 none 0 (.d32 0x10c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f11 : InstrSpec 0x30007a3f [0x44, 0x8D, 0x44, 0x07, 0x01] (fun s => s.RIP = 0x30007a3f) (leaR32Effect 0x30007a3f 5 8 (.sib 7 (some 0) 0 (.d8 0x1)))
      [.gpr 7, .gpr 0] [] [.reg 8, .rip] :=
    (leaR32Effect_footprint 0x30007a3f 5 8 (.sib 7 (some 0) 0 (.d8 0x1))).toInstrSpec (lea_r32_rex_effect_step 0x30007a3f 0x44 (by decide) 0 (.sib 7 (some 0) 0 (.d8 0x1)) (by decide) (by decide) (by decide)) pre_rip
  have f12 : InstrSpec 0x30007a44 [0x41, 0x0F, 0xC8] (fun s => s.RIP = 0x30007a44) (bswapR32Effect 0x30007a44 3 8)
      [.gpr 8] [] [.reg 8, .rip] :=
    (bswapR32Effect_footprint 0x30007a44 3 8).toInstrSpec (bswap_r32_rex_effect_step 0x30007a44 0x41 (by decide) 0xc8 (by decide)) pre_rip
  have f13 : InstrSpec 0x30007a47 [0x89, 0x8C, 0x24, 0x10, 0x01, 0x00, 0x00] (StorePre 0x30007a47 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x110)) s (0x30007a47 + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30007a47 1 (.sib 4 none 0 (.d32 0x110)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30007a47 1 (.sib 4 none 0 (.d32 0x110))).toInstrSpec (mov_m32_r32_low_effect_step 0x30007a47 1 (.sib 4 none 0 (.d32 0x110)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f14 : InstrSpec 0x30007a4e [0x89, 0x94, 0x24, 0x14, 0x01, 0x00, 0x00] (StorePre 0x30007a4e 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x114)) s (0x30007a4e + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30007a4e 2 (.sib 4 none 0 (.d32 0x114)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30007a4e 2 (.sib 4 none 0 (.d32 0x114))).toInstrSpec (mov_m32_r32_low_effect_step 0x30007a4e 2 (.sib 4 none 0 (.d32 0x114)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f15 : InstrSpec 0x30007a55 [0x89, 0xB4, 0x24, 0x18, 0x01, 0x00, 0x00] (StorePre 0x30007a55 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x118)) s (0x30007a55 + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30007a55 6 (.sib 4 none 0 (.d32 0x118)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30007a55 6 (.sib 4 none 0 (.d32 0x118))).toInstrSpec (mov_m32_r32_low_effect_step 0x30007a55 6 (.sib 4 none 0 (.d32 0x118)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f16 : InstrSpec 0x30007a5c [0x44, 0x89, 0x84, 0x24, 0x1C, 0x01, 0x00, 0x00] (StorePre 0x30007a5c 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x11c)) s (0x30007a5c + BitVec.ofNat 64 8)) 4) (movM32R32Effect 0x30007a5c 8 (.sib 4 none 0 (.d32 0x11c)))
      [.gpr 8, .gpr 4] [] [.rip] :=
    (movM32R32Effect_footprint 0x30007a5c 8 (.sib 4 none 0 (.d32 0x11c))).toInstrSpec (mov_m32_r32_effect_step 0x30007a5c 0x44 (by decide) 0 (.sib 4 none 0 (.d32 0x11c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f17 : InstrSpec 0x30007a64 [0x44, 0x8D, 0x44, 0x07, 0x02] (fun s => s.RIP = 0x30007a64) (leaR32Effect 0x30007a64 5 8 (.sib 7 (some 0) 0 (.d8 0x2)))
      [.gpr 7, .gpr 0] [] [.reg 8, .rip] :=
    (leaR32Effect_footprint 0x30007a64 5 8 (.sib 7 (some 0) 0 (.d8 0x2))).toInstrSpec (lea_r32_rex_effect_step 0x30007a64 0x44 (by decide) 0 (.sib 7 (some 0) 0 (.d8 0x2)) (by decide) (by decide) (by decide)) pre_rip
  have f18 : InstrSpec 0x30007a69 [0x41, 0x0F, 0xC8] (fun s => s.RIP = 0x30007a69) (bswapR32Effect 0x30007a69 3 8)
      [.gpr 8] [] [.reg 8, .rip] :=
    (bswapR32Effect_footprint 0x30007a69 3 8).toInstrSpec (bswap_r32_rex_effect_step 0x30007a69 0x41 (by decide) 0xc8 (by decide)) pre_rip
  have f19 : InstrSpec 0x30007a6c [0x89, 0x8C, 0x24, 0x20, 0x01, 0x00, 0x00] (StorePre 0x30007a6c 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x120)) s (0x30007a6c + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30007a6c 1 (.sib 4 none 0 (.d32 0x120)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30007a6c 1 (.sib 4 none 0 (.d32 0x120))).toInstrSpec (mov_m32_r32_low_effect_step 0x30007a6c 1 (.sib 4 none 0 (.d32 0x120)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 53), (3, 3), (4, 4), (5, 5), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a0c) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 53), (3, 3), (4, 4), (5, 5), (7, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a10) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(0, 53), (1, 57), (3, 3), (4, 4), (5, 5), (7, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a13) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (7, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a17) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a1b) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 63), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a1f) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f6 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a22) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.exec (n := 67) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a29) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 68) (RestInside.exec (n := 68) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a30) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 69) (RestInside.exec (n := 69) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a37) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 70) (RestInside.exec (n := 70) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a3f) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f11 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 71), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a44) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f12 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 73), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a47) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.exec (n := 75) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 73), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a4e) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 76) (RestInside.exec (n := 76) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 73), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a55) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 77) (RestInside.exec (n := 77) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 73), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a5c) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 78) (RestInside.exec (n := 78) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 73), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a64) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f17 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 79), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a69) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.out (n := 81) f18 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 82) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a6c) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 83) (RestInside.exec (n := 83) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007a73) f19 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l107a08_1 code

theorem block_l107a08 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l107a08 :=
  Rest.liftedBlock (rest_l107a08 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l107a08 x hx)

theorem rest_l107b12 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30007b12 bytes_l107b12) (entryMap (live .l107b12))
      17 0x30007b12 bytes_l107b12 b_l107b12 := by
  have f0 : InstrSpec 0x30007b12 [0x48, 0x8B, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00] (LoadPre 0x30007b12 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x158)) s (0x30007b12 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30007b12 0 (.sib 4 none 0 (.d32 0x158)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30007b12 0 (.sib 4 none 0 (.d32 0x158))).toInstrSpec (mov_r64_m64_effect_step 0x30007b12 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x158)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x30007b1a [0x48, 0x31, 0x44, 0x24, 0x08] (StorePre 0x30007b1a 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x30007b1a + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30007b1a 5 64 0 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30007b1a 5 0 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (xor_m64_r64_effect_step 0x30007b1a 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f2 : InstrSpec 0x30007b1f [0x48, 0x8B, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00] (LoadPre 0x30007b1f (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x160)) s (0x30007b1f + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30007b1f 0 (.sib 4 none 0 (.d32 0x160)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30007b1f 0 (.sib 4 none 0 (.d32 0x160))).toInstrSpec (mov_r64_m64_effect_step 0x30007b1f 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x160)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x30007b27 [0x48, 0x31, 0x44, 0x24, 0x10] (StorePre 0x30007b27 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x30007b27 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30007b27 5 64 0 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30007b27 5 0 (.sib 4 none 0 (.d8 0x10))).toInstrSpec (xor_m64_r64_effect_step 0x30007b27 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f4 : InstrSpec 0x30007b2c [0x48, 0x8B, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00] (LoadPre 0x30007b2c (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x168)) s (0x30007b2c + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30007b2c 0 (.sib 4 none 0 (.d32 0x168)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30007b2c 0 (.sib 4 none 0 (.d32 0x168))).toInstrSpec (mov_r64_m64_effect_step 0x30007b2c 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x168)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x30007b34 [0x48, 0x31, 0x44, 0x24, 0x18] (StorePre 0x30007b34 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x30007b34 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30007b34 5 64 0 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30007b34 5 0 (.sib 4 none 0 (.d8 0x18))).toInstrSpec (xor_m64_r64_effect_step 0x30007b34 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f6 : InstrSpec 0x30007b39 [0x48, 0x8B, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00] (LoadPre 0x30007b39 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x170)) s (0x30007b39 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30007b39 0 (.sib 4 none 0 (.d32 0x170)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30007b39 0 (.sib 4 none 0 (.d32 0x170))).toInstrSpec (mov_r64_m64_effect_step 0x30007b39 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x170)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f7 : InstrSpec 0x30007b41 [0x48, 0x31, 0x44, 0x24, 0x20] (StorePre 0x30007b41 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x30007b41 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30007b41 5 64 0 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30007b41 5 0 (.sib 4 none 0 (.d8 0x20))).toInstrSpec (xor_m64_r64_effect_step 0x30007b41 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f8 : InstrSpec 0x30007b46 [0x48, 0x8B, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00] (LoadPre 0x30007b46 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x178)) s (0x30007b46 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30007b46 0 (.sib 4 none 0 (.d32 0x178)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30007b46 0 (.sib 4 none 0 (.d32 0x178))).toInstrSpec (mov_r64_m64_effect_step 0x30007b46 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x178)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f9 : InstrSpec 0x30007b4e [0x48, 0x31, 0x44, 0x24, 0x28] (StorePre 0x30007b4e 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x30007b4e + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30007b4e 5 64 0 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30007b4e 5 0 (.sib 4 none 0 (.d8 0x28))).toInstrSpec (xor_m64_r64_effect_step 0x30007b4e 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f10 : InstrSpec 0x30007b53 [0x48, 0x8B, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00] (LoadPre 0x30007b53 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x180)) s (0x30007b53 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30007b53 0 (.sib 4 none 0 (.d32 0x180)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30007b53 0 (.sib 4 none 0 (.d32 0x180))).toInstrSpec (mov_r64_m64_effect_step 0x30007b53 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x180)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f11 : InstrSpec 0x30007b5b [0x48, 0x31, 0x44, 0x24, 0x30] (StorePre 0x30007b5b 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x30007b5b + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30007b5b 5 64 0 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30007b5b 5 0 (.sib 4 none 0 (.d8 0x30))).toInstrSpec (xor_m64_r64_effect_step 0x30007b5b 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f12 : InstrSpec 0x30007b60 [0x48, 0x8B, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00] (LoadPre 0x30007b60 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x188)) s (0x30007b60 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30007b60 0 (.sib 4 none 0 (.d32 0x188)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30007b60 0 (.sib 4 none 0 (.d32 0x188))).toInstrSpec (mov_r64_m64_effect_step 0x30007b60 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x188)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f13 : InstrSpec 0x30007b68 [0x48, 0x31, 0x44, 0x24, 0x38] (StorePre 0x30007b68 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x30007b68 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30007b68 5 64 0 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30007b68 5 0 (.sib 4 none 0 (.d8 0x38))).toInstrSpec (xor_m64_r64_effect_step 0x30007b68 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f14 : InstrSpec 0x30007b6d [0x4C, 0x8B, 0x74, 0x24, 0x40] (LoadPre 0x30007b6d (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x30007b6d + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007b6d 14 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 4] [] [.reg 14, .rip] :=
    (movR64M64Effect_footprint 0x30007b6d 14 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (mov_r64_m64_effect_step 0x30007b6d 0x4c (by decide) 6 (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f15 : InstrSpec 0x30007b72 [0x31, 0xED] (fun s => s.RIP = 0x30007b72) (xorR32R32Effect 0x30007b72 2 5 5)
      [.gpr 5, .gpr 5] [] [.reg 5, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x30007b72 2 5 5).toInstrSpec (xor_r32_r32_effect_step 0x30007b72 0xed (by decide)) pre_rip
  have f16 : InstrSpec 0x30007b74 [0x66, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30007b74) (fun _ => nopEffect 0x30007b74 12)
      [] [] [.rip] :=
    (nopEffect_footprint 0x30007b74 12).toInstrSpec (nop_m_effect_step 0x30007b74 [0x66, 0x66, 0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 53), (4, 4), (5, 5), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b1a) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.exec (n := 55) (ρ' := [(0, 53), (4, 4), (5, 5), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b1f) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 56) (RestInside.out (n := 56) f2 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 57) (ρ' := [(0, 56), (4, 4), (5, 5), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b27) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 58) (RestInside.exec (n := 58) (ρ' := [(0, 56), (4, 4), (5, 5), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b2c) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f4 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 59), (4, 4), (5, 5), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b34) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.exec (n := 61) (ρ' := [(0, 59), (4, 4), (5, 5), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b39) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 62) (RestInside.out (n := 62) f6 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 63) (ρ' := [(0, 62), (4, 4), (5, 5), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b41) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 64) (RestInside.exec (n := 64) (ρ' := [(0, 62), (4, 4), (5, 5), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b46) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f8 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 65), (4, 4), (5, 5), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b4e) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.exec (n := 67) (ρ' := [(0, 65), (4, 4), (5, 5), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b53) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 68) (RestInside.out (n := 68) f10 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 69) (ρ' := [(0, 68), (4, 4), (5, 5), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b5b) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 70) (RestInside.exec (n := 70) (ρ' := [(0, 68), (4, 4), (5, 5), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b60) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f12 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 71), (4, 4), (5, 5), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b68) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.exec (n := 73) (ρ' := [(0, 71), (4, 4), (5, 5), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b6d) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 74) (RestInside.out (n := 74) f14 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 75) (ρ' := [(0, 71), (4, 4), (5, 5), (12, 12), (13, 13), (14, 74), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b72) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 76) (RestInside.out (n := 76) f15 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 77) (ρ' := [(0, 71), (4, 4), (5, 76), (12, 12), (13, 13), (14, 74), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b74) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 78) (RestInside.exec (n := 78) (ρ' := [(0, 71), (4, 4), (5, 76), (12, 12), (13, 13), (14, 74), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b80) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact Rest.br (n := 79) (by decide) rfl

theorem block_l107b12 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l107b12 :=
  Rest.liftedBlock (rest_l107b12 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l107b12 x hx)

theorem rest_l107b80 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30007b80 bytes_l107b80) (entryMap (live .l107b80))
      6 0x30007b80 bytes_l107b80 b_l107b80 := by
  have f0 : InstrSpec 0x30007b80 [0x4C, 0x33, 0xB4, 0xEC, 0x90, 0x01, 0x00, 0x00] (LoadPre 0x30007b80 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x190)) s (0x30007b80 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30007b80 14 (.sib 4 (some 5) 3 (.d32 0x190)))
      [.gpr 14, .gpr 4, .gpr 5] [] [.reg 14, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30007b80 14 (.sib 4 (some 5) 3 (.d32 0x190))).toInstrSpec (xor_r64_m64_effect_step 0x30007b80 0x4c (by decide) 6 (.sib 4 (some 5) 3 (.d32 0x190)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x30007b88 [0x4C, 0x89, 0x74, 0x24, 0x40] (StorePre 0x30007b88 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x30007b88 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007b88 14 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 14, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007b88 14 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (mov_m64_r64_effect_step 0x30007b88 0x4c (by decide) 6 (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f2 : InstrSpec 0x30007b8d [0xBE, 0x08, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30007b8d) (movR32Imm32Effect 0x30007b8d 5 6 0x8)
      [] [] [.reg 6, .rip] :=
    (movR32Imm32Effect_footprint 0x30007b8d 5 6 0x8).toInstrSpec (mov_r32_imm32_effect_step 0x30007b8d 0xbe (by decide) 0x8) pre_rip
  have f3 : InstrSpec 0x30007b92 [0x48, 0x8D, 0x5C, 0x24, 0x08] (fun s => s.RIP = 0x30007b92) (leaR64Effect 0x30007b92 3 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (leaR64Effect_footprint 0x30007b92 3 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (lea_r64_effect_step 0x30007b92 0x48 (by decide) 3 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) pre_rip
  have f4 : InstrSpec 0x30007b97 [0x48, 0x89, 0xDF] (fun s => s.RIP = 0x30007b97) (movR64R64Effect 0x30007b97 7 3)
      [.gpr 3] [] [.reg 7, .rip] :=
    (movR64R64Effect_footprint 0x30007b97 7 3).toInstrSpec (mov_r64_r64_effect_step 0x30007b97 0x48 0xdf (by decide) (by decide)) pre_rip
  have f5 : InstrSpec 0x30007b9a [0xE8, 0xF1, 0x92, 0xFF, 0xFF] (PushPre 0x30007b9a 5) (callEffect (fun _ => 0x30000e90) 0x30007b9f)
      [.gpr 4] [] [.reg 4, .rip] :=
    (callEffect_footprint 0x30007b9a 0x30000e90 0x30007b9f).toInstrSpec (call_rel32_effect_step 0x30007b9a 0xffff92f1 (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(4, 4), (5, 5), (12, 12), (13, 13), (14, 53), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b88) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.exec (n := 55) (ρ' := [(4, 4), (5, 5), (12, 12), (13, 13), (14, 53), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b8d) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 56) (RestInside.out (n := 56) f2 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 57) (ρ' := [(4, 4), (5, 5), (6, 56), (12, 12), (13, 13), (14, 53), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b92) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 58) (RestInside.out (n := 58) f3 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 59) (ρ' := [(3, 58), (4, 4), (5, 5), (6, 56), (12, 12), (13, 13), (14, 53), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b97) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 60) (RestInside.out (n := 60) f4 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 61) (ρ' := [(3, 58), (4, 4), (5, 5), (6, 56), (7, 60), (12, 12), (13, 13), (14, 53), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007b9a) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 62) (RestInside.out (n := 62) f5 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 63) (ρ' := [(3, 58), (4, 62), (5, 5), (6, 56), (7, 60), (12, 12), (13, 13), (14, 53), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30000e90) f5 (fun _ _ => rfl) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 64) (by decide) (by decide) rfl rfl

theorem block_l107b80 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l107b80 :=
  Rest.liftedBlock (rest_l107b80 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l107b80 x hx)

theorem rest_l107b9f [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30007b9f bytes_l107b9f) (entryMap (live .l107b9f))
      2 0x30007b9f bytes_l107b9f b_l107b9f := by
  have f0 : InstrSpec 0x30007b9f [0x48, 0x89, 0xDF] (fun s => s.RIP = 0x30007b9f) (movR64R64Effect 0x30007b9f 7 3)
      [.gpr 3] [] [.reg 7, .rip] :=
    (movR64R64Effect_footprint 0x30007b9f 7 3).toInstrSpec (mov_r64_r64_effect_step 0x30007b9f 0x48 0xdf (by decide) (by decide)) pre_rip
  have f1 : InstrSpec 0x30007ba2 [0xE8, 0xF9, 0x86, 0xFF, 0xFF] (PushPre 0x30007ba2 5) (callEffect (fun _ => 0x300002a0) 0x30007ba7)
      [.gpr 4] [] [.reg 4, .rip] :=
    (callEffect_footprint 0x30007ba2 0x300002a0 0x30007ba7).toInstrSpec (call_rel32_effect_step 0x30007ba2 0xffff86f9 (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(3, 3), (4, 4), (5, 5), (7, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ba2) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(3, 3), (4, 55), (5, 5), (7, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300002a0) f1 (fun _ _ => rfl) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 57) (by decide) (by decide) rfl rfl

theorem block_l107b9f [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l107b9f :=
  Rest.liftedBlock (rest_l107b9f code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l107b9f x hx)

theorem rest_l107ba7_1 [Bindings] (code : CodeMap) :
    Rest (n := 87) code lifted (codeRange 0x30007ba7 bytes_l107ba7) [(1, 85), (2, 80), (3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]
      6 0x30007c20 bytes_l107ba7_1 b_l107ba7_1 := by
  have f20 : InstrSpec 0x30007c20 [0x48, 0x89, 0x4C, 0x24, 0x38] (StorePre 0x30007c20 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x30007c20 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007c20 1 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007c20 1 (.sib 4 none 0 (.d8 0x38))).toInstrSpec (mov_m64_r64_effect_step 0x30007c20 0x48 (by decide) 1 (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f21 : InstrSpec 0x30007c25 [0x48, 0x8B, 0x44, 0x24, 0x40] (LoadPre 0x30007c25 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x30007c25 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007c25 0 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30007c25 0 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (mov_r64_m64_effect_step 0x30007c25 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f22 : InstrSpec 0x30007c2a [0x48, 0x33, 0x84, 0xEC, 0xD0, 0x01, 0x00, 0x00] (LoadPre 0x30007c2a (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1d0)) s (0x30007c2a + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30007c2a 0 (.sib 4 (some 5) 3 (.d32 0x1d0)))
      [.gpr 0, .gpr 4, .gpr 5] [] [.reg 0, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30007c2a 0 (.sib 4 (some 5) 3 (.d32 0x1d0))).toInstrSpec (xor_r64_m64_effect_step 0x30007c2a 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x1d0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f23 : InstrSpec 0x30007c32 [0x48, 0x89, 0x44, 0x24, 0x40] (StorePre 0x30007c32 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x30007c32 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007c32 0 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007c32 0 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (mov_m64_r64_effect_step 0x30007c32 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f24 : InstrSpec 0x30007c37 [0x48, 0x83, 0xFD, 0x40] (fun s => s.RIP = 0x30007c37) (cmpR64Imm8Effect 0x30007c37 5 0x40)
      [.gpr 5] [] [.flags, .rip] :=
    (cmpR64Imm8Effect_footprint 0x30007c37 5 0x40).toInstrSpec (cmp_r64_imm8_effect_step 0x30007c37 0x48 0xfd 0x40 (by decide) (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 87) (RestInside.exec (n := 87) (ρ' := [(1, 85), (2, 80), (3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c25) f20 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 88) (RestInside.out (n := 88) f21 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 89) (ρ' := [(0, 88), (1, 85), (2, 80), (3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c2a) f21 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 90) (RestInside.out (n := 90) f22 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 91) (ρ' := [(0, 90), (1, 85), (2, 80), (3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c32) f22 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 92) (RestInside.exec (n := 92) (ρ' := [(0, 90), (1, 85), (2, 80), (3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c37) f23 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 93) (RestInside.out (n := 93) f24 (.flag .ZF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 94) (ρ' := [(0, 90), (1, 85), (2, 80), (3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (19, 93), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c3b) f24 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jcc (n := 95) (jcc_rel32_effect_step 0x30007c3b 4 0xfffff52f) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem rest_l107ba7 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30007ba7 bytes_l107ba7) (entryMap (live .l107ba7))
      26 0x30007ba7 bytes_l107ba7 b_l107ba7 := by
  have f0 : InstrSpec 0x30007ba7 [0x4C, 0x8B, 0x54, 0x24, 0x08] (LoadPre 0x30007ba7 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x30007ba7 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007ba7 10 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 10, .rip] :=
    (movR64M64Effect_footprint 0x30007ba7 10 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (mov_r64_m64_effect_step 0x30007ba7 0x4c (by decide) 2 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x30007bac [0x4C, 0x8B, 0x4C, 0x24, 0x10] (LoadPre 0x30007bac (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x30007bac + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007bac 9 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 4] [] [.reg 9, .rip] :=
    (movR64M64Effect_footprint 0x30007bac 9 (.sib 4 none 0 (.d8 0x10))).toInstrSpec (mov_r64_m64_effect_step 0x30007bac 0x4c (by decide) 1 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f2 : InstrSpec 0x30007bb1 [0x4C, 0x33, 0x94, 0xEC, 0x98, 0x01, 0x00, 0x00] (LoadPre 0x30007bb1 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x198)) s (0x30007bb1 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30007bb1 10 (.sib 4 (some 5) 3 (.d32 0x198)))
      [.gpr 10, .gpr 4, .gpr 5] [] [.reg 10, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30007bb1 10 (.sib 4 (some 5) 3 (.d32 0x198))).toInstrSpec (xor_r64_m64_effect_step 0x30007bb1 0x4c (by decide) 2 (.sib 4 (some 5) 3 (.d32 0x198)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x30007bb9 [0x4C, 0x89, 0x54, 0x24, 0x08] (StorePre 0x30007bb9 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x30007bb9 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007bb9 10 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 10, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007bb9 10 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (mov_m64_r64_effect_step 0x30007bb9 0x4c (by decide) 2 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f4 : InstrSpec 0x30007bbe [0x4C, 0x33, 0x8C, 0xEC, 0xA0, 0x01, 0x00, 0x00] (LoadPre 0x30007bbe (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1a0)) s (0x30007bbe + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30007bbe 9 (.sib 4 (some 5) 3 (.d32 0x1a0)))
      [.gpr 9, .gpr 4, .gpr 5] [] [.reg 9, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30007bbe 9 (.sib 4 (some 5) 3 (.d32 0x1a0))).toInstrSpec (xor_r64_m64_effect_step 0x30007bbe 0x4c (by decide) 1 (.sib 4 (some 5) 3 (.d32 0x1a0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x30007bc6 [0x4C, 0x89, 0x4C, 0x24, 0x10] (StorePre 0x30007bc6 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x30007bc6 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007bc6 9 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 9, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007bc6 9 (.sib 4 none 0 (.d8 0x10))).toInstrSpec (mov_m64_r64_effect_step 0x30007bc6 0x4c (by decide) 1 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f6 : InstrSpec 0x30007bcb [0x4C, 0x8B, 0x44, 0x24, 0x18] (LoadPre 0x30007bcb (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x30007bcb + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007bcb 8 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 4] [] [.reg 8, .rip] :=
    (movR64M64Effect_footprint 0x30007bcb 8 (.sib 4 none 0 (.d8 0x18))).toInstrSpec (mov_r64_m64_effect_step 0x30007bcb 0x4c (by decide) 0 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f7 : InstrSpec 0x30007bd0 [0x4C, 0x33, 0x84, 0xEC, 0xA8, 0x01, 0x00, 0x00] (LoadPre 0x30007bd0 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1a8)) s (0x30007bd0 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30007bd0 8 (.sib 4 (some 5) 3 (.d32 0x1a8)))
      [.gpr 8, .gpr 4, .gpr 5] [] [.reg 8, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30007bd0 8 (.sib 4 (some 5) 3 (.d32 0x1a8))).toInstrSpec (xor_r64_m64_effect_step 0x30007bd0 0x4c (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x1a8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f8 : InstrSpec 0x30007bd8 [0x4C, 0x89, 0x44, 0x24, 0x18] (StorePre 0x30007bd8 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x30007bd8 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007bd8 8 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 8, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007bd8 8 (.sib 4 none 0 (.d8 0x18))).toInstrSpec (mov_m64_r64_effect_step 0x30007bd8 0x4c (by decide) 0 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f9 : InstrSpec 0x30007bdd [0x48, 0x8B, 0x7C, 0x24, 0x20] (LoadPre 0x30007bdd (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x30007bdd + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007bdd 7 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (movR64M64Effect_footprint 0x30007bdd 7 (.sib 4 none 0 (.d8 0x20))).toInstrSpec (mov_r64_m64_effect_step 0x30007bdd 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f10 : InstrSpec 0x30007be2 [0x48, 0x33, 0xBC, 0xEC, 0xB0, 0x01, 0x00, 0x00] (LoadPre 0x30007be2 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1b0)) s (0x30007be2 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30007be2 7 (.sib 4 (some 5) 3 (.d32 0x1b0)))
      [.gpr 7, .gpr 4, .gpr 5] [] [.reg 7, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30007be2 7 (.sib 4 (some 5) 3 (.d32 0x1b0))).toInstrSpec (xor_r64_m64_effect_step 0x30007be2 0x48 (by decide) 7 (.sib 4 (some 5) 3 (.d32 0x1b0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f11 : InstrSpec 0x30007bea [0x48, 0x89, 0x7C, 0x24, 0x20] (StorePre 0x30007bea 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x30007bea + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007bea 7 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 7, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007bea 7 (.sib 4 none 0 (.d8 0x20))).toInstrSpec (mov_m64_r64_effect_step 0x30007bea 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f12 : InstrSpec 0x30007bef [0x48, 0x8B, 0x74, 0x24, 0x28] (LoadPre 0x30007bef (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x30007bef + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007bef 6 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movR64M64Effect_footprint 0x30007bef 6 (.sib 4 none 0 (.d8 0x28))).toInstrSpec (mov_r64_m64_effect_step 0x30007bef 0x48 (by decide) 6 (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f13 : InstrSpec 0x30007bf4 [0x48, 0x33, 0xB4, 0xEC, 0xB8, 0x01, 0x00, 0x00] (LoadPre 0x30007bf4 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1b8)) s (0x30007bf4 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30007bf4 6 (.sib 4 (some 5) 3 (.d32 0x1b8)))
      [.gpr 6, .gpr 4, .gpr 5] [] [.reg 6, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30007bf4 6 (.sib 4 (some 5) 3 (.d32 0x1b8))).toInstrSpec (xor_r64_m64_effect_step 0x30007bf4 0x48 (by decide) 6 (.sib 4 (some 5) 3 (.d32 0x1b8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f14 : InstrSpec 0x30007bfc [0x48, 0x89, 0x74, 0x24, 0x28] (StorePre 0x30007bfc 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x30007bfc + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007bfc 6 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007bfc 6 (.sib 4 none 0 (.d8 0x28))).toInstrSpec (mov_m64_r64_effect_step 0x30007bfc 0x48 (by decide) 6 (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f15 : InstrSpec 0x30007c01 [0x48, 0x8B, 0x54, 0x24, 0x30] (LoadPre 0x30007c01 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x30007c01 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007c01 2 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 4] [] [.reg 2, .rip] :=
    (movR64M64Effect_footprint 0x30007c01 2 (.sib 4 none 0 (.d8 0x30))).toInstrSpec (mov_r64_m64_effect_step 0x30007c01 0x48 (by decide) 2 (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f16 : InstrSpec 0x30007c06 [0x48, 0x33, 0x94, 0xEC, 0xC0, 0x01, 0x00, 0x00] (LoadPre 0x30007c06 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1c0)) s (0x30007c06 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30007c06 2 (.sib 4 (some 5) 3 (.d32 0x1c0)))
      [.gpr 2, .gpr 4, .gpr 5] [] [.reg 2, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30007c06 2 (.sib 4 (some 5) 3 (.d32 0x1c0))).toInstrSpec (xor_r64_m64_effect_step 0x30007c06 0x48 (by decide) 2 (.sib 4 (some 5) 3 (.d32 0x1c0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f17 : InstrSpec 0x30007c0e [0x48, 0x89, 0x54, 0x24, 0x30] (StorePre 0x30007c0e 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x30007c0e + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007c0e 2 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007c0e 2 (.sib 4 none 0 (.d8 0x30))).toInstrSpec (mov_m64_r64_effect_step 0x30007c0e 0x48 (by decide) 2 (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f18 : InstrSpec 0x30007c13 [0x48, 0x8B, 0x4C, 0x24, 0x38] (LoadPre 0x30007c13 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x30007c13 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007c13 1 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movR64M64Effect_footprint 0x30007c13 1 (.sib 4 none 0 (.d8 0x38))).toInstrSpec (mov_r64_m64_effect_step 0x30007c13 0x48 (by decide) 1 (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f19 : InstrSpec 0x30007c18 [0x48, 0x33, 0x8C, 0xEC, 0xC8, 0x01, 0x00, 0x00] (LoadPre 0x30007c18 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1c8)) s (0x30007c18 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30007c18 1 (.sib 4 (some 5) 3 (.d32 0x1c8)))
      [.gpr 1, .gpr 4, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30007c18 1 (.sib 4 (some 5) 3 (.d32 0x1c8))).toInstrSpec (xor_r64_m64_effect_step 0x30007c18 0x48 (by decide) 1 (.sib 4 (some 5) 3 (.d32 0x1c8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(3, 3), (4, 4), (5, 5), (10, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007bac) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(3, 3), (4, 4), (5, 5), (9, 55), (10, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007bb1) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(3, 3), (4, 4), (5, 5), (9, 55), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007bb9) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.exec (n := 59) (ρ' := [(3, 3), (4, 4), (5, 5), (9, 55), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007bbe) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 60) (RestInside.out (n := 60) f4 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 61) (ρ' := [(3, 3), (4, 4), (5, 5), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007bc6) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 62) (RestInside.exec (n := 62) (ρ' := [(3, 3), (4, 4), (5, 5), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007bcb) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f6 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(3, 3), (4, 4), (5, 5), (8, 63), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007bd0) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f7 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(3, 3), (4, 4), (5, 5), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007bd8) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.exec (n := 67) (ρ' := [(3, 3), (4, 4), (5, 5), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007bdd) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 68) (RestInside.out (n := 68) f9 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 69) (ρ' := [(3, 3), (4, 4), (5, 5), (7, 68), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007be2) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 70) (RestInside.out (n := 70) f10 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 71) (ρ' := [(3, 3), (4, 4), (5, 5), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007bea) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 72) (RestInside.exec (n := 72) (ρ' := [(3, 3), (4, 4), (5, 5), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007bef) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f12 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(3, 3), (4, 4), (5, 5), (6, 73), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007bf4) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f13 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007bfc) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.exec (n := 77) (ρ' := [(3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c01) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 78) (RestInside.out (n := 78) f15 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 79) (ρ' := [(2, 78), (3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c06) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 80) (RestInside.out (n := 80) f16 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 81) (ρ' := [(2, 80), (3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c0e) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 82) (RestInside.exec (n := 82) (ρ' := [(2, 80), (3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c13) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 83) (RestInside.out (n := 83) f18 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 84) (ρ' := [(1, 83), (2, 80), (3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c18) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 85) (RestInside.out (n := 85) f19 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 86) (ρ' := [(1, 85), (2, 80), (3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c20) f19 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l107ba7_1 code

theorem block_l107ba7 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l107ba7 :=
  Rest.liftedBlock (rest_l107ba7 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l107ba7 x hx)

theorem rest_l107c41 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30007c41 bytes_l107c41) (entryMap (live .l107c41))
      3 0x30007c41 bytes_l107c41 b_l107c41 := by
  have f0 : InstrSpec 0x30007c41 [0xBE, 0x08, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30007c41) (movR32Imm32Effect 0x30007c41 5 6 0x8)
      [] [] [.reg 6, .rip] :=
    (movR32Imm32Effect_footprint 0x30007c41 5 6 0x8).toInstrSpec (mov_r32_imm32_effect_step 0x30007c41 0xbe (by decide) 0x8) pre_rip
  have f1 : InstrSpec 0x30007c46 [0x48, 0x8D, 0x7C, 0x24, 0x08] (fun s => s.RIP = 0x30007c46) (leaR64Effect 0x30007c46 7 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (leaR64Effect_footprint 0x30007c46 7 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (lea_r64_effect_step 0x30007c46 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) pre_rip
  have f2 : InstrSpec 0x30007c4b [0xE8, 0x40, 0x92, 0xFF, 0xFF] (PushPre 0x30007c4b 5) (callEffect (fun _ => 0x30000e90) 0x30007c50)
      [.gpr 4] [] [.reg 4, .rip] :=
    (callEffect_footprint 0x30007c4b 0x30000e90 0x30007c50).toInstrSpec (call_rel32_effect_step 0x30007c4b 0xffff9240 (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(3, 3), (4, 4), (5, 5), (6, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c46) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(3, 3), (4, 4), (5, 5), (6, 53), (7, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c4b) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(3, 3), (4, 57), (5, 5), (6, 53), (7, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30000e90) f2 (fun _ _ => rfl) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 59) (by decide) (by decide) rfl rfl

theorem block_l107c41 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l107c41 :=
  Rest.liftedBlock (rest_l107c41 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l107c41 x hx)

theorem rest_l107c50_6 [Bindings] (code : CodeMap) :
    Rest (n := 283) code lifted (codeRange 0x30007c50 bytes_l107c50) [(0, 276), (1, 187), (2, 267), (3, 216), (4, 4), (5, 5), (6, 272), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]
      17 0x30007e48 bytes_l107c50_6 b_l107c50_6 := by
  have f120 : InstrSpec 0x30007e48 [0x48, 0x8B, 0x94, 0x24, 0x88, 0x00, 0x00, 0x00] (LoadPre 0x30007e48 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x30007e48 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30007e48 2 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 4] [] [.reg 2, .rip] :=
    (movR64M64Effect_footprint 0x30007e48 2 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (mov_r64_m64_effect_step 0x30007e48 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f121 : InstrSpec 0x30007e50 [0x4C, 0x31, 0xEA] (fun s => s.RIP = 0x30007e50) (xorR64R64Effect 0x30007e50 2 13)
      [.gpr 2, .gpr 13] [] [.reg 2, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007e50 2 13).toInstrSpec (xor_r64_r64_effect_step 0x30007e50 0x4c 0xea (by decide) (by decide)) pre_rip
  have f122 : InstrSpec 0x30007e53 [0x4C, 0x31, 0xEE] (fun s => s.RIP = 0x30007e53) (xorR64R64Effect 0x30007e53 6 13)
      [.gpr 6, .gpr 13] [] [.reg 6, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007e53 6 13).toInstrSpec (xor_r64_r64_effect_step 0x30007e53 0x4c 0xee (by decide) (by decide)) pre_rip
  have f123 : InstrSpec 0x30007e56 [0x48, 0x89, 0xD0] (fun s => s.RIP = 0x30007e56) (movR64R64Effect 0x30007e56 0 2)
      [.gpr 2] [] [.reg 0, .rip] :=
    (movR64R64Effect_footprint 0x30007e56 0 2).toInstrSpec (mov_r64_r64_effect_step 0x30007e56 0x48 0xd0 (by decide) (by decide)) pre_rip
  have f124 : InstrSpec 0x30007e59 [0x48, 0xC1, 0xC0, 0x20] (fun s => s.RIP = 0x30007e59) (rolR64Effect 0x30007e59 4 0 32)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007e59 4 0 32).toInstrSpec (rol_r64_imm8_effect_step 0x30007e59 0x48 0xc0 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f125 : InstrSpec 0x30007e5d [0x48, 0x33, 0x84, 0xEC, 0x08, 0x02, 0x00, 0x00] (LoadPre 0x30007e5d (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x208)) s (0x30007e5d + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30007e5d 0 (.sib 4 (some 5) 3 (.d32 0x208)))
      [.gpr 0, .gpr 4, .gpr 5] [] [.reg 0, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30007e5d 0 (.sib 4 (some 5) 3 (.d32 0x208))).toInstrSpec (xor_r64_m64_effect_step 0x30007e5d 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x208)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f126 : InstrSpec 0x30007e65 [0x48, 0x31, 0xC6] (fun s => s.RIP = 0x30007e65) (xorR64R64Effect 0x30007e65 6 0)
      [.gpr 6, .gpr 0] [] [.reg 6, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007e65 6 0).toInstrSpec (xor_r64_r64_effect_step 0x30007e65 0x48 0xc6 (by decide) (by decide)) pre_rip
  have f127 : InstrSpec 0x30007e68 [0x48, 0x89, 0x74, 0x24, 0x38] (StorePre 0x30007e68 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x30007e68 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007e68 6 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007e68 6 (.sib 4 none 0 (.d8 0x38))).toInstrSpec (mov_m64_r64_effect_step 0x30007e68 0x48 (by decide) 6 (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f128 : InstrSpec 0x30007e6d [0x48, 0x31, 0xCA] (fun s => s.RIP = 0x30007e6d) (xorR64R64Effect 0x30007e6d 2 1)
      [.gpr 2, .gpr 1] [] [.reg 2, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007e6d 2 1).toInstrSpec (xor_r64_r64_effect_step 0x30007e6d 0x48 0xca (by decide) (by decide)) pre_rip
  have f129 : InstrSpec 0x30007e70 [0x49, 0xC1, 0xC6, 0x20] (fun s => s.RIP = 0x30007e70) (rolR64Effect 0x30007e70 4 14 32)
      [.gpr 14, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 14, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007e70 4 14 32).toInstrSpec (rol_r64_imm8_effect_step 0x30007e70 0x49 0xc6 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f130 : InstrSpec 0x30007e74 [0x4C, 0x33, 0xB4, 0xEC, 0x10, 0x02, 0x00, 0x00] (LoadPre 0x30007e74 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x210)) s (0x30007e74 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30007e74 14 (.sib 4 (some 5) 3 (.d32 0x210)))
      [.gpr 14, .gpr 4, .gpr 5] [] [.reg 14, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30007e74 14 (.sib 4 (some 5) 3 (.d32 0x210))).toInstrSpec (xor_r64_m64_effect_step 0x30007e74 0x4c (by decide) 6 (.sib 4 (some 5) 3 (.d32 0x210)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f131 : InstrSpec 0x30007e7c [0x4C, 0x31, 0xF2] (fun s => s.RIP = 0x30007e7c) (xorR64R64Effect 0x30007e7c 2 14)
      [.gpr 2, .gpr 14] [] [.reg 2, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007e7c 2 14).toInstrSpec (xor_r64_r64_effect_step 0x30007e7c 0x4c 0xf2 (by decide) (by decide)) pre_rip
  have f132 : InstrSpec 0x30007e7f [0x48, 0x89, 0x54, 0x24, 0x40] (StorePre 0x30007e7f 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x30007e7f + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007e7f 2 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007e7f 2 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (mov_m64_r64_effect_step 0x30007e7f 0x48 (by decide) 2 (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f133 : InstrSpec 0x30007e84 [0xBE, 0x08, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30007e84) (movR32Imm32Effect 0x30007e84 5 6 0x8)
      [] [] [.reg 6, .rip] :=
    (movR32Imm32Effect_footprint 0x30007e84 5 6 0x8).toInstrSpec (mov_r32_imm32_effect_step 0x30007e84 0xbe (by decide) 0x8) pre_rip
  have f134 : InstrSpec 0x30007e89 [0x48, 0x8D, 0x5C, 0x24, 0x08] (fun s => s.RIP = 0x30007e89) (leaR64Effect 0x30007e89 3 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (leaR64Effect_footprint 0x30007e89 3 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (lea_r64_effect_step 0x30007e89 0x48 (by decide) 3 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) pre_rip
  have f135 : InstrSpec 0x30007e8e [0x48, 0x89, 0xDF] (fun s => s.RIP = 0x30007e8e) (movR64R64Effect 0x30007e8e 7 3)
      [.gpr 3] [] [.reg 7, .rip] :=
    (movR64R64Effect_footprint 0x30007e8e 7 3).toInstrSpec (mov_r64_r64_effect_step 0x30007e8e 0x48 0xdf (by decide) (by decide)) pre_rip
  have f136 : InstrSpec 0x30007e91 [0xE8, 0xFA, 0x8F, 0xFF, 0xFF] (PushPre 0x30007e91 5) (callEffect (fun _ => 0x30000e90) 0x30007e96)
      [.gpr 4] [] [.reg 4, .rip] :=
    (callEffect_footprint 0x30007e91 0x30000e90 0x30007e96).toInstrSpec (call_rel32_effect_step 0x30007e91 0xffff8ffa (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 283) (RestInside.out (n := 283) f120 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 284) (ρ' := [(0, 276), (1, 187), (2, 283), (3, 216), (4, 4), (5, 5), (6, 272), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e50) f120 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 285) (RestInside.out (n := 285) f121 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 286) (ρ' := [(0, 276), (1, 187), (2, 285), (3, 216), (4, 4), (5, 5), (6, 272), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e53) f121 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 287) (RestInside.out (n := 287) f122 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 288) (ρ' := [(0, 276), (1, 187), (2, 285), (3, 216), (4, 4), (5, 5), (6, 287), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e56) f122 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 289) (RestInside.out (n := 289) f123 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 290) (ρ' := [(0, 289), (1, 187), (2, 285), (3, 216), (4, 4), (5, 5), (6, 287), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e59) f123 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 291) (RestInside.out (n := 291) f124 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 292) (ρ' := [(0, 291), (1, 187), (2, 285), (3, 216), (4, 4), (5, 5), (6, 287), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e5d) f124 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 293) (RestInside.out (n := 293) f125 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 294) (ρ' := [(0, 293), (1, 187), (2, 285), (3, 216), (4, 4), (5, 5), (6, 287), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e65) f125 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 295) (RestInside.out (n := 295) f126 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 296) (ρ' := [(0, 293), (1, 187), (2, 285), (3, 216), (4, 4), (5, 5), (6, 295), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e68) f126 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 297) (RestInside.exec (n := 297) (ρ' := [(0, 293), (1, 187), (2, 285), (3, 216), (4, 4), (5, 5), (6, 295), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e6d) f127 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 298) (RestInside.out (n := 298) f128 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 299) (ρ' := [(0, 293), (1, 187), (2, 298), (3, 216), (4, 4), (5, 5), (6, 295), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e70) f128 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 300) (RestInside.out (n := 300) f129 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 301) (ρ' := [(0, 293), (1, 187), (2, 298), (3, 216), (4, 4), (5, 5), (6, 295), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 300), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e74) f129 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 302) (RestInside.out (n := 302) f130 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 303) (ρ' := [(0, 293), (1, 187), (2, 298), (3, 216), (4, 4), (5, 5), (6, 295), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 302), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e7c) f130 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 304) (RestInside.out (n := 304) f131 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 305) (ρ' := [(0, 293), (1, 187), (2, 304), (3, 216), (4, 4), (5, 5), (6, 295), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 302), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e7f) f131 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 306) (RestInside.exec (n := 306) (ρ' := [(0, 293), (1, 187), (2, 304), (3, 216), (4, 4), (5, 5), (6, 295), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 302), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e84) f132 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 307) (RestInside.out (n := 307) f133 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 308) (ρ' := [(0, 293), (1, 187), (2, 304), (3, 216), (4, 4), (5, 5), (6, 307), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 302), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e89) f133 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 309) (RestInside.out (n := 309) f134 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 310) (ρ' := [(0, 293), (1, 187), (2, 304), (3, 309), (4, 4), (5, 5), (6, 307), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 302), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e8e) f134 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 311) (RestInside.out (n := 311) f135 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 312) (ρ' := [(0, 293), (1, 187), (2, 304), (3, 309), (4, 4), (5, 5), (6, 307), (7, 311), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 302), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e91) f135 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 313) (RestInside.out (n := 313) f136 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 314) (ρ' := [(0, 293), (1, 187), (2, 304), (3, 309), (4, 313), (5, 5), (6, 307), (7, 311), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 302), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30000e90) f136 (fun _ _ => rfl) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 315) (by decide) (by decide) rfl rfl

theorem rest_l107c50_5 [Bindings] (code : CodeMap) :
    Rest (n := 246) code lifted (codeRange 0x30007c50 bytes_l107c50) [(0, 238), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 244), (8, 212), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]
      37 0x30007dee bytes_l107c50_5 b_l107c50_5 := by
  have f100 : InstrSpec 0x30007dee [0x4C, 0x8B, 0x44, 0x24, 0x78] (LoadPre 0x30007dee (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x30007dee + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007dee 8 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 4] [] [.reg 8, .rip] :=
    (movR64M64Effect_footprint 0x30007dee 8 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (mov_r64_m64_effect_step 0x30007dee 0x4c (by decide) 0 (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f101 : InstrSpec 0x30007df3 [0x49, 0x31, 0xD0] (fun s => s.RIP = 0x30007df3) (xorR64R64Effect 0x30007df3 8 2)
      [.gpr 8, .gpr 2] [] [.reg 8, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007df3 8 2).toInstrSpec (xor_r64_r64_effect_step 0x30007df3 0x49 0xd0 (by decide) (by decide)) pre_rip
  have f102 : InstrSpec 0x30007df6 [0x48, 0x89, 0x7C, 0x24, 0x20] (StorePre 0x30007df6 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x30007df6 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007df6 7 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 7, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007df6 7 (.sib 4 none 0 (.d8 0x20))).toInstrSpec (mov_m64_r64_effect_step 0x30007df6 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f103 : InstrSpec 0x30007dfb [0x4C, 0x89, 0xC0] (fun s => s.RIP = 0x30007dfb) (movR64R64Effect 0x30007dfb 0 8)
      [.gpr 8] [] [.reg 0, .rip] :=
    (movR64R64Effect_footprint 0x30007dfb 0 8).toInstrSpec (mov_r64_r64_effect_step 0x30007dfb 0x4c 0xc0 (by decide) (by decide)) pre_rip
  have f104 : InstrSpec 0x30007dfe [0x48, 0xC1, 0xC0, 0x20] (fun s => s.RIP = 0x30007dfe) (rolR64Effect 0x30007dfe 4 0 32)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007dfe 4 0 32).toInstrSpec (rol_r64_imm8_effect_step 0x30007dfe 0x48 0xc0 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f105 : InstrSpec 0x30007e02 [0x48, 0x31, 0xD6] (fun s => s.RIP = 0x30007e02) (xorR64R64Effect 0x30007e02 6 2)
      [.gpr 6, .gpr 2] [] [.reg 6, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007e02 6 2).toInstrSpec (xor_r64_r64_effect_step 0x30007e02 0x48 0xd6 (by decide) (by decide)) pre_rip
  have f106 : InstrSpec 0x30007e05 [0x48, 0x33, 0x84, 0xEC, 0xF8, 0x01, 0x00, 0x00] (LoadPre 0x30007e05 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1f8)) s (0x30007e05 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30007e05 0 (.sib 4 (some 5) 3 (.d32 0x1f8)))
      [.gpr 0, .gpr 4, .gpr 5] [] [.reg 0, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30007e05 0 (.sib 4 (some 5) 3 (.d32 0x1f8))).toInstrSpec (xor_r64_m64_effect_step 0x30007e05 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x1f8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f107 : InstrSpec 0x30007e0d [0x4C, 0x31, 0xF6] (fun s => s.RIP = 0x30007e0d) (xorR64R64Effect 0x30007e0d 6 14)
      [.gpr 6, .gpr 14] [] [.reg 6, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007e0d 6 14).toInstrSpec (xor_r64_r64_effect_step 0x30007e0d 0x4c 0xf6 (by decide) (by decide)) pre_rip
  have f108 : InstrSpec 0x30007e10 [0x48, 0x31, 0xC6] (fun s => s.RIP = 0x30007e10) (xorR64R64Effect 0x30007e10 6 0)
      [.gpr 6, .gpr 0] [] [.reg 6, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007e10 6 0).toInstrSpec (xor_r64_r64_effect_step 0x30007e10 0x48 0xc6 (by decide) (by decide)) pre_rip
  have f109 : InstrSpec 0x30007e13 [0x48, 0x8B, 0x94, 0x24, 0x80, 0x00, 0x00, 0x00] (LoadPre 0x30007e13 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x30007e13 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30007e13 2 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 4] [] [.reg 2, .rip] :=
    (movR64M64Effect_footprint 0x30007e13 2 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (mov_r64_m64_effect_step 0x30007e13 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f110 : InstrSpec 0x30007e1b [0x48, 0x8B, 0xBC, 0x24, 0x90, 0x00, 0x00, 0x00] (LoadPre 0x30007e1b (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s (0x30007e1b + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30007e1b 7 (.sib 4 none 0 (.d32 0x90)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (movR64M64Effect_footprint 0x30007e1b 7 (.sib 4 none 0 (.d32 0x90))).toInstrSpec (mov_r64_m64_effect_step 0x30007e1b 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f111 : InstrSpec 0x30007e23 [0x48, 0x31, 0xFA] (fun s => s.RIP = 0x30007e23) (xorR64R64Effect 0x30007e23 2 7)
      [.gpr 2, .gpr 7] [] [.reg 2, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007e23 2 7).toInstrSpec (xor_r64_r64_effect_step 0x30007e23 0x48 0xfa (by decide) (by decide)) pre_rip
  have f112 : InstrSpec 0x30007e26 [0x48, 0x89, 0x74, 0x24, 0x28] (StorePre 0x30007e26 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x30007e26 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007e26 6 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007e26 6 (.sib 4 none 0 (.d8 0x28))).toInstrSpec (mov_m64_r64_effect_step 0x30007e26 0x48 (by decide) 6 (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f113 : InstrSpec 0x30007e2b [0x48, 0x89, 0xD0] (fun s => s.RIP = 0x30007e2b) (movR64R64Effect 0x30007e2b 0 2)
      [.gpr 2] [] [.reg 0, .rip] :=
    (movR64R64Effect_footprint 0x30007e2b 0 2).toInstrSpec (mov_r64_r64_effect_step 0x30007e2b 0x48 0xd0 (by decide) (by decide)) pre_rip
  have f114 : InstrSpec 0x30007e2e [0x48, 0x89, 0xD6] (fun s => s.RIP = 0x30007e2e) (movR64R64Effect 0x30007e2e 6 2)
      [.gpr 2] [] [.reg 6, .rip] :=
    (movR64R64Effect_footprint 0x30007e2e 6 2).toInstrSpec (mov_r64_r64_effect_step 0x30007e2e 0x48 0xd6 (by decide) (by decide)) pre_rip
  have f115 : InstrSpec 0x30007e31 [0x48, 0xC1, 0xC0, 0x20] (fun s => s.RIP = 0x30007e31) (rolR64Effect 0x30007e31 4 0 32)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007e31 4 0 32).toInstrSpec (rol_r64_imm8_effect_step 0x30007e31 0x48 0xc0 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f116 : InstrSpec 0x30007e35 [0x48, 0x33, 0x84, 0xEC, 0x00, 0x02, 0x00, 0x00] (LoadPre 0x30007e35 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x200)) s (0x30007e35 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30007e35 0 (.sib 4 (some 5) 3 (.d32 0x200)))
      [.gpr 0, .gpr 4, .gpr 5] [] [.reg 0, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30007e35 0 (.sib 4 (some 5) 3 (.d32 0x200))).toInstrSpec (xor_r64_m64_effect_step 0x30007e35 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x200)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f117 : InstrSpec 0x30007e3d [0x49, 0x31, 0xF8] (fun s => s.RIP = 0x30007e3d) (xorR64R64Effect 0x30007e3d 8 7)
      [.gpr 8, .gpr 7] [] [.reg 8, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007e3d 8 7).toInstrSpec (xor_r64_r64_effect_step 0x30007e3d 0x49 0xf8 (by decide) (by decide)) pre_rip
  have f118 : InstrSpec 0x30007e40 [0x49, 0x31, 0xC0] (fun s => s.RIP = 0x30007e40) (xorR64R64Effect 0x30007e40 8 0)
      [.gpr 8, .gpr 0] [] [.reg 8, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007e40 8 0).toInstrSpec (xor_r64_r64_effect_step 0x30007e40 0x49 0xc0 (by decide) (by decide)) pre_rip
  have f119 : InstrSpec 0x30007e43 [0x4C, 0x89, 0x44, 0x24, 0x30] (StorePre 0x30007e43 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x30007e43 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007e43 8 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 8, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007e43 8 (.sib 4 none 0 (.d8 0x30))).toInstrSpec (mov_m64_r64_effect_step 0x30007e43 0x4c (by decide) 0 (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 246) (RestInside.out (n := 246) f100 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 247) (ρ' := [(0, 238), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 244), (8, 246), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007df3) f100 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 248) (RestInside.out (n := 248) f101 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 249) (ρ' := [(0, 238), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 244), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007df6) f101 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 250) (RestInside.exec (n := 250) (ρ' := [(0, 238), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 244), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007dfb) f102 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 251) (RestInside.out (n := 251) f103 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 252) (ρ' := [(0, 251), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 244), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007dfe) f103 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 253) (RestInside.out (n := 253) f104 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 254) (ρ' := [(0, 253), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 244), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e02) f104 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 255) (RestInside.out (n := 255) f105 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 256) (ρ' := [(0, 253), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 255), (7, 244), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e05) f105 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 257) (RestInside.out (n := 257) f106 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 258) (ρ' := [(0, 257), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 255), (7, 244), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e0d) f106 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 259) (RestInside.out (n := 259) f107 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 260) (ρ' := [(0, 257), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 259), (7, 244), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e10) f107 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 261) (RestInside.out (n := 261) f108 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 262) (ρ' := [(0, 257), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 261), (7, 244), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e13) f108 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 263) (RestInside.out (n := 263) f109 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 264) (ρ' := [(0, 257), (1, 187), (2, 263), (3, 216), (4, 4), (5, 5), (6, 261), (7, 244), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e1b) f109 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 265) (RestInside.out (n := 265) f110 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 266) (ρ' := [(0, 257), (1, 187), (2, 263), (3, 216), (4, 4), (5, 5), (6, 261), (7, 265), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e23) f110 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 267) (RestInside.out (n := 267) f111 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 268) (ρ' := [(0, 257), (1, 187), (2, 267), (3, 216), (4, 4), (5, 5), (6, 261), (7, 265), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e26) f111 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 269) (RestInside.exec (n := 269) (ρ' := [(0, 257), (1, 187), (2, 267), (3, 216), (4, 4), (5, 5), (6, 261), (7, 265), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e2b) f112 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 270) (RestInside.out (n := 270) f113 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 271) (ρ' := [(0, 270), (1, 187), (2, 267), (3, 216), (4, 4), (5, 5), (6, 261), (7, 265), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e2e) f113 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 272) (RestInside.out (n := 272) f114 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 273) (ρ' := [(0, 270), (1, 187), (2, 267), (3, 216), (4, 4), (5, 5), (6, 272), (7, 265), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e31) f114 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 274) (RestInside.out (n := 274) f115 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 275) (ρ' := [(0, 274), (1, 187), (2, 267), (3, 216), (4, 4), (5, 5), (6, 272), (7, 265), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e35) f115 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 276) (RestInside.out (n := 276) f116 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 277) (ρ' := [(0, 276), (1, 187), (2, 267), (3, 216), (4, 4), (5, 5), (6, 272), (7, 265), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e3d) f116 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 278) (RestInside.out (n := 278) f117 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 279) (ρ' := [(0, 276), (1, 187), (2, 267), (3, 216), (4, 4), (5, 5), (6, 272), (7, 265), (8, 278), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e40) f117 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 280) (RestInside.out (n := 280) f118 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 281) (ρ' := [(0, 276), (1, 187), (2, 267), (3, 216), (4, 4), (5, 5), (6, 272), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e43) f118 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 282) (RestInside.exec (n := 282) (ρ' := [(0, 276), (1, 187), (2, 267), (3, 216), (4, 4), (5, 5), (6, 272), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e48) f119 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l107c50_6 code

theorem rest_l107c50_4 [Bindings] (code : CodeMap) :
    Rest (n := 208) code lifted (codeRange 0x30007c50 bytes_l107c50) [(0, 111), (1, 187), (2, 138), (3, 206), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 201), (10, 197), (11, 204), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]
      57 0x30007d9c bytes_l107c50_4 b_l107c50_4 := by
  have f80 : InstrSpec 0x30007d9c [0x4D, 0x89, 0xD8] (fun s => s.RIP = 0x30007d9c) (movR64R64Effect 0x30007d9c 8 11)
      [.gpr 11] [] [.reg 8, .rip] :=
    (movR64R64Effect_footprint 0x30007d9c 8 11).toInstrSpec (mov_r64_r64_effect_step 0x30007d9c 0x4d 0xd8 (by decide) (by decide)) pre_rip
  have f81 : InstrSpec 0x30007d9f [0x49, 0xC1, 0xC0, 0x20] (fun s => s.RIP = 0x30007d9f) (rolR64Effect 0x30007d9f 4 8 32)
      [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 8, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007d9f 4 8 32).toInstrSpec (rol_r64_imm8_effect_step 0x30007d9f 0x49 0xc0 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f82 : InstrSpec 0x30007da3 [0x4C, 0x33, 0x84, 0xEC, 0xE0, 0x01, 0x00, 0x00] (LoadPre 0x30007da3 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1e0)) s (0x30007da3 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30007da3 8 (.sib 4 (some 5) 3 (.d32 0x1e0)))
      [.gpr 8, .gpr 4, .gpr 5] [] [.reg 8, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30007da3 8 (.sib 4 (some 5) 3 (.d32 0x1e0))).toInstrSpec (xor_r64_m64_effect_step 0x30007da3 0x4c (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x1e0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f83 : InstrSpec 0x30007dab [0x4C, 0x31, 0xF3] (fun s => s.RIP = 0x30007dab) (xorR64R64Effect 0x30007dab 3 14)
      [.gpr 3, .gpr 14] [] [.reg 3, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007dab 3 14).toInstrSpec (xor_r64_r64_effect_step 0x30007dab 0x4c 0xf3 (by decide) (by decide)) pre_rip
  have f84 : InstrSpec 0x30007dae [0x4C, 0x31, 0xC3] (fun s => s.RIP = 0x30007dae) (xorR64R64Effect 0x30007dae 3 8)
      [.gpr 3, .gpr 8] [] [.reg 3, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007dae 3 8).toInstrSpec (xor_r64_r64_effect_step 0x30007dae 0x4c 0xc3 (by decide) (by decide)) pre_rip
  have f85 : InstrSpec 0x30007db1 [0x48, 0x89, 0x5C, 0x24, 0x10] (StorePre 0x30007db1 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x30007db1 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007db1 3 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 3, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007db1 3 (.sib 4 none 0 (.d8 0x10))).toInstrSpec (mov_m64_r64_effect_step 0x30007db1 0x48 (by decide) 3 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f86 : InstrSpec 0x30007db6 [0x48, 0x31, 0xC7] (fun s => s.RIP = 0x30007db6) (xorR64R64Effect 0x30007db6 7 0)
      [.gpr 7, .gpr 0] [] [.reg 7, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007db6 7 0).toInstrSpec (xor_r64_r64_effect_step 0x30007db6 0x48 0xc7 (by decide) (by decide)) pre_rip
  have f87 : InstrSpec 0x30007db9 [0x49, 0x31, 0xC3] (fun s => s.RIP = 0x30007db9) (xorR64R64Effect 0x30007db9 11 0)
      [.gpr 11, .gpr 0] [] [.reg 11, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007db9 11 0).toInstrSpec (xor_r64_r64_effect_step 0x30007db9 0x49 0xc3 (by decide) (by decide)) pre_rip
  have f88 : InstrSpec 0x30007dbc [0x48, 0x89, 0xF8] (fun s => s.RIP = 0x30007dbc) (movR64R64Effect 0x30007dbc 0 7)
      [.gpr 7] [] [.reg 0, .rip] :=
    (movR64R64Effect_footprint 0x30007dbc 0 7).toInstrSpec (mov_r64_r64_effect_step 0x30007dbc 0x48 0xf8 (by decide) (by decide)) pre_rip
  have f89 : InstrSpec 0x30007dbf [0x48, 0xC1, 0xC0, 0x20] (fun s => s.RIP = 0x30007dbf) (rolR64Effect 0x30007dbf 4 0 32)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007dbf 4 0 32).toInstrSpec (rol_r64_imm8_effect_step 0x30007dbf 0x48 0xc0 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f90 : InstrSpec 0x30007dc3 [0x48, 0x33, 0x84, 0xEC, 0xE8, 0x01, 0x00, 0x00] (LoadPre 0x30007dc3 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1e8)) s (0x30007dc3 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30007dc3 0 (.sib 4 (some 5) 3 (.d32 0x1e8)))
      [.gpr 0, .gpr 4, .gpr 5] [] [.reg 0, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30007dc3 0 (.sib 4 (some 5) 3 (.d32 0x1e8))).toInstrSpec (xor_r64_m64_effect_step 0x30007dc3 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x1e8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f91 : InstrSpec 0x30007dcb [0x49, 0x31, 0xC3] (fun s => s.RIP = 0x30007dcb) (xorR64R64Effect 0x30007dcb 11 0)
      [.gpr 11, .gpr 0] [] [.reg 11, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007dcb 11 0).toInstrSpec (xor_r64_r64_effect_step 0x30007dcb 0x49 0xc3 (by decide) (by decide)) pre_rip
  have f92 : InstrSpec 0x30007dce [0x4C, 0x31, 0xFE] (fun s => s.RIP = 0x30007dce) (xorR64R64Effect 0x30007dce 6 15)
      [.gpr 6, .gpr 15] [] [.reg 6, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007dce 6 15).toInstrSpec (xor_r64_r64_effect_step 0x30007dce 0x4c 0xfe (by decide) (by decide)) pre_rip
  have f93 : InstrSpec 0x30007dd1 [0x4C, 0x89, 0x5C, 0x24, 0x18] (StorePre 0x30007dd1 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x30007dd1 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007dd1 11 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 11, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007dd1 11 (.sib 4 none 0 (.d8 0x18))).toInstrSpec (mov_m64_r64_effect_step 0x30007dd1 0x4c (by decide) 3 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f94 : InstrSpec 0x30007dd6 [0x48, 0x89, 0xF0] (fun s => s.RIP = 0x30007dd6) (movR64R64Effect 0x30007dd6 0 6)
      [.gpr 6] [] [.reg 0, .rip] :=
    (movR64R64Effect_footprint 0x30007dd6 0 6).toInstrSpec (mov_r64_r64_effect_step 0x30007dd6 0x48 0xf0 (by decide) (by decide)) pre_rip
  have f95 : InstrSpec 0x30007dd9 [0x48, 0xC1, 0xC0, 0x20] (fun s => s.RIP = 0x30007dd9) (rolR64Effect 0x30007dd9 4 0 32)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007dd9 4 0 32).toInstrSpec (rol_r64_imm8_effect_step 0x30007dd9 0x48 0xc0 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f96 : InstrSpec 0x30007ddd [0x48, 0x33, 0x84, 0xEC, 0xF0, 0x01, 0x00, 0x00] (LoadPre 0x30007ddd (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1f0)) s (0x30007ddd + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30007ddd 0 (.sib 4 (some 5) 3 (.d32 0x1f0)))
      [.gpr 0, .gpr 4, .gpr 5] [] [.reg 0, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30007ddd 0 (.sib 4 (some 5) 3 (.d32 0x1f0))).toInstrSpec (xor_r64_m64_effect_step 0x30007ddd 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x1f0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f97 : InstrSpec 0x30007de5 [0x4C, 0x31, 0xFF] (fun s => s.RIP = 0x30007de5) (xorR64R64Effect 0x30007de5 7 15)
      [.gpr 7, .gpr 15] [] [.reg 7, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007de5 7 15).toInstrSpec (xor_r64_r64_effect_step 0x30007de5 0x4c 0xff (by decide) (by decide)) pre_rip
  have f98 : InstrSpec 0x30007de8 [0x4C, 0x31, 0xF7] (fun s => s.RIP = 0x30007de8) (xorR64R64Effect 0x30007de8 7 14)
      [.gpr 7, .gpr 14] [] [.reg 7, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007de8 7 14).toInstrSpec (xor_r64_r64_effect_step 0x30007de8 0x4c 0xf7 (by decide) (by decide)) pre_rip
  have f99 : InstrSpec 0x30007deb [0x48, 0x31, 0xC7] (fun s => s.RIP = 0x30007deb) (xorR64R64Effect 0x30007deb 7 0)
      [.gpr 7, .gpr 0] [] [.reg 7, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007deb 7 0).toInstrSpec (xor_r64_r64_effect_step 0x30007deb 0x48 0xc7 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 208) (RestInside.out (n := 208) f80 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 209) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 206), (4, 4), (5, 5), (6, 59), (7, 57), (8, 208), (9, 201), (10, 197), (11, 204), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d9f) f80 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 210) (RestInside.out (n := 210) f81 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 211) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 206), (4, 4), (5, 5), (6, 59), (7, 57), (8, 210), (9, 201), (10, 197), (11, 204), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007da3) f81 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 212) (RestInside.out (n := 212) f82 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 213) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 206), (4, 4), (5, 5), (6, 59), (7, 57), (8, 212), (9, 201), (10, 197), (11, 204), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007dab) f82 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 214) (RestInside.out (n := 214) f83 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 215) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 214), (4, 4), (5, 5), (6, 59), (7, 57), (8, 212), (9, 201), (10, 197), (11, 204), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007dae) f83 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 216) (RestInside.out (n := 216) f84 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 217) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 59), (7, 57), (8, 212), (9, 201), (10, 197), (11, 204), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007db1) f84 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 218) (RestInside.exec (n := 218) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 59), (7, 57), (8, 212), (9, 201), (10, 197), (11, 204), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007db6) f85 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 219) (RestInside.out (n := 219) f86 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 220) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 59), (7, 219), (8, 212), (9, 201), (10, 197), (11, 204), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007db9) f86 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 221) (RestInside.out (n := 221) f87 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 222) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 59), (7, 219), (8, 212), (9, 201), (10, 197), (11, 221), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007dbc) f87 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 223) (RestInside.out (n := 223) f88 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 224) (ρ' := [(0, 223), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 59), (7, 219), (8, 212), (9, 201), (10, 197), (11, 221), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007dbf) f88 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 225) (RestInside.out (n := 225) f89 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 226) (ρ' := [(0, 225), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 59), (7, 219), (8, 212), (9, 201), (10, 197), (11, 221), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007dc3) f89 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 227) (RestInside.out (n := 227) f90 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 228) (ρ' := [(0, 227), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 59), (7, 219), (8, 212), (9, 201), (10, 197), (11, 221), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007dcb) f90 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 229) (RestInside.out (n := 229) f91 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 230) (ρ' := [(0, 227), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 59), (7, 219), (8, 212), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007dce) f91 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 231) (RestInside.out (n := 231) f92 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 232) (ρ' := [(0, 227), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 219), (8, 212), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007dd1) f92 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 233) (RestInside.exec (n := 233) (ρ' := [(0, 227), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 219), (8, 212), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007dd6) f93 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 234) (RestInside.out (n := 234) f94 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 235) (ρ' := [(0, 234), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 219), (8, 212), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007dd9) f94 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 236) (RestInside.out (n := 236) f95 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 237) (ρ' := [(0, 236), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 219), (8, 212), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ddd) f95 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 238) (RestInside.out (n := 238) f96 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 239) (ρ' := [(0, 238), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 219), (8, 212), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007de5) f96 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 240) (RestInside.out (n := 240) f97 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 241) (ρ' := [(0, 238), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 240), (8, 212), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007de8) f97 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 242) (RestInside.out (n := 242) f98 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 243) (ρ' := [(0, 238), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 242), (8, 212), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007deb) f98 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 244) (RestInside.out (n := 244) f99 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 245) (ρ' := [(0, 238), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 244), (8, 212), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007dee) f99 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l107c50_5 code

theorem rest_l107c50_3 [Bindings] (code : CodeMap) :
    Rest (n := 169) code lifted (codeRange 0x30007c50 bytes_l107c50) [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 161), (11, 55), (12, 156), (13, 167), (14, 163), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]
      77 0x30007d46 bytes_l107c50_3 b_l107c50_3 := by
  have f60 : InstrSpec 0x30007d46 [0x4C, 0x8B, 0x74, 0x24, 0x40] (LoadPre 0x30007d46 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x30007d46 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007d46 14 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 4] [] [.reg 14, .rip] :=
    (movR64M64Effect_footprint 0x30007d46 14 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (mov_r64_m64_effect_step 0x30007d46 0x4c (by decide) 6 (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f61 : InstrSpec 0x30007d4b [0x4D, 0x89, 0xF2] (fun s => s.RIP = 0x30007d4b) (movR64R64Effect 0x30007d4b 10 14)
      [.gpr 14] [] [.reg 10, .rip] :=
    (movR64R64Effect_footprint 0x30007d4b 10 14).toInstrSpec (mov_r64_r64_effect_step 0x30007d4b 0x4d 0xf2 (by decide) (by decide)) pre_rip
  have f62 : InstrSpec 0x30007d4e [0x49, 0xC1, 0xC2, 0x28] (fun s => s.RIP = 0x30007d4e) (rolR64Effect 0x30007d4e 4 10 40)
      [.gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007d4e 4 10 40).toInstrSpec (rol_r64_imm8_effect_step 0x30007d4e 0x49 0xc2 0x28 (by decide) (by decide) (by decide)) pre_rip
  have f63 : InstrSpec 0x30007d52 [0x48, 0xB9, 0xFF, 0x00, 0xFF, 0x00, 0xFF, 0x00, 0xFF, 0x00] (fun s => s.RIP = 0x30007d52) (movR64Imm64Effect 0x30007d52 1 0xff00ff00ff00ff)
      [] [] [.reg 1, .rip] :=
    (movR64Imm64Effect_footprint 0x30007d52 1 0xff00ff00ff00ff).toInstrSpec (mov_r64_imm64_effect_step 0x30007d52 0x48 0xb9 (by decide) (by decide) 0xff00ff00ff00ff) pre_rip
  have f64 : InstrSpec 0x30007d5c [0x49, 0x21, 0xCA] (fun s => s.RIP = 0x30007d5c) (andR64R64Effect 0x30007d5c 10 1)
      [.gpr 10, .gpr 1] [] [.reg 10, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30007d5c 10 1).toInstrSpec (and_r64_r64_effect_step 0x30007d5c 0x49 0xca (by decide) (by decide)) pre_rip
  have f65 : InstrSpec 0x30007d5f [0x4C, 0x89, 0xF1] (fun s => s.RIP = 0x30007d5f) (movR64R64Effect 0x30007d5f 1 14)
      [.gpr 14] [] [.reg 1, .rip] :=
    (movR64R64Effect_footprint 0x30007d5f 1 14).toInstrSpec (mov_r64_r64_effect_step 0x30007d5f 0x4c 0xf1 (by decide) (by decide)) pre_rip
  have f66 : InstrSpec 0x30007d62 [0x48, 0xC1, 0xC1, 0x38] (fun s => s.RIP = 0x30007d62) (rolR64Effect 0x30007d62 4 1 56)
      [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 1, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007d62 4 1 56).toInstrSpec (rol_r64_imm8_effect_step 0x30007d62 0x48 0xc1 0x38 (by decide) (by decide) (by decide)) pre_rip
  have f67 : InstrSpec 0x30007d66 [0x49, 0xBC, 0x00, 0xFF, 0x00, 0xFF, 0x00, 0xFF, 0x00, 0xFF] (fun s => s.RIP = 0x30007d66) (movR64Imm64Effect 0x30007d66 12 0xff00ff00ff00ff00)
      [] [] [.reg 12, .rip] :=
    (movR64Imm64Effect_footprint 0x30007d66 12 0xff00ff00ff00ff00).toInstrSpec (mov_r64_imm64_effect_step 0x30007d66 0x49 0xbc (by decide) (by decide) 0xff00ff00ff00ff00) pre_rip
  have f68 : InstrSpec 0x30007d70 [0x4C, 0x21, 0xE1] (fun s => s.RIP = 0x30007d70) (andR64R64Effect 0x30007d70 1 12)
      [.gpr 1, .gpr 12] [] [.reg 1, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30007d70 1 12).toInstrSpec (and_r64_r64_effect_step 0x30007d70 0x4c 0xe1 (by decide) (by decide)) pre_rip
  have f69 : InstrSpec 0x30007d73 [0x4C, 0x09, 0xD1] (fun s => s.RIP = 0x30007d73) (orR64R64Effect 0x30007d73 1 10)
      [.gpr 1, .gpr 10] [] [.reg 1, .flags, .rip] :=
    (orR64R64Effect_footprint 0x30007d73 1 10).toInstrSpec (or_r64_r64_effect_step 0x30007d73 0x4c 0xd1 (by decide) (by decide)) pre_rip
  have f70 : InstrSpec 0x30007d76 [0x4C, 0x31, 0xCB] (fun s => s.RIP = 0x30007d76) (xorR64R64Effect 0x30007d76 3 9)
      [.gpr 3, .gpr 9] [] [.reg 3, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007d76 3 9).toInstrSpec (xor_r64_r64_effect_step 0x30007d76 0x4c 0xcb (by decide) (by decide)) pre_rip
  have f71 : InstrSpec 0x30007d79 [0x49, 0x31, 0xCE] (fun s => s.RIP = 0x30007d79) (xorR64R64Effect 0x30007d79 14 1)
      [.gpr 14, .gpr 1] [] [.reg 14, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007d79 14 1).toInstrSpec (xor_r64_r64_effect_step 0x30007d79 0x49 0xce (by decide) (by decide)) pre_rip
  have f72 : InstrSpec 0x30007d7c [0x49, 0x89, 0xDA] (fun s => s.RIP = 0x30007d7c) (movR64R64Effect 0x30007d7c 10 3)
      [.gpr 3] [] [.reg 10, .rip] :=
    (movR64R64Effect_footprint 0x30007d7c 10 3).toInstrSpec (mov_r64_r64_effect_step 0x30007d7c 0x49 0xda (by decide) (by decide)) pre_rip
  have f73 : InstrSpec 0x30007d7f [0x49, 0xC1, 0xC2, 0x20] (fun s => s.RIP = 0x30007d7f) (rolR64Effect 0x30007d7f 4 10 32)
      [.gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007d7f 4 10 32).toInstrSpec (rol_r64_imm8_effect_step 0x30007d7f 0x49 0xc2 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f74 : InstrSpec 0x30007d83 [0x4C, 0x33, 0x94, 0xEC, 0xD8, 0x01, 0x00, 0x00] (LoadPre 0x30007d83 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1d8)) s (0x30007d83 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30007d83 10 (.sib 4 (some 5) 3 (.d32 0x1d8)))
      [.gpr 10, .gpr 4, .gpr 5] [] [.reg 10, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30007d83 10 (.sib 4 (some 5) 3 (.d32 0x1d8))).toInstrSpec (xor_r64_m64_effect_step 0x30007d83 0x4c (by decide) 2 (.sib 4 (some 5) 3 (.d32 0x1d8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f75 : InstrSpec 0x30007d8b [0x4D, 0x31, 0xF1] (fun s => s.RIP = 0x30007d8b) (xorR64R64Effect 0x30007d8b 9 14)
      [.gpr 9, .gpr 14] [] [.reg 9, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007d8b 9 14).toInstrSpec (xor_r64_r64_effect_step 0x30007d8b 0x4d 0xf1 (by decide) (by decide)) pre_rip
  have f76 : InstrSpec 0x30007d8e [0x4D, 0x31, 0xD1] (fun s => s.RIP = 0x30007d8e) (xorR64R64Effect 0x30007d8e 9 10)
      [.gpr 9, .gpr 10] [] [.reg 9, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007d8e 9 10).toInstrSpec (xor_r64_r64_effect_step 0x30007d8e 0x4d 0xd1 (by decide) (by decide)) pre_rip
  have f77 : InstrSpec 0x30007d91 [0x4C, 0x89, 0x4C, 0x24, 0x08] (StorePre 0x30007d91 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x30007d91 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007d91 9 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 9, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007d91 9 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (mov_m64_r64_effect_step 0x30007d91 0x4c (by decide) 1 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f78 : InstrSpec 0x30007d96 [0x4D, 0x31, 0xC3] (fun s => s.RIP = 0x30007d96) (xorR64R64Effect 0x30007d96 11 8)
      [.gpr 11, .gpr 8] [] [.reg 11, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007d96 11 8).toInstrSpec (xor_r64_r64_effect_step 0x30007d96 0x4d 0xc3 (by decide) (by decide)) pre_rip
  have f79 : InstrSpec 0x30007d99 [0x4C, 0x31, 0xC3] (fun s => s.RIP = 0x30007d99) (xorR64R64Effect 0x30007d99 3 8)
      [.gpr 3, .gpr 8] [] [.reg 3, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007d99 3 8).toInstrSpec (xor_r64_r64_effect_step 0x30007d99 0x4c 0xc3 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 169) (RestInside.out (n := 169) f60 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 170) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 161), (11, 55), (12, 156), (13, 167), (14, 169), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d4b) f60 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 171) (RestInside.out (n := 171) f61 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 172) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 171), (11, 55), (12, 156), (13, 167), (14, 169), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d4e) f61 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 173) (RestInside.out (n := 173) f62 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 174) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 173), (11, 55), (12, 156), (13, 167), (14, 169), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d52) f62 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 175) (RestInside.out (n := 175) f63 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 176) (ρ' := [(0, 111), (1, 175), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 173), (11, 55), (12, 156), (13, 167), (14, 169), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d5c) f63 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 177) (RestInside.out (n := 177) f64 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 178) (ρ' := [(0, 111), (1, 175), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 177), (11, 55), (12, 156), (13, 167), (14, 169), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d5f) f64 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 179) (RestInside.out (n := 179) f65 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 180) (ρ' := [(0, 111), (1, 179), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 177), (11, 55), (12, 156), (13, 167), (14, 169), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d62) f65 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 181) (RestInside.out (n := 181) f66 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 182) (ρ' := [(0, 111), (1, 181), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 177), (11, 55), (12, 156), (13, 167), (14, 169), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d66) f66 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 183) (RestInside.out (n := 183) f67 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 184) (ρ' := [(0, 111), (1, 181), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 177), (11, 55), (12, 183), (13, 167), (14, 169), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d70) f67 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 185) (RestInside.out (n := 185) f68 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 186) (ρ' := [(0, 111), (1, 185), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 177), (11, 55), (12, 183), (13, 167), (14, 169), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d73) f68 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 187) (RestInside.out (n := 187) f69 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 188) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 177), (11, 55), (12, 183), (13, 167), (14, 169), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d76) f69 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 189) (RestInside.out (n := 189) f70 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 190) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 189), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 177), (11, 55), (12, 183), (13, 167), (14, 169), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d79) f70 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 191) (RestInside.out (n := 191) f71 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 192) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 189), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 177), (11, 55), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d7c) f71 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 193) (RestInside.out (n := 193) f72 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 194) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 189), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 193), (11, 55), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d7f) f72 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 195) (RestInside.out (n := 195) f73 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 196) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 189), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 195), (11, 55), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d83) f73 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 197) (RestInside.out (n := 197) f74 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 198) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 189), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 197), (11, 55), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d8b) f74 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 199) (RestInside.out (n := 199) f75 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 200) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 189), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 199), (10, 197), (11, 55), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d8e) f75 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 201) (RestInside.out (n := 201) f76 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 202) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 189), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 201), (10, 197), (11, 55), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d91) f76 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 203) (RestInside.exec (n := 203) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 189), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 201), (10, 197), (11, 55), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d96) f77 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 204) (RestInside.out (n := 204) f78 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 205) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 189), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 201), (10, 197), (11, 204), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d99) f78 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 206) (RestInside.out (n := 206) f79 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 207) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 206), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 201), (10, 197), (11, 204), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d9c) f79 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l107c50_4 code

theorem rest_l107c50_2 [Bindings] (code : CodeMap) :
    Rest (n := 132) code lifted (codeRange 0x30007c50 bytes_l107c50) [(0, 111), (1, 79), (2, 127), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 130), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]
      97 0x30007cef bytes_l107c50_2 b_l107c50_2 := by
  have f40 : InstrSpec 0x30007cef [0x4D, 0x21, 0xEA] (fun s => s.RIP = 0x30007cef) (andR64R64Effect 0x30007cef 10 13)
      [.gpr 10, .gpr 13] [] [.reg 10, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30007cef 10 13).toInstrSpec (and_r64_r64_effect_step 0x30007cef 0x4d 0xea (by decide) (by decide)) pre_rip
  have f41 : InstrSpec 0x30007cf2 [0x48, 0xC1, 0xC2, 0x38] (fun s => s.RIP = 0x30007cf2) (rolR64Effect 0x30007cf2 4 2 56)
      [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007cf2 4 2 56).toInstrSpec (rol_r64_imm8_effect_step 0x30007cf2 0x48 0xc2 0x38 (by decide) (by decide) (by decide)) pre_rip
  have f42 : InstrSpec 0x30007cf6 [0x48, 0x21, 0xCA] (fun s => s.RIP = 0x30007cf6) (andR64R64Effect 0x30007cf6 2 1)
      [.gpr 2, .gpr 1] [] [.reg 2, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30007cf6 2 1).toInstrSpec (and_r64_r64_effect_step 0x30007cf6 0x48 0xca (by decide) (by decide)) pre_rip
  have f43 : InstrSpec 0x30007cf9 [0x4C, 0x09, 0xD2] (fun s => s.RIP = 0x30007cf9) (orR64R64Effect 0x30007cf9 2 10)
      [.gpr 2, .gpr 10] [] [.reg 2, .flags, .rip] :=
    (orR64R64Effect_footprint 0x30007cf9 2 10).toInstrSpec (or_r64_r64_effect_step 0x30007cf9 0x4c 0xd2 (by decide) (by decide)) pre_rip
  have f44 : InstrSpec 0x30007cfc [0x4C, 0x89, 0xA4, 0x24, 0x80, 0x00, 0x00, 0x00] (StorePre 0x30007cfc 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x30007cfc + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x30007cfc 12 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 12, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007cfc 12 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (mov_m64_r64_effect_step 0x30007cfc 0x4c (by decide) 4 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f45 : InstrSpec 0x30007d04 [0x4D, 0x89, 0xE2] (fun s => s.RIP = 0x30007d04) (movR64R64Effect 0x30007d04 10 12)
      [.gpr 12] [] [.reg 10, .rip] :=
    (movR64R64Effect_footprint 0x30007d04 10 12).toInstrSpec (mov_r64_r64_effect_step 0x30007d04 0x4d 0xe2 (by decide) (by decide)) pre_rip
  have f46 : InstrSpec 0x30007d07 [0x49, 0xC1, 0xC2, 0x28] (fun s => s.RIP = 0x30007d07) (rolR64Effect 0x30007d07 4 10 40)
      [.gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007d07 4 10 40).toInstrSpec (rol_r64_imm8_effect_step 0x30007d07 0x49 0xc2 0x28 (by decide) (by decide) (by decide)) pre_rip
  have f47 : InstrSpec 0x30007d0b [0x4D, 0x21, 0xEA] (fun s => s.RIP = 0x30007d0b) (andR64R64Effect 0x30007d0b 10 13)
      [.gpr 10, .gpr 13] [] [.reg 10, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30007d0b 10 13).toInstrSpec (and_r64_r64_effect_step 0x30007d0b 0x4d 0xea (by decide) (by decide)) pre_rip
  have f48 : InstrSpec 0x30007d0e [0x49, 0xC1, 0xC4, 0x38] (fun s => s.RIP = 0x30007d0e) (rolR64Effect 0x30007d0e 4 12 56)
      [.gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 12, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007d0e 4 12 56).toInstrSpec (rol_r64_imm8_effect_step 0x30007d0e 0x49 0xc4 0x38 (by decide) (by decide) (by decide)) pre_rip
  have f49 : InstrSpec 0x30007d12 [0x49, 0x21, 0xCC] (fun s => s.RIP = 0x30007d12) (andR64R64Effect 0x30007d12 12 1)
      [.gpr 12, .gpr 1] [] [.reg 12, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30007d12 12 1).toInstrSpec (and_r64_r64_effect_step 0x30007d12 0x49 0xcc (by decide) (by decide)) pre_rip
  have f50 : InstrSpec 0x30007d15 [0x4D, 0x89, 0xF5] (fun s => s.RIP = 0x30007d15) (movR64R64Effect 0x30007d15 13 14)
      [.gpr 14] [] [.reg 13, .rip] :=
    (movR64R64Effect_footprint 0x30007d15 13 14).toInstrSpec (mov_r64_r64_effect_step 0x30007d15 0x4d 0xf5 (by decide) (by decide)) pre_rip
  have f51 : InstrSpec 0x30007d18 [0x4C, 0x89, 0xB4, 0x24, 0x88, 0x00, 0x00, 0x00] (StorePre 0x30007d18 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x30007d18 + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x30007d18 14 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 14, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007d18 14 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (mov_m64_r64_effect_step 0x30007d18 0x4c (by decide) 6 (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f52 : InstrSpec 0x30007d20 [0x49, 0xC1, 0xC6, 0x28] (fun s => s.RIP = 0x30007d20) (rolR64Effect 0x30007d20 4 14 40)
      [.gpr 14, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 14, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007d20 4 14 40).toInstrSpec (rol_r64_imm8_effect_step 0x30007d20 0x49 0xc6 0x28 (by decide) (by decide) (by decide)) pre_rip
  have f53 : InstrSpec 0x30007d24 [0x4D, 0x09, 0xD4] (fun s => s.RIP = 0x30007d24) (orR64R64Effect 0x30007d24 12 10)
      [.gpr 12, .gpr 10] [] [.reg 12, .flags, .rip] :=
    (orR64R64Effect_footprint 0x30007d24 12 10).toInstrSpec (or_r64_r64_effect_step 0x30007d24 0x4d 0xd4 (by decide) (by decide)) pre_rip
  have f54 : InstrSpec 0x30007d27 [0x4C, 0x89, 0xA4, 0x24, 0x90, 0x00, 0x00, 0x00] (StorePre 0x30007d27 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s (0x30007d27 + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x30007d27 12 (.sib 4 none 0 (.d32 0x90)))
      [.gpr 12, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007d27 12 (.sib 4 none 0 (.d32 0x90))).toInstrSpec (mov_m64_r64_effect_step 0x30007d27 0x4c (by decide) 4 (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f55 : InstrSpec 0x30007d2f [0x49, 0xC1, 0xC5, 0x38] (fun s => s.RIP = 0x30007d2f) (rolR64Effect 0x30007d2f 4 13 56)
      [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 13, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007d2f 4 13 56).toInstrSpec (rol_r64_imm8_effect_step 0x30007d2f 0x49 0xc5 0x38 (by decide) (by decide) (by decide)) pre_rip
  have f56 : InstrSpec 0x30007d33 [0x49, 0xBA, 0xFF, 0x00, 0xFF, 0x00, 0xFF, 0x00, 0xFF, 0x00] (fun s => s.RIP = 0x30007d33) (movR64Imm64Effect 0x30007d33 10 0xff00ff00ff00ff)
      [] [] [.reg 10, .rip] :=
    (movR64Imm64Effect_footprint 0x30007d33 10 0xff00ff00ff00ff).toInstrSpec (mov_r64_imm64_effect_step 0x30007d33 0x49 0xba (by decide) (by decide) 0xff00ff00ff00ff) pre_rip
  have f57 : InstrSpec 0x30007d3d [0x4D, 0x21, 0xD6] (fun s => s.RIP = 0x30007d3d) (andR64R64Effect 0x30007d3d 14 10)
      [.gpr 14, .gpr 10] [] [.reg 14, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30007d3d 14 10).toInstrSpec (and_r64_r64_effect_step 0x30007d3d 0x4d 0xd6 (by decide) (by decide)) pre_rip
  have f58 : InstrSpec 0x30007d40 [0x49, 0x21, 0xCD] (fun s => s.RIP = 0x30007d40) (andR64R64Effect 0x30007d40 13 1)
      [.gpr 13, .gpr 1] [] [.reg 13, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30007d40 13 1).toInstrSpec (and_r64_r64_effect_step 0x30007d40 0x49 0xcd (by decide) (by decide)) pre_rip
  have f59 : InstrSpec 0x30007d43 [0x4D, 0x09, 0xF5] (fun s => s.RIP = 0x30007d43) (orR64R64Effect 0x30007d43 13 14)
      [.gpr 13, .gpr 14] [] [.reg 13, .flags, .rip] :=
    (orR64R64Effect_footprint 0x30007d43 13 14).toInstrSpec (or_r64_r64_effect_step 0x30007d43 0x4d 0xf5 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 132) (RestInside.out (n := 132) f40 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 133) (ρ' := [(0, 111), (1, 79), (2, 127), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 132), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007cf2) f40 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 134) (RestInside.out (n := 134) f41 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 135) (ρ' := [(0, 111), (1, 79), (2, 134), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 132), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007cf6) f41 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 136) (RestInside.out (n := 136) f42 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 137) (ρ' := [(0, 111), (1, 79), (2, 136), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 132), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007cf9) f42 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 138) (RestInside.out (n := 138) f43 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 139) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 132), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007cfc) f43 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 140) (RestInside.exec (n := 140) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 132), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d04) f44 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 141) (RestInside.out (n := 141) f45 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 142) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 141), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d07) f45 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 143) (RestInside.out (n := 143) f46 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 144) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 143), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d0b) f46 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 145) (RestInside.out (n := 145) f47 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 146) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 145), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d0e) f47 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 147) (RestInside.out (n := 147) f48 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 148) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 145), (11, 55), (12, 147), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d12) f48 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 149) (RestInside.out (n := 149) f49 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 150) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 145), (11, 55), (12, 149), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d15) f49 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 151) (RestInside.out (n := 151) f50 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 152) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 145), (11, 55), (12, 149), (13, 151), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d18) f50 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 153) (RestInside.exec (n := 153) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 145), (11, 55), (12, 149), (13, 151), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d20) f51 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 154) (RestInside.out (n := 154) f52 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 155) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 145), (11, 55), (12, 149), (13, 151), (14, 154), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d24) f52 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 156) (RestInside.out (n := 156) f53 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 157) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 145), (11, 55), (12, 156), (13, 151), (14, 154), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d27) f53 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 158) (RestInside.exec (n := 158) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 145), (11, 55), (12, 156), (13, 151), (14, 154), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d2f) f54 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 159) (RestInside.out (n := 159) f55 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 160) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 145), (11, 55), (12, 156), (13, 159), (14, 154), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d33) f55 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 161) (RestInside.out (n := 161) f56 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 162) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 161), (11, 55), (12, 156), (13, 159), (14, 154), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d3d) f56 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 163) (RestInside.out (n := 163) f57 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 164) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 161), (11, 55), (12, 156), (13, 159), (14, 163), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d40) f57 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 165) (RestInside.out (n := 165) f58 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 166) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 161), (11, 55), (12, 156), (13, 165), (14, 163), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d43) f58 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 167) (RestInside.out (n := 167) f59 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 168) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 161), (11, 55), (12, 156), (13, 167), (14, 163), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007d46) f59 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l107c50_3 code

theorem rest_l107c50_1 [Bindings] (code : CodeMap) :
    Rest (n := 93) code lifted (codeRange 0x30007c50 bytes_l107c50) [(0, 89), (1, 79), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 91), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]
      117 0x30007cab bytes_l107c50_1 b_l107c50_1 := by
  have f20 : InstrSpec 0x30007cab [0x49, 0xC1, 0xC0, 0x38] (fun s => s.RIP = 0x30007cab) (rolR64Effect 0x30007cab 4 8 56)
      [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 8, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007cab 4 8 56).toInstrSpec (rol_r64_imm8_effect_step 0x30007cab 0x49 0xc0 0x38 (by decide) (by decide) (by decide)) pre_rip
  have f21 : InstrSpec 0x30007caf [0x49, 0x21, 0xC8] (fun s => s.RIP = 0x30007caf) (andR64R64Effect 0x30007caf 8 1)
      [.gpr 8, .gpr 1] [] [.reg 8, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30007caf 8 1).toInstrSpec (and_r64_r64_effect_step 0x30007caf 0x49 0xc8 (by decide) (by decide)) pre_rip
  have f22 : InstrSpec 0x30007cb2 [0x48, 0x89, 0xFA] (fun s => s.RIP = 0x30007cb2) (movR64R64Effect 0x30007cb2 2 7)
      [.gpr 7] [] [.reg 2, .rip] :=
    (movR64R64Effect_footprint 0x30007cb2 2 7).toInstrSpec (mov_r64_r64_effect_step 0x30007cb2 0x48 0xfa (by decide) (by decide)) pre_rip
  have f23 : InstrSpec 0x30007cb5 [0x48, 0xC1, 0xC2, 0x28] (fun s => s.RIP = 0x30007cb5) (rolR64Effect 0x30007cb5 4 2 40)
      [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007cb5 4 2 40).toInstrSpec (rol_r64_imm8_effect_step 0x30007cb5 0x48 0xc2 0x28 (by decide) (by decide) (by decide)) pre_rip
  have f24 : InstrSpec 0x30007cb9 [0x49, 0x09, 0xC0] (fun s => s.RIP = 0x30007cb9) (orR64R64Effect 0x30007cb9 8 0)
      [.gpr 8, .gpr 0] [] [.reg 8, .flags, .rip] :=
    (orR64R64Effect_footprint 0x30007cb9 8 0).toInstrSpec (or_r64_r64_effect_step 0x30007cb9 0x49 0xc0 (by decide) (by decide)) pre_rip
  have f25 : InstrSpec 0x30007cbc [0x48, 0x89, 0xF8] (fun s => s.RIP = 0x30007cbc) (movR64R64Effect 0x30007cbc 0 7)
      [.gpr 7] [] [.reg 0, .rip] :=
    (movR64R64Effect_footprint 0x30007cbc 0 7).toInstrSpec (mov_r64_r64_effect_step 0x30007cbc 0x48 0xf8 (by decide) (by decide)) pre_rip
  have f26 : InstrSpec 0x30007cbf [0x48, 0xC1, 0xC0, 0x38] (fun s => s.RIP = 0x30007cbf) (rolR64Effect 0x30007cbf 4 0 56)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007cbf 4 0 56).toInstrSpec (rol_r64_imm8_effect_step 0x30007cbf 0x48 0xc0 0x38 (by decide) (by decide) (by decide)) pre_rip
  have f27 : InstrSpec 0x30007cc3 [0x4C, 0x21, 0xEA] (fun s => s.RIP = 0x30007cc3) (andR64R64Effect 0x30007cc3 2 13)
      [.gpr 2, .gpr 13] [] [.reg 2, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30007cc3 2 13).toInstrSpec (and_r64_r64_effect_step 0x30007cc3 0x4c 0xea (by decide) (by decide)) pre_rip
  have f28 : InstrSpec 0x30007cc6 [0x48, 0x21, 0xC8] (fun s => s.RIP = 0x30007cc6) (andR64R64Effect 0x30007cc6 0 1)
      [.gpr 0, .gpr 1] [] [.reg 0, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30007cc6 0 1).toInstrSpec (and_r64_r64_effect_step 0x30007cc6 0x48 0xc8 (by decide) (by decide)) pre_rip
  have f29 : InstrSpec 0x30007cc9 [0x48, 0x09, 0xD0] (fun s => s.RIP = 0x30007cc9) (orR64R64Effect 0x30007cc9 0 2)
      [.gpr 0, .gpr 2] [] [.reg 0, .flags, .rip] :=
    (orR64R64Effect_footprint 0x30007cc9 0 2).toInstrSpec (or_r64_r64_effect_step 0x30007cc9 0x48 0xd0 (by decide) (by decide)) pre_rip
  have f30 : InstrSpec 0x30007ccc [0x48, 0x89, 0xF2] (fun s => s.RIP = 0x30007ccc) (movR64R64Effect 0x30007ccc 2 6)
      [.gpr 6] [] [.reg 2, .rip] :=
    (movR64R64Effect_footprint 0x30007ccc 2 6).toInstrSpec (mov_r64_r64_effect_step 0x30007ccc 0x48 0xf2 (by decide) (by decide)) pre_rip
  have f31 : InstrSpec 0x30007ccf [0x48, 0xC1, 0xC2, 0x28] (fun s => s.RIP = 0x30007ccf) (rolR64Effect 0x30007ccf 4 2 40)
      [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007ccf 4 2 40).toInstrSpec (rol_r64_imm8_effect_step 0x30007ccf 0x48 0xc2 0x28 (by decide) (by decide) (by decide)) pre_rip
  have f32 : InstrSpec 0x30007cd3 [0x4C, 0x21, 0xEA] (fun s => s.RIP = 0x30007cd3) (andR64R64Effect 0x30007cd3 2 13)
      [.gpr 2, .gpr 13] [] [.reg 2, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30007cd3 2 13).toInstrSpec (and_r64_r64_effect_step 0x30007cd3 0x4c 0xea (by decide) (by decide)) pre_rip
  have f33 : InstrSpec 0x30007cd6 [0x49, 0x89, 0xF7] (fun s => s.RIP = 0x30007cd6) (movR64R64Effect 0x30007cd6 15 6)
      [.gpr 6] [] [.reg 15, .rip] :=
    (movR64R64Effect_footprint 0x30007cd6 15 6).toInstrSpec (mov_r64_r64_effect_step 0x30007cd6 0x49 0xf7 (by decide) (by decide)) pre_rip
  have f34 : InstrSpec 0x30007cd9 [0x49, 0xC1, 0xC7, 0x38] (fun s => s.RIP = 0x30007cd9) (rolR64Effect 0x30007cd9 4 15 56)
      [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 15, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007cd9 4 15 56).toInstrSpec (rol_r64_imm8_effect_step 0x30007cd9 0x49 0xc7 0x38 (by decide) (by decide) (by decide)) pre_rip
  have f35 : InstrSpec 0x30007cdd [0x49, 0x21, 0xCF] (fun s => s.RIP = 0x30007cdd) (andR64R64Effect 0x30007cdd 15 1)
      [.gpr 15, .gpr 1] [] [.reg 15, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30007cdd 15 1).toInstrSpec (and_r64_r64_effect_step 0x30007cdd 0x49 0xcf (by decide) (by decide)) pre_rip
  have f36 : InstrSpec 0x30007ce0 [0x49, 0x09, 0xD7] (fun s => s.RIP = 0x30007ce0) (orR64R64Effect 0x30007ce0 15 2)
      [.gpr 15, .gpr 2] [] [.reg 15, .flags, .rip] :=
    (orR64R64Effect_footprint 0x30007ce0 15 2).toInstrSpec (or_r64_r64_effect_step 0x30007ce0 0x49 0xd7 (by decide) (by decide)) pre_rip
  have f37 : InstrSpec 0x30007ce3 [0x4C, 0x89, 0xD2] (fun s => s.RIP = 0x30007ce3) (movR64R64Effect 0x30007ce3 2 10)
      [.gpr 10] [] [.reg 2, .rip] :=
    (movR64R64Effect_footprint 0x30007ce3 2 10).toInstrSpec (mov_r64_r64_effect_step 0x30007ce3 0x4c 0xd2 (by decide) (by decide)) pre_rip
  have f38 : InstrSpec 0x30007ce6 [0x4C, 0x89, 0x54, 0x24, 0x78] (StorePre 0x30007ce6 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x30007ce6 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007ce6 10 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 10, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007ce6 10 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (mov_m64_r64_effect_step 0x30007ce6 0x4c (by decide) 2 (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f39 : InstrSpec 0x30007ceb [0x49, 0xC1, 0xC2, 0x28] (fun s => s.RIP = 0x30007ceb) (rolR64Effect 0x30007ceb 4 10 40)
      [.gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007ceb 4 10 40).toInstrSpec (rol_r64_imm8_effect_step 0x30007ceb 0x49 0xc2 0x28 (by decide) (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 93) (RestInside.out (n := 93) f20 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 94) (ρ' := [(0, 89), (1, 79), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 93), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007caf) f20 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 95) (RestInside.out (n := 95) f21 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 96) (ρ' := [(0, 89), (1, 79), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 95), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007cb2) f21 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 97) (RestInside.out (n := 97) f22 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 98) (ρ' := [(0, 89), (1, 79), (2, 97), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 95), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007cb5) f22 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 99) (RestInside.out (n := 99) f23 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 100) (ρ' := [(0, 89), (1, 79), (2, 99), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 95), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007cb9) f23 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 101) (RestInside.out (n := 101) f24 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 102) (ρ' := [(0, 89), (1, 79), (2, 99), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007cbc) f24 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 103) (RestInside.out (n := 103) f25 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 104) (ρ' := [(0, 103), (1, 79), (2, 99), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007cbf) f25 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 105) (RestInside.out (n := 105) f26 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 106) (ρ' := [(0, 105), (1, 79), (2, 99), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007cc3) f26 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 107) (RestInside.out (n := 107) f27 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 108) (ρ' := [(0, 105), (1, 79), (2, 107), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007cc6) f27 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 109) (RestInside.out (n := 109) f28 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 110) (ρ' := [(0, 109), (1, 79), (2, 107), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007cc9) f28 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 111) (RestInside.out (n := 111) f29 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 112) (ρ' := [(0, 111), (1, 79), (2, 107), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ccc) f29 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 113) (RestInside.out (n := 113) f30 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 114) (ρ' := [(0, 111), (1, 79), (2, 113), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ccf) f30 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 115) (RestInside.out (n := 115) f31 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 116) (ρ' := [(0, 111), (1, 79), (2, 115), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007cd3) f31 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 117) (RestInside.out (n := 117) f32 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 118) (ρ' := [(0, 111), (1, 79), (2, 117), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007cd6) f32 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 119) (RestInside.out (n := 119) f33 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 120) (ρ' := [(0, 111), (1, 79), (2, 117), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (15, 119), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007cd9) f33 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 121) (RestInside.out (n := 121) f34 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 122) (ρ' := [(0, 111), (1, 79), (2, 117), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (15, 121), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007cdd) f34 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 123) (RestInside.out (n := 123) f35 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 124) (ρ' := [(0, 111), (1, 79), (2, 117), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ce0) f35 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 125) (RestInside.out (n := 125) f36 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 126) (ρ' := [(0, 111), (1, 79), (2, 117), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ce3) f36 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 127) (RestInside.out (n := 127) f37 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 128) (ρ' := [(0, 111), (1, 79), (2, 127), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ce6) f37 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 129) (RestInside.exec (n := 129) (ρ' := [(0, 111), (1, 79), (2, 127), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ceb) f38 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 130) (RestInside.out (n := 130) f39 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 131) (ρ' := [(0, 111), (1, 79), (2, 127), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 130), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007cef) f39 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l107c50_2 code

theorem rest_l107c50 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30007c50 bytes_l107c50) (entryMap (live .l107c50))
      137 0x30007c50 bytes_l107c50 b_l107c50 := by
  have f0 : InstrSpec 0x30007c50 [0x48, 0x8B, 0x5C, 0x24, 0x08] (LoadPre 0x30007c50 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x30007c50 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007c50 3 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (movR64M64Effect_footprint 0x30007c50 3 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (mov_r64_m64_effect_step 0x30007c50 0x48 (by decide) 3 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x30007c55 [0x4C, 0x8B, 0x5C, 0x24, 0x10] (LoadPre 0x30007c55 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x30007c55 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007c55 11 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 4] [] [.reg 11, .rip] :=
    (movR64M64Effect_footprint 0x30007c55 11 (.sib 4 none 0 (.d8 0x10))).toInstrSpec (mov_r64_m64_effect_step 0x30007c55 0x4c (by decide) 3 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f2 : InstrSpec 0x30007c5a [0x48, 0x8B, 0x7C, 0x24, 0x18] (LoadPre 0x30007c5a (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x30007c5a + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007c5a 7 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (movR64M64Effect_footprint 0x30007c5a 7 (.sib 4 none 0 (.d8 0x18))).toInstrSpec (mov_r64_m64_effect_step 0x30007c5a 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x30007c5f [0x48, 0x8B, 0x74, 0x24, 0x20] (LoadPre 0x30007c5f (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x30007c5f + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007c5f 6 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movR64M64Effect_footprint 0x30007c5f 6 (.sib 4 none 0 (.d8 0x20))).toInstrSpec (mov_r64_m64_effect_step 0x30007c5f 0x48 (by decide) 6 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f4 : InstrSpec 0x30007c64 [0x4C, 0x8B, 0x54, 0x24, 0x28] (LoadPre 0x30007c64 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x30007c64 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007c64 10 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 4] [] [.reg 10, .rip] :=
    (movR64M64Effect_footprint 0x30007c64 10 (.sib 4 none 0 (.d8 0x28))).toInstrSpec (mov_r64_m64_effect_step 0x30007c64 0x4c (by decide) 2 (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x30007c69 [0x4C, 0x8B, 0x64, 0x24, 0x30] (LoadPre 0x30007c69 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x30007c69 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007c69 12 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 4] [] [.reg 12, .rip] :=
    (movR64M64Effect_footprint 0x30007c69 12 (.sib 4 none 0 (.d8 0x30))).toInstrSpec (mov_r64_m64_effect_step 0x30007c69 0x4c (by decide) 4 (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f6 : InstrSpec 0x30007c6e [0x4C, 0x8B, 0x74, 0x24, 0x38] (LoadPre 0x30007c6e (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x30007c6e + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007c6e 14 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 4] [] [.reg 14, .rip] :=
    (movR64M64Effect_footprint 0x30007c6e 14 (.sib 4 none 0 (.d8 0x38))).toInstrSpec (mov_r64_m64_effect_step 0x30007c6e 0x4c (by decide) 6 (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f7 : InstrSpec 0x30007c73 [0x48, 0x89, 0xD8] (fun s => s.RIP = 0x30007c73) (movR64R64Effect 0x30007c73 0 3)
      [.gpr 3] [] [.reg 0, .rip] :=
    (movR64R64Effect_footprint 0x30007c73 0 3).toInstrSpec (mov_r64_r64_effect_step 0x30007c73 0x48 0xd8 (by decide) (by decide)) pre_rip
  have f8 : InstrSpec 0x30007c76 [0x48, 0xC1, 0xC0, 0x28] (fun s => s.RIP = 0x30007c76) (rolR64Effect 0x30007c76 4 0 40)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007c76 4 0 40).toInstrSpec (rol_r64_imm8_effect_step 0x30007c76 0x48 0xc0 0x28 (by decide) (by decide) (by decide)) pre_rip
  have f9 : InstrSpec 0x30007c7a [0x49, 0xBD, 0xFF, 0x00, 0xFF, 0x00, 0xFF, 0x00, 0xFF, 0x00] (fun s => s.RIP = 0x30007c7a) (movR64Imm64Effect 0x30007c7a 13 0xff00ff00ff00ff)
      [] [] [.reg 13, .rip] :=
    (movR64Imm64Effect_footprint 0x30007c7a 13 0xff00ff00ff00ff).toInstrSpec (mov_r64_imm64_effect_step 0x30007c7a 0x49 0xbd (by decide) (by decide) 0xff00ff00ff00ff) pre_rip
  have f10 : InstrSpec 0x30007c84 [0x4C, 0x21, 0xE8] (fun s => s.RIP = 0x30007c84) (andR64R64Effect 0x30007c84 0 13)
      [.gpr 0, .gpr 13] [] [.reg 0, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30007c84 0 13).toInstrSpec (and_r64_r64_effect_step 0x30007c84 0x4c 0xe8 (by decide) (by decide)) pre_rip
  have f11 : InstrSpec 0x30007c87 [0x49, 0x89, 0xD9] (fun s => s.RIP = 0x30007c87) (movR64R64Effect 0x30007c87 9 3)
      [.gpr 3] [] [.reg 9, .rip] :=
    (movR64R64Effect_footprint 0x30007c87 9 3).toInstrSpec (mov_r64_r64_effect_step 0x30007c87 0x49 0xd9 (by decide) (by decide)) pre_rip
  have f12 : InstrSpec 0x30007c8a [0x49, 0xC1, 0xC1, 0x38] (fun s => s.RIP = 0x30007c8a) (rolR64Effect 0x30007c8a 4 9 56)
      [.gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 9, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007c8a 4 9 56).toInstrSpec (rol_r64_imm8_effect_step 0x30007c8a 0x49 0xc1 0x38 (by decide) (by decide) (by decide)) pre_rip
  have f13 : InstrSpec 0x30007c8e [0x48, 0xB9, 0x00, 0xFF, 0x00, 0xFF, 0x00, 0xFF, 0x00, 0xFF] (fun s => s.RIP = 0x30007c8e) (movR64Imm64Effect 0x30007c8e 1 0xff00ff00ff00ff00)
      [] [] [.reg 1, .rip] :=
    (movR64Imm64Effect_footprint 0x30007c8e 1 0xff00ff00ff00ff00).toInstrSpec (mov_r64_imm64_effect_step 0x30007c8e 0x48 0xb9 (by decide) (by decide) 0xff00ff00ff00ff00) pre_rip
  have f14 : InstrSpec 0x30007c98 [0x49, 0x21, 0xC9] (fun s => s.RIP = 0x30007c98) (andR64R64Effect 0x30007c98 9 1)
      [.gpr 9, .gpr 1] [] [.reg 9, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30007c98 9 1).toInstrSpec (and_r64_r64_effect_step 0x30007c98 0x49 0xc9 (by decide) (by decide)) pre_rip
  have f15 : InstrSpec 0x30007c9b [0x49, 0x09, 0xC1] (fun s => s.RIP = 0x30007c9b) (orR64R64Effect 0x30007c9b 9 0)
      [.gpr 9, .gpr 0] [] [.reg 9, .flags, .rip] :=
    (orR64R64Effect_footprint 0x30007c9b 9 0).toInstrSpec (or_r64_r64_effect_step 0x30007c9b 0x49 0xc1 (by decide) (by decide)) pre_rip
  have f16 : InstrSpec 0x30007c9e [0x4C, 0x89, 0xD8] (fun s => s.RIP = 0x30007c9e) (movR64R64Effect 0x30007c9e 0 11)
      [.gpr 11] [] [.reg 0, .rip] :=
    (movR64R64Effect_footprint 0x30007c9e 0 11).toInstrSpec (mov_r64_r64_effect_step 0x30007c9e 0x4c 0xd8 (by decide) (by decide)) pre_rip
  have f17 : InstrSpec 0x30007ca1 [0x48, 0xC1, 0xC0, 0x28] (fun s => s.RIP = 0x30007ca1) (rolR64Effect 0x30007ca1 4 0 40)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007ca1 4 0 40).toInstrSpec (rol_r64_imm8_effect_step 0x30007ca1 0x48 0xc0 0x28 (by decide) (by decide) (by decide)) pre_rip
  have f18 : InstrSpec 0x30007ca5 [0x4C, 0x21, 0xE8] (fun s => s.RIP = 0x30007ca5) (andR64R64Effect 0x30007ca5 0 13)
      [.gpr 0, .gpr 13] [] [.reg 0, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30007ca5 0 13).toInstrSpec (and_r64_r64_effect_step 0x30007ca5 0x4c 0xe8 (by decide) (by decide)) pre_rip
  have f19 : InstrSpec 0x30007ca8 [0x4D, 0x89, 0xD8] (fun s => s.RIP = 0x30007ca8) (movR64R64Effect 0x30007ca8 8 11)
      [.gpr 11] [] [.reg 8, .rip] :=
    (movR64R64Effect_footprint 0x30007ca8 8 11).toInstrSpec (mov_r64_r64_effect_step 0x30007ca8 0x4d 0xd8 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(3, 53), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c55) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(3, 53), (4, 4), (5, 5), (11, 55), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c5a) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(3, 53), (4, 4), (5, 5), (7, 57), (11, 55), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c5f) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (11, 55), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c64) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (10, 61), (11, 55), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c69) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (10, 61), (11, 55), (12, 63), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c6e) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f6 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (10, 61), (11, 55), (12, 63), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c73) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f7 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 68) (ρ' := [(0, 67), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (10, 61), (11, 55), (12, 63), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c76) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 69) (RestInside.out (n := 69) f8 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 70) (ρ' := [(0, 69), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (10, 61), (11, 55), (12, 63), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c7a) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f9 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 69), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c84) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f10 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(0, 73), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c87) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f11 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(0, 73), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (9, 75), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c8a) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f12 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 73), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (9, 77), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c8e) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f13 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 73), (1, 79), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (9, 77), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c98) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.out (n := 81) f14 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 82) (ρ' := [(0, 73), (1, 79), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (9, 81), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c9b) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 83) (RestInside.out (n := 83) f15 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 84) (ρ' := [(0, 73), (1, 79), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007c9e) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 85) (RestInside.out (n := 85) f16 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 86) (ρ' := [(0, 85), (1, 79), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ca1) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 87) (RestInside.out (n := 87) f17 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 88) (ρ' := [(0, 87), (1, 79), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ca5) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 89) (RestInside.out (n := 89) f18 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 90) (ρ' := [(0, 89), (1, 79), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ca8) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 91) (RestInside.out (n := 91) f19 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 92) (ρ' := [(0, 89), (1, 79), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 91), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007cab) f19 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l107c50_1 code

theorem block_l107c50 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l107c50 :=
  Rest.liftedBlock (rest_l107c50 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l107c50 x hx)

theorem rest_l107e96 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30007e96 bytes_l107e96) (entryMap (live .l107e96))
      2 0x30007e96 bytes_l107e96 b_l107e96 := by
  have f0 : InstrSpec 0x30007e96 [0x48, 0x89, 0xDF] (fun s => s.RIP = 0x30007e96) (movR64R64Effect 0x30007e96 7 3)
      [.gpr 3] [] [.reg 7, .rip] :=
    (movR64R64Effect_footprint 0x30007e96 7 3).toInstrSpec (mov_r64_r64_effect_step 0x30007e96 0x48 0xdf (by decide) (by decide)) pre_rip
  have f1 : InstrSpec 0x30007e99 [0xE8, 0x92, 0x89, 0xFF, 0xFF] (PushPre 0x30007e99 5) (callEffect (fun _ => 0x30000830) 0x30007e9e)
      [.gpr 4] [] [.reg 4, .rip] :=
    (callEffect_footprint 0x30007e99 0x30000830 0x30007e9e).toInstrSpec (call_rel32_effect_step 0x30007e99 0xffff8992 (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(3, 3), (4, 4), (5, 5), (7, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007e99) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(3, 3), (4, 55), (5, 5), (7, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30000830) f1 (fun _ _ => rfl) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 57) (by decide) (by decide) rfl rfl

theorem block_l107e96 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l107e96 :=
  Rest.liftedBlock (rest_l107e96 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l107e96 x hx)

theorem rest_l107e9e [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30007e9e bytes_l107e9e) (entryMap (live .l107e9e))
      19 0x30007e9e bytes_l107e9e b_l107e9e := by
  have f0 : InstrSpec 0x30007e9e [0x48, 0x8B, 0x84, 0xEC, 0x18, 0x02, 0x00, 0x00] (LoadPre 0x30007e9e (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x218)) s (0x30007e9e + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30007e9e 0 (.sib 4 (some 5) 3 (.d32 0x218)))
      [.gpr 4, .gpr 5] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30007e9e 0 (.sib 4 (some 5) 3 (.d32 0x218))).toInstrSpec (mov_r64_m64_effect_step 0x30007e9e 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x218)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x30007ea6 [0x48, 0x31, 0x44, 0x24, 0x08] (StorePre 0x30007ea6 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x30007ea6 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30007ea6 5 64 0 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30007ea6 5 0 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (xor_m64_r64_effect_step 0x30007ea6 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f2 : InstrSpec 0x30007eab [0x48, 0x8B, 0x84, 0xEC, 0x20, 0x02, 0x00, 0x00] (LoadPre 0x30007eab (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x220)) s (0x30007eab + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30007eab 0 (.sib 4 (some 5) 3 (.d32 0x220)))
      [.gpr 4, .gpr 5] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30007eab 0 (.sib 4 (some 5) 3 (.d32 0x220))).toInstrSpec (mov_r64_m64_effect_step 0x30007eab 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x220)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x30007eb3 [0x48, 0x31, 0x44, 0x24, 0x10] (StorePre 0x30007eb3 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x30007eb3 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30007eb3 5 64 0 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30007eb3 5 0 (.sib 4 none 0 (.d8 0x10))).toInstrSpec (xor_m64_r64_effect_step 0x30007eb3 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f4 : InstrSpec 0x30007eb8 [0x48, 0x8B, 0x84, 0xEC, 0x28, 0x02, 0x00, 0x00] (LoadPre 0x30007eb8 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x228)) s (0x30007eb8 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30007eb8 0 (.sib 4 (some 5) 3 (.d32 0x228)))
      [.gpr 4, .gpr 5] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30007eb8 0 (.sib 4 (some 5) 3 (.d32 0x228))).toInstrSpec (mov_r64_m64_effect_step 0x30007eb8 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x228)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x30007ec0 [0x48, 0x31, 0x44, 0x24, 0x18] (StorePre 0x30007ec0 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x30007ec0 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30007ec0 5 64 0 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30007ec0 5 0 (.sib 4 none 0 (.d8 0x18))).toInstrSpec (xor_m64_r64_effect_step 0x30007ec0 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f6 : InstrSpec 0x30007ec5 [0x48, 0x8B, 0x84, 0xEC, 0x30, 0x02, 0x00, 0x00] (LoadPre 0x30007ec5 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x230)) s (0x30007ec5 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30007ec5 0 (.sib 4 (some 5) 3 (.d32 0x230)))
      [.gpr 4, .gpr 5] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30007ec5 0 (.sib 4 (some 5) 3 (.d32 0x230))).toInstrSpec (mov_r64_m64_effect_step 0x30007ec5 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x230)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f7 : InstrSpec 0x30007ecd [0x48, 0x31, 0x44, 0x24, 0x20] (StorePre 0x30007ecd 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x30007ecd + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30007ecd 5 64 0 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30007ecd 5 0 (.sib 4 none 0 (.d8 0x20))).toInstrSpec (xor_m64_r64_effect_step 0x30007ecd 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f8 : InstrSpec 0x30007ed2 [0x48, 0x8B, 0x84, 0xEC, 0x38, 0x02, 0x00, 0x00] (LoadPre 0x30007ed2 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x238)) s (0x30007ed2 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30007ed2 0 (.sib 4 (some 5) 3 (.d32 0x238)))
      [.gpr 4, .gpr 5] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30007ed2 0 (.sib 4 (some 5) 3 (.d32 0x238))).toInstrSpec (mov_r64_m64_effect_step 0x30007ed2 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x238)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f9 : InstrSpec 0x30007eda [0x48, 0x31, 0x44, 0x24, 0x28] (StorePre 0x30007eda 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x30007eda + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30007eda 5 64 0 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30007eda 5 0 (.sib 4 none 0 (.d8 0x28))).toInstrSpec (xor_m64_r64_effect_step 0x30007eda 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f10 : InstrSpec 0x30007edf [0x48, 0x8B, 0x84, 0xEC, 0x40, 0x02, 0x00, 0x00] (LoadPre 0x30007edf (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x240)) s (0x30007edf + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30007edf 0 (.sib 4 (some 5) 3 (.d32 0x240)))
      [.gpr 4, .gpr 5] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30007edf 0 (.sib 4 (some 5) 3 (.d32 0x240))).toInstrSpec (mov_r64_m64_effect_step 0x30007edf 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x240)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f11 : InstrSpec 0x30007ee7 [0x48, 0x31, 0x44, 0x24, 0x30] (StorePre 0x30007ee7 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x30007ee7 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30007ee7 5 64 0 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30007ee7 5 0 (.sib 4 none 0 (.d8 0x30))).toInstrSpec (xor_m64_r64_effect_step 0x30007ee7 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f12 : InstrSpec 0x30007eec [0x48, 0x8B, 0x84, 0xEC, 0x48, 0x02, 0x00, 0x00] (LoadPre 0x30007eec (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x248)) s (0x30007eec + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30007eec 0 (.sib 4 (some 5) 3 (.d32 0x248)))
      [.gpr 4, .gpr 5] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30007eec 0 (.sib 4 (some 5) 3 (.d32 0x248))).toInstrSpec (mov_r64_m64_effect_step 0x30007eec 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x248)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f13 : InstrSpec 0x30007ef4 [0x48, 0x31, 0x44, 0x24, 0x38] (StorePre 0x30007ef4 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x30007ef4 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30007ef4 5 64 0 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30007ef4 5 0 (.sib 4 none 0 (.d8 0x38))).toInstrSpec (xor_m64_r64_effect_step 0x30007ef4 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f14 : InstrSpec 0x30007ef9 [0x48, 0x8B, 0x84, 0xEC, 0x50, 0x02, 0x00, 0x00] (LoadPre 0x30007ef9 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x250)) s (0x30007ef9 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30007ef9 0 (.sib 4 (some 5) 3 (.d32 0x250)))
      [.gpr 4, .gpr 5] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30007ef9 0 (.sib 4 (some 5) 3 (.d32 0x250))).toInstrSpec (mov_r64_m64_effect_step 0x30007ef9 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x250)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f15 : InstrSpec 0x30007f01 [0x48, 0x31, 0x44, 0x24, 0x40] (StorePre 0x30007f01 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x30007f01 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30007f01 5 64 0 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30007f01 5 0 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (xor_m64_r64_effect_step 0x30007f01 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f16 : InstrSpec 0x30007f06 [0xBE, 0x08, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30007f06) (movR32Imm32Effect 0x30007f06 5 6 0x8)
      [] [] [.reg 6, .rip] :=
    (movR32Imm32Effect_footprint 0x30007f06 5 6 0x8).toInstrSpec (mov_r32_imm32_effect_step 0x30007f06 0xbe (by decide) 0x8) pre_rip
  have f17 : InstrSpec 0x30007f0b [0x48, 0x89, 0xDF] (fun s => s.RIP = 0x30007f0b) (movR64R64Effect 0x30007f0b 7 3)
      [.gpr 3] [] [.reg 7, .rip] :=
    (movR64R64Effect_footprint 0x30007f0b 7 3).toInstrSpec (mov_r64_r64_effect_step 0x30007f0b 0x48 0xdf (by decide) (by decide)) pre_rip
  have f18 : InstrSpec 0x30007f0e [0xE8, 0x7D, 0x8F, 0xFF, 0xFF] (PushPre 0x30007f0e 5) (callEffect (fun _ => 0x30000e90) 0x30007f13)
      [.gpr 4] [] [.reg 4, .rip] :=
    (callEffect_footprint 0x30007f0e 0x30000e90 0x30007f13).toInstrSpec (call_rel32_effect_step 0x30007f0e 0xffff8f7d (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 53), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ea6) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.exec (n := 55) (ρ' := [(0, 53), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007eab) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 56) (RestInside.out (n := 56) f2 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 57) (ρ' := [(0, 56), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007eb3) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 58) (RestInside.exec (n := 58) (ρ' := [(0, 56), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007eb8) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f4 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 59), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ec0) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.exec (n := 61) (ρ' := [(0, 59), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ec5) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 62) (RestInside.out (n := 62) f6 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 63) (ρ' := [(0, 62), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ecd) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 64) (RestInside.exec (n := 64) (ρ' := [(0, 62), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ed2) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f8 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 65), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007eda) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.exec (n := 67) (ρ' := [(0, 65), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007edf) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 68) (RestInside.out (n := 68) f10 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 69) (ρ' := [(0, 68), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ee7) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 70) (RestInside.exec (n := 70) (ρ' := [(0, 68), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007eec) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f12 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 71), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ef4) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.exec (n := 73) (ρ' := [(0, 71), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ef9) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 74) (RestInside.out (n := 74) f14 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 75) (ρ' := [(0, 74), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f01) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 76) (RestInside.exec (n := 76) (ρ' := [(0, 74), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f06) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f16 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 74), (3, 3), (4, 4), (5, 5), (6, 77), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f0b) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f17 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 74), (3, 3), (4, 4), (5, 5), (6, 77), (7, 79), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f0e) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.out (n := 81) f18 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 82) (ρ' := [(0, 74), (3, 3), (4, 81), (5, 5), (6, 77), (7, 79), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30000e90) f18 (fun _ _ => rfl) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 83) (by decide) (by decide) rfl rfl

theorem block_l107e9e [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l107e9e :=
  Rest.liftedBlock (rest_l107e9e code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l107e9e x hx)

theorem rest_l107f13_4 [Bindings] (code : CodeMap) :
    Rest (n := 205) code lifted (codeRange 0x30007f13 bytes_l107f13) [(0, 198), (1, 193), (2, 89), (3, 202), (4, 4), (5, 5), (6, 191), (7, 176), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]
      2 0x30008056 bytes_l107f13_4 b_l107f13_4 := by
  have f80 : InstrSpec 0x30008056 [0x48, 0x83, 0xC5, 0x20] (fun s => s.RIP = 0x30008056) (addR64Imm8Effect 0x30008056 5 0x20)
      [.gpr 5] [] [.reg 5, .flags, .rip] :=
    (addR64Imm8Effect_footprint 0x30008056 5 0x20).toInstrSpec (add_r64_imm8_effect_step 0x30008056 0x48 0xc5 0x20 (by decide) (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 205) (RestInside.out (n := 205) f80 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 206) (ρ' := [(0, 198), (1, 193), (2, 89), (3, 202), (4, 4), (5, 205), (6, 191), (7, 176), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000805a) f80 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jmp (n := 207) (jmp_rel32_effect_step 0x3000805a 0xfffffb21 (by decide)) (List.cons_ne_nil _ _) (by decide) rfl

theorem rest_l107f13_3 [Bindings] (code : CodeMap) :
    Rest (n := 169) code lifted (codeRange 0x30007f13 bytes_l107f13) [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 160), (7, 127), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]
      22 0x30007fff bytes_l107f13_3 b_l107f13_3 := by
  have f60 : InstrSpec 0x30007fff [0x4C, 0x89, 0x4C, 0x24, 0x20] (StorePre 0x30007fff 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x30007fff + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007fff 9 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 9, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007fff 9 (.sib 4 none 0 (.d8 0x20))).toInstrSpec (mov_m64_r64_effect_step 0x30007fff 0x4c (by decide) 1 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f61 : InstrSpec 0x30008004 [0x48, 0x89, 0xCE] (fun s => s.RIP = 0x30008004) (movR64R64Effect 0x30008004 6 1)
      [.gpr 1] [] [.reg 6, .rip] :=
    (movR64R64Effect_footprint 0x30008004 6 1).toInstrSpec (mov_r64_r64_effect_step 0x30008004 0x48 0xce (by decide) (by decide)) pre_rip
  have f62 : InstrSpec 0x30008007 [0x48, 0xC1, 0xC6, 0x20] (fun s => s.RIP = 0x30008007) (rolR64Effect 0x30008007 4 6 32)
      [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 6, .flags, .rip] :=
    (rolR64Effect_footprint 0x30008007 4 6 32).toInstrSpec (rol_r64_imm8_effect_step 0x30008007 0x48 0xc6 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f63 : InstrSpec 0x3000800b [0x48, 0x33, 0xB4, 0xEC, 0x78, 0x02, 0x00, 0x00] (LoadPre 0x3000800b (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x278)) s (0x3000800b + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x3000800b 6 (.sib 4 (some 5) 3 (.d32 0x278)))
      [.gpr 6, .gpr 4, .gpr 5] [] [.reg 6, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x3000800b 6 (.sib 4 (some 5) 3 (.d32 0x278))).toInstrSpec (xor_r64_m64_effect_step 0x3000800b 0x48 (by decide) 6 (.sib 4 (some 5) 3 (.d32 0x278)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f64 : InstrSpec 0x30008013 [0x48, 0x31, 0xF7] (fun s => s.RIP = 0x30008013) (xorR64R64Effect 0x30008013 7 6)
      [.gpr 7, .gpr 6] [] [.reg 7, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30008013 7 6).toInstrSpec (xor_r64_r64_effect_step 0x30008013 0x48 0xf7 (by decide) (by decide)) pre_rip
  have f65 : InstrSpec 0x30008016 [0x48, 0x89, 0x7C, 0x24, 0x28] (StorePre 0x30008016 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x30008016 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30008016 7 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 7, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30008016 7 (.sib 4 none 0 (.d8 0x28))).toInstrSpec (mov_m64_r64_effect_step 0x30008016 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f66 : InstrSpec 0x3000801b [0x48, 0x89, 0xDE] (fun s => s.RIP = 0x3000801b) (movR64R64Effect 0x3000801b 6 3)
      [.gpr 3] [] [.reg 6, .rip] :=
    (movR64R64Effect_footprint 0x3000801b 6 3).toInstrSpec (mov_r64_r64_effect_step 0x3000801b 0x48 0xde (by decide) (by decide)) pre_rip
  have f67 : InstrSpec 0x3000801e [0x48, 0xC1, 0xC6, 0x30] (fun s => s.RIP = 0x3000801e) (rolR64Effect 0x3000801e 4 6 48)
      [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 6, .flags, .rip] :=
    (rolR64Effect_footprint 0x3000801e 4 6 48).toInstrSpec (rol_r64_imm8_effect_step 0x3000801e 0x48 0xc6 0x30 (by decide) (by decide) (by decide)) pre_rip
  have f68 : InstrSpec 0x30008022 [0x48, 0x31, 0xF3] (fun s => s.RIP = 0x30008022) (xorR64R64Effect 0x30008022 3 6)
      [.gpr 3, .gpr 6] [] [.reg 3, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30008022 3 6).toInstrSpec (xor_r64_r64_effect_step 0x30008022 0x48 0xf3 (by decide) (by decide)) pre_rip
  have f69 : InstrSpec 0x30008025 [0x48, 0x31, 0xF1] (fun s => s.RIP = 0x30008025) (xorR64R64Effect 0x30008025 1 6)
      [.gpr 1, .gpr 6] [] [.reg 1, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30008025 1 6).toInstrSpec (xor_r64_r64_effect_step 0x30008025 0x48 0xf1 (by decide) (by decide)) pre_rip
  have f70 : InstrSpec 0x30008028 [0x48, 0x89, 0xDE] (fun s => s.RIP = 0x30008028) (movR64R64Effect 0x30008028 6 3)
      [.gpr 3] [] [.reg 6, .rip] :=
    (movR64R64Effect_footprint 0x30008028 6 3).toInstrSpec (mov_r64_r64_effect_step 0x30008028 0x48 0xde (by decide) (by decide)) pre_rip
  have f71 : InstrSpec 0x3000802b [0x48, 0xC1, 0xC6, 0x20] (fun s => s.RIP = 0x3000802b) (rolR64Effect 0x3000802b 4 6 32)
      [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 6, .flags, .rip] :=
    (rolR64Effect_footprint 0x3000802b 4 6 32).toInstrSpec (rol_r64_imm8_effect_step 0x3000802b 0x48 0xc6 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f72 : InstrSpec 0x3000802f [0x48, 0x33, 0xB4, 0xEC, 0x80, 0x02, 0x00, 0x00] (LoadPre 0x3000802f (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x280)) s (0x3000802f + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x3000802f 6 (.sib 4 (some 5) 3 (.d32 0x280)))
      [.gpr 6, .gpr 4, .gpr 5] [] [.reg 6, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x3000802f 6 (.sib 4 (some 5) 3 (.d32 0x280))).toInstrSpec (xor_r64_m64_effect_step 0x3000802f 0x48 (by decide) 6 (.sib 4 (some 5) 3 (.d32 0x280)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f73 : InstrSpec 0x30008037 [0x48, 0x31, 0xF1] (fun s => s.RIP = 0x30008037) (xorR64R64Effect 0x30008037 1 6)
      [.gpr 1, .gpr 6] [] [.reg 1, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30008037 1 6).toInstrSpec (xor_r64_r64_effect_step 0x30008037 0x48 0xf1 (by decide) (by decide)) pre_rip
  have f74 : InstrSpec 0x3000803a [0x48, 0x89, 0x4C, 0x24, 0x30] (StorePre 0x3000803a 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x3000803a + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x3000803a 1 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x3000803a 1 (.sib 4 none 0 (.d8 0x30))).toInstrSpec (mov_m64_r64_effect_step 0x3000803a 0x48 (by decide) 1 (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f75 : InstrSpec 0x3000803f [0x48, 0xC1, 0xC0, 0x20] (fun s => s.RIP = 0x3000803f) (rolR64Effect 0x3000803f 4 0 32)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    (rolR64Effect_footprint 0x3000803f 4 0 32).toInstrSpec (rol_r64_imm8_effect_step 0x3000803f 0x48 0xc0 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f76 : InstrSpec 0x30008043 [0x48, 0x33, 0x84, 0xEC, 0x88, 0x02, 0x00, 0x00] (LoadPre 0x30008043 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x288)) s (0x30008043 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30008043 0 (.sib 4 (some 5) 3 (.d32 0x288)))
      [.gpr 0, .gpr 4, .gpr 5] [] [.reg 0, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30008043 0 (.sib 4 (some 5) 3 (.d32 0x288))).toInstrSpec (xor_r64_m64_effect_step 0x30008043 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x288)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f77 : InstrSpec 0x3000804b [0x48, 0x31, 0xD3] (fun s => s.RIP = 0x3000804b) (xorR64R64Effect 0x3000804b 3 2)
      [.gpr 3, .gpr 2] [] [.reg 3, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x3000804b 3 2).toInstrSpec (xor_r64_r64_effect_step 0x3000804b 0x48 0xd3 (by decide) (by decide)) pre_rip
  have f78 : InstrSpec 0x3000804e [0x48, 0x31, 0xC3] (fun s => s.RIP = 0x3000804e) (xorR64R64Effect 0x3000804e 3 0)
      [.gpr 3, .gpr 0] [] [.reg 3, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x3000804e 3 0).toInstrSpec (xor_r64_r64_effect_step 0x3000804e 0x48 0xc3 (by decide) (by decide)) pre_rip
  have f79 : InstrSpec 0x30008051 [0x48, 0x89, 0x5C, 0x24, 0x38] (StorePre 0x30008051 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x30008051 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30008051 3 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 3, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30008051 3 (.sib 4 none 0 (.d8 0x38))).toInstrSpec (mov_m64_r64_effect_step 0x30008051 0x48 (by decide) 3 (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 169) (RestInside.exec (n := 169) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 160), (7, 127), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008004) f60 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 170) (RestInside.out (n := 170) f61 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 171) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 170), (7, 127), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008007) f61 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 172) (RestInside.out (n := 172) f62 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 173) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 172), (7, 127), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000800b) f62 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 174) (RestInside.out (n := 174) f63 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 175) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 174), (7, 127), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008013) f63 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 176) (RestInside.out (n := 176) f64 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 177) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 174), (7, 176), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008016) f64 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 178) (RestInside.exec (n := 178) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 174), (7, 176), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000801b) f65 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 179) (RestInside.out (n := 179) f66 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 180) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 179), (7, 176), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000801e) f66 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 181) (RestInside.out (n := 181) f67 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 182) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 181), (7, 176), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008022) f67 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 183) (RestInside.out (n := 183) f68 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 184) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 183), (4, 4), (5, 5), (6, 181), (7, 176), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008025) f68 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 185) (RestInside.out (n := 185) f69 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 186) (ρ' := [(0, 131), (1, 185), (2, 89), (3, 183), (4, 4), (5, 5), (6, 181), (7, 176), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008028) f69 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 187) (RestInside.out (n := 187) f70 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 188) (ρ' := [(0, 131), (1, 185), (2, 89), (3, 183), (4, 4), (5, 5), (6, 187), (7, 176), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000802b) f70 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 189) (RestInside.out (n := 189) f71 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 190) (ρ' := [(0, 131), (1, 185), (2, 89), (3, 183), (4, 4), (5, 5), (6, 189), (7, 176), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000802f) f71 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 191) (RestInside.out (n := 191) f72 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 192) (ρ' := [(0, 131), (1, 185), (2, 89), (3, 183), (4, 4), (5, 5), (6, 191), (7, 176), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008037) f72 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 193) (RestInside.out (n := 193) f73 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 194) (ρ' := [(0, 131), (1, 193), (2, 89), (3, 183), (4, 4), (5, 5), (6, 191), (7, 176), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000803a) f73 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 195) (RestInside.exec (n := 195) (ρ' := [(0, 131), (1, 193), (2, 89), (3, 183), (4, 4), (5, 5), (6, 191), (7, 176), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000803f) f74 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 196) (RestInside.out (n := 196) f75 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 197) (ρ' := [(0, 196), (1, 193), (2, 89), (3, 183), (4, 4), (5, 5), (6, 191), (7, 176), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008043) f75 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 198) (RestInside.out (n := 198) f76 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 199) (ρ' := [(0, 198), (1, 193), (2, 89), (3, 183), (4, 4), (5, 5), (6, 191), (7, 176), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000804b) f76 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 200) (RestInside.out (n := 200) f77 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 201) (ρ' := [(0, 198), (1, 193), (2, 89), (3, 200), (4, 4), (5, 5), (6, 191), (7, 176), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000804e) f77 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 202) (RestInside.out (n := 202) f78 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 203) (ρ' := [(0, 198), (1, 193), (2, 89), (3, 202), (4, 4), (5, 5), (6, 191), (7, 176), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008051) f78 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 204) (RestInside.exec (n := 204) (ρ' := [(0, 198), (1, 193), (2, 89), (3, 202), (4, 4), (5, 5), (6, 191), (7, 176), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008056) f79 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l107f13_4 code

theorem rest_l107f13_2 [Bindings] (code : CodeMap) :
    Rest (n := 133) code lifted (codeRange 0x30007f13 bytes_l107f13) [(0, 131), (1, 99), (2, 89), (3, 129), (4, 4), (5, 5), (6, 93), (7, 127), (8, 123), (9, 125), (10, 71), (11, 121), (12, 117), (13, 105), (14, 115), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]
      42 0x30007fa2 bytes_l107f13_2 b_l107f13_2 := by
  have f40 : InstrSpec 0x30007fa2 [0x49, 0x31, 0xC6] (fun s => s.RIP = 0x30007fa2) (xorR64R64Effect 0x30007fa2 14 0)
      [.gpr 14, .gpr 0] [] [.reg 14, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007fa2 14 0).toInstrSpec (xor_r64_r64_effect_step 0x30007fa2 0x49 0xc6 (by decide) (by decide)) pre_rip
  have f41 : InstrSpec 0x30007fa5 [0x4C, 0x33, 0xA4, 0xEC, 0x58, 0x02, 0x00, 0x00] (LoadPre 0x30007fa5 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x258)) s (0x30007fa5 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30007fa5 12 (.sib 4 (some 5) 3 (.d32 0x258)))
      [.gpr 12, .gpr 4, .gpr 5] [] [.reg 12, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30007fa5 12 (.sib 4 (some 5) 3 (.d32 0x258))).toInstrSpec (xor_r64_m64_effect_step 0x30007fa5 0x4c (by decide) 4 (.sib 4 (some 5) 3 (.d32 0x258)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f42 : InstrSpec 0x30007fad [0x49, 0x31, 0xDE] (fun s => s.RIP = 0x30007fad) (xorR64R64Effect 0x30007fad 14 3)
      [.gpr 14, .gpr 3] [] [.reg 14, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007fad 14 3).toInstrSpec (xor_r64_r64_effect_step 0x30007fad 0x49 0xde (by decide) (by decide)) pre_rip
  have f43 : InstrSpec 0x30007fb0 [0x4D, 0x31, 0xE3] (fun s => s.RIP = 0x30007fb0) (xorR64R64Effect 0x30007fb0 11 12)
      [.gpr 11, .gpr 12] [] [.reg 11, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007fb0 11 12).toInstrSpec (xor_r64_r64_effect_step 0x30007fb0 0x4d 0xe3 (by decide) (by decide)) pre_rip
  have f44 : InstrSpec 0x30007fb3 [0x48, 0x8B, 0x5C, 0x24, 0x30] (LoadPre 0x30007fb3 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x30007fb3 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007fb3 3 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (movR64M64Effect_footprint 0x30007fb3 3 (.sib 4 none 0 (.d8 0x30))).toInstrSpec (mov_r64_m64_effect_step 0x30007fb3 0x48 (by decide) 3 (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f45 : InstrSpec 0x30007fb8 [0x4C, 0x89, 0x74, 0x24, 0x40] (StorePre 0x30007fb8 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x30007fb8 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007fb8 14 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 14, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007fb8 14 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (mov_m64_r64_effect_step 0x30007fb8 0x4c (by decide) 6 (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f46 : InstrSpec 0x30007fbd [0x4C, 0x89, 0x5C, 0x24, 0x08] (StorePre 0x30007fbd 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x30007fbd + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007fbd 11 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 11, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007fbd 11 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (mov_m64_r64_effect_step 0x30007fbd 0x4c (by decide) 3 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f47 : InstrSpec 0x30007fc2 [0x49, 0x89, 0xF3] (fun s => s.RIP = 0x30007fc2) (movR64R64Effect 0x30007fc2 11 6)
      [.gpr 6] [] [.reg 11, .rip] :=
    (movR64R64Effect_footprint 0x30007fc2 11 6).toInstrSpec (mov_r64_r64_effect_step 0x30007fc2 0x49 0xf3 (by decide) (by decide)) pre_rip
  have f48 : InstrSpec 0x30007fc5 [0x49, 0xC1, 0xC3, 0x20] (fun s => s.RIP = 0x30007fc5) (rolR64Effect 0x30007fc5 4 11 32)
      [.gpr 11, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 11, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007fc5 4 11 32).toInstrSpec (rol_r64_imm8_effect_step 0x30007fc5 0x49 0xc3 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f49 : InstrSpec 0x30007fc9 [0x4C, 0x33, 0x9C, 0xEC, 0x60, 0x02, 0x00, 0x00] (LoadPre 0x30007fc9 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x260)) s (0x30007fc9 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30007fc9 11 (.sib 4 (some 5) 3 (.d32 0x260)))
      [.gpr 11, .gpr 4, .gpr 5] [] [.reg 11, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30007fc9 11 (.sib 4 (some 5) 3 (.d32 0x260))).toInstrSpec (xor_r64_m64_effect_step 0x30007fc9 0x4c (by decide) 3 (.sib 4 (some 5) 3 (.d32 0x260)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f50 : InstrSpec 0x30007fd1 [0x4D, 0x31, 0xD8] (fun s => s.RIP = 0x30007fd1) (xorR64R64Effect 0x30007fd1 8 11)
      [.gpr 8, .gpr 11] [] [.reg 8, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007fd1 8 11).toInstrSpec (xor_r64_r64_effect_step 0x30007fd1 0x4d 0xd8 (by decide) (by decide)) pre_rip
  have f51 : InstrSpec 0x30007fd4 [0x4C, 0x89, 0x44, 0x24, 0x10] (StorePre 0x30007fd4 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x30007fd4 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007fd4 8 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 8, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007fd4 8 (.sib 4 none 0 (.d8 0x10))).toInstrSpec (mov_m64_r64_effect_step 0x30007fd4 0x4c (by decide) 0 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f52 : InstrSpec 0x30007fd9 [0x49, 0xC1, 0xC5, 0x20] (fun s => s.RIP = 0x30007fd9) (rolR64Effect 0x30007fd9 4 13 32)
      [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 13, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007fd9 4 13 32).toInstrSpec (rol_r64_imm8_effect_step 0x30007fd9 0x49 0xc5 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f53 : InstrSpec 0x30007fdd [0x4C, 0x33, 0xAC, 0xEC, 0x68, 0x02, 0x00, 0x00] (LoadPre 0x30007fdd (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x268)) s (0x30007fdd + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30007fdd 13 (.sib 4 (some 5) 3 (.d32 0x268)))
      [.gpr 13, .gpr 4, .gpr 5] [] [.reg 13, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30007fdd 13 (.sib 4 (some 5) 3 (.d32 0x268))).toInstrSpec (xor_r64_m64_effect_step 0x30007fdd 0x4c (by decide) 5 (.sib 4 (some 5) 3 (.d32 0x268)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f54 : InstrSpec 0x30007fe5 [0x4C, 0x31, 0xD6] (fun s => s.RIP = 0x30007fe5) (xorR64R64Effect 0x30007fe5 6 10)
      [.gpr 6, .gpr 10] [] [.reg 6, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007fe5 6 10).toInstrSpec (xor_r64_r64_effect_step 0x30007fe5 0x4c 0xd6 (by decide) (by decide)) pre_rip
  have f55 : InstrSpec 0x30007fe8 [0x4C, 0x31, 0xEE] (fun s => s.RIP = 0x30007fe8) (xorR64R64Effect 0x30007fe8 6 13)
      [.gpr 6, .gpr 13] [] [.reg 6, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007fe8 6 13).toInstrSpec (xor_r64_r64_effect_step 0x30007fe8 0x4c 0xee (by decide) (by decide)) pre_rip
  have f56 : InstrSpec 0x30007feb [0x49, 0xC1, 0xC7, 0x20] (fun s => s.RIP = 0x30007feb) (rolR64Effect 0x30007feb 4 15 32)
      [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 15, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007feb 4 15 32).toInstrSpec (rol_r64_imm8_effect_step 0x30007feb 0x49 0xc7 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f57 : InstrSpec 0x30007fef [0x48, 0x89, 0x74, 0x24, 0x18] (StorePre 0x30007fef 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x30007fef + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30007fef 6 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30007fef 6 (.sib 4 none 0 (.d8 0x18))).toInstrSpec (mov_m64_r64_effect_step 0x30007fef 0x48 (by decide) 6 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f58 : InstrSpec 0x30007ff4 [0x4C, 0x33, 0xBC, 0xEC, 0x70, 0x02, 0x00, 0x00] (LoadPre 0x30007ff4 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x270)) s (0x30007ff4 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30007ff4 15 (.sib 4 (some 5) 3 (.d32 0x270)))
      [.gpr 15, .gpr 4, .gpr 5] [] [.reg 15, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30007ff4 15 (.sib 4 (some 5) 3 (.d32 0x270))).toInstrSpec (xor_r64_m64_effect_step 0x30007ff4 0x4c (by decide) 7 (.sib 4 (some 5) 3 (.d32 0x270)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f59 : InstrSpec 0x30007ffc [0x4D, 0x31, 0xF9] (fun s => s.RIP = 0x30007ffc) (xorR64R64Effect 0x30007ffc 9 15)
      [.gpr 9, .gpr 15] [] [.reg 9, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007ffc 9 15).toInstrSpec (xor_r64_r64_effect_step 0x30007ffc 0x4d 0xf9 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 133) (RestInside.out (n := 133) f40 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 134) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 129), (4, 4), (5, 5), (6, 93), (7, 127), (8, 123), (9, 125), (10, 71), (11, 121), (12, 117), (13, 105), (14, 133), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007fa5) f40 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 135) (RestInside.out (n := 135) f41 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 136) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 129), (4, 4), (5, 5), (6, 93), (7, 127), (8, 123), (9, 125), (10, 71), (11, 121), (12, 135), (13, 105), (14, 133), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007fad) f41 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 137) (RestInside.out (n := 137) f42 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 138) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 129), (4, 4), (5, 5), (6, 93), (7, 127), (8, 123), (9, 125), (10, 71), (11, 121), (12, 135), (13, 105), (14, 137), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007fb0) f42 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 139) (RestInside.out (n := 139) f43 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 140) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 129), (4, 4), (5, 5), (6, 93), (7, 127), (8, 123), (9, 125), (10, 71), (11, 139), (12, 135), (13, 105), (14, 137), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007fb3) f43 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 141) (RestInside.out (n := 141) f44 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 142) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 93), (7, 127), (8, 123), (9, 125), (10, 71), (11, 139), (12, 135), (13, 105), (14, 137), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007fb8) f44 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 143) (RestInside.exec (n := 143) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 93), (7, 127), (8, 123), (9, 125), (10, 71), (11, 139), (12, 135), (13, 105), (14, 137), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007fbd) f45 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 144) (RestInside.exec (n := 144) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 93), (7, 127), (8, 123), (9, 125), (10, 71), (11, 139), (12, 135), (13, 105), (14, 137), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007fc2) f46 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 145) (RestInside.out (n := 145) f47 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 146) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 93), (7, 127), (8, 123), (9, 125), (10, 71), (11, 145), (12, 135), (13, 105), (14, 137), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007fc5) f47 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 147) (RestInside.out (n := 147) f48 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 148) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 93), (7, 127), (8, 123), (9, 125), (10, 71), (11, 147), (12, 135), (13, 105), (14, 137), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007fc9) f48 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 149) (RestInside.out (n := 149) f49 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 150) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 93), (7, 127), (8, 123), (9, 125), (10, 71), (11, 149), (12, 135), (13, 105), (14, 137), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007fd1) f49 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 151) (RestInside.out (n := 151) f50 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 152) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 93), (7, 127), (8, 151), (9, 125), (10, 71), (11, 149), (12, 135), (13, 105), (14, 137), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007fd4) f50 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 153) (RestInside.exec (n := 153) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 93), (7, 127), (8, 151), (9, 125), (10, 71), (11, 149), (12, 135), (13, 105), (14, 137), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007fd9) f51 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 154) (RestInside.out (n := 154) f52 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 155) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 93), (7, 127), (8, 151), (9, 125), (10, 71), (11, 149), (12, 135), (13, 154), (14, 137), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007fdd) f52 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 156) (RestInside.out (n := 156) f53 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 157) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 93), (7, 127), (8, 151), (9, 125), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007fe5) f53 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 158) (RestInside.out (n := 158) f54 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 159) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 158), (7, 127), (8, 151), (9, 125), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007fe8) f54 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 160) (RestInside.out (n := 160) f55 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 161) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 160), (7, 127), (8, 151), (9, 125), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007feb) f55 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 162) (RestInside.out (n := 162) f56 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 163) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 160), (7, 127), (8, 151), (9, 125), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 162), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007fef) f56 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 164) (RestInside.exec (n := 164) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 160), (7, 127), (8, 151), (9, 125), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 162), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ff4) f57 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 165) (RestInside.out (n := 165) f58 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 166) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 160), (7, 127), (8, 151), (9, 125), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007ffc) f58 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 167) (RestInside.out (n := 167) f59 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 168) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 141), (4, 4), (5, 5), (6, 160), (7, 127), (8, 151), (9, 167), (10, 71), (11, 149), (12, 135), (13, 156), (14, 137), (15, 165), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007fff) f59 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l107f13_3 code

theorem rest_l107f13_1 [Bindings] (code : CodeMap) :
    Rest (n := 93) code lifted (codeRange 0x30007f13 bytes_l107f13) [(0, 79), (1, 73), (2, 89), (3, 85), (4, 4), (5, 5), (6, 55), (7, 67), (8, 91), (9, 61), (10, 71), (11, 59), (13, 65), (14, 83), (15, 77), (22, 22), (39, 39), (50, 50), (51, 51)]
      62 0x30007f63 bytes_l107f13_1 b_l107f13_1 := by
  have f20 : InstrSpec 0x30007f63 [0x4C, 0x31, 0xEE] (fun s => s.RIP = 0x30007f63) (xorR64R64Effect 0x30007f63 6 13)
      [.gpr 6, .gpr 13] [] [.reg 6, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007f63 6 13).toInstrSpec (xor_r64_r64_effect_step 0x30007f63 0x4c 0xee (by decide) (by decide)) pre_rip
  have f21 : InstrSpec 0x30007f66 [0x4D, 0x31, 0xD1] (fun s => s.RIP = 0x30007f66) (xorR64R64Effect 0x30007f66 9 10)
      [.gpr 9, .gpr 10] [] [.reg 9, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007f66 9 10).toInstrSpec (xor_r64_r64_effect_step 0x30007f66 0x4d 0xd1 (by decide) (by decide)) pre_rip
  have f22 : InstrSpec 0x30007f69 [0x4C, 0x31, 0xFF] (fun s => s.RIP = 0x30007f69) (xorR64R64Effect 0x30007f69 7 15)
      [.gpr 7, .gpr 15] [] [.reg 7, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007f69 7 15).toInstrSpec (xor_r64_r64_effect_step 0x30007f69 0x4c 0xff (by decide) (by decide)) pre_rip
  have f23 : InstrSpec 0x30007f6c [0x4C, 0x31, 0xF1] (fun s => s.RIP = 0x30007f6c) (xorR64R64Effect 0x30007f6c 1 14)
      [.gpr 1, .gpr 14] [] [.reg 1, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007f6c 1 14).toInstrSpec (xor_r64_r64_effect_step 0x30007f6c 0x4c 0xf1 (by decide) (by decide)) pre_rip
  have f24 : InstrSpec 0x30007f6f [0x4D, 0x89, 0xC4] (fun s => s.RIP = 0x30007f6f) (movR64R64Effect 0x30007f6f 12 8)
      [.gpr 8] [] [.reg 12, .rip] :=
    (movR64R64Effect_footprint 0x30007f6f 12 8).toInstrSpec (mov_r64_r64_effect_step 0x30007f6f 0x4d 0xc4 (by decide) (by decide)) pre_rip
  have f25 : InstrSpec 0x30007f72 [0x4D, 0x31, 0xE8] (fun s => s.RIP = 0x30007f72) (xorR64R64Effect 0x30007f72 8 13)
      [.gpr 8, .gpr 13] [] [.reg 8, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007f72 8 13).toInstrSpec (xor_r64_r64_effect_step 0x30007f72 0x4d 0xe8 (by decide) (by decide)) pre_rip
  have f26 : InstrSpec 0x30007f75 [0x4D, 0x89, 0xCD] (fun s => s.RIP = 0x30007f75) (movR64R64Effect 0x30007f75 13 9)
      [.gpr 9] [] [.reg 13, .rip] :=
    (movR64R64Effect_footprint 0x30007f75 13 9).toInstrSpec (mov_r64_r64_effect_step 0x30007f75 0x4d 0xcd (by decide) (by decide)) pre_rip
  have f27 : InstrSpec 0x30007f78 [0x4D, 0x31, 0xF9] (fun s => s.RIP = 0x30007f78) (xorR64R64Effect 0x30007f78 9 15)
      [.gpr 9, .gpr 15] [] [.reg 9, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007f78 9 15).toInstrSpec (xor_r64_r64_effect_step 0x30007f78 0x4d 0xf9 (by decide) (by decide)) pre_rip
  have f28 : InstrSpec 0x30007f7b [0x49, 0x89, 0xFF] (fun s => s.RIP = 0x30007f7b) (movR64R64Effect 0x30007f7b 15 7)
      [.gpr 7] [] [.reg 15, .rip] :=
    (movR64R64Effect_footprint 0x30007f7b 15 7).toInstrSpec (mov_r64_r64_effect_step 0x30007f7b 0x49 0xff (by decide) (by decide)) pre_rip
  have f29 : InstrSpec 0x30007f7e [0x4C, 0x31, 0xF7] (fun s => s.RIP = 0x30007f7e) (xorR64R64Effect 0x30007f7e 7 14)
      [.gpr 7, .gpr 14] [] [.reg 7, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007f7e 7 14).toInstrSpec (xor_r64_r64_effect_step 0x30007f7e 0x4c 0xf7 (by decide) (by decide)) pre_rip
  have f30 : InstrSpec 0x30007f81 [0x49, 0x89, 0xDE] (fun s => s.RIP = 0x30007f81) (movR64R64Effect 0x30007f81 14 3)
      [.gpr 3] [] [.reg 14, .rip] :=
    (movR64R64Effect_footprint 0x30007f81 14 3).toInstrSpec (mov_r64_r64_effect_step 0x30007f81 0x49 0xde (by decide) (by decide)) pre_rip
  have f31 : InstrSpec 0x30007f84 [0x49, 0xC1, 0xC6, 0x30] (fun s => s.RIP = 0x30007f84) (rolR64Effect 0x30007f84 4 14 48)
      [.gpr 14, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 14, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007f84 4 14 48).toInstrSpec (rol_r64_imm8_effect_step 0x30007f84 0x49 0xc6 0x30 (by decide) (by decide) (by decide)) pre_rip
  have f32 : InstrSpec 0x30007f88 [0x49, 0xC1, 0xC4, 0x20] (fun s => s.RIP = 0x30007f88) (rolR64Effect 0x30007f88 4 12 32)
      [.gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 12, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007f88 4 12 32).toInstrSpec (rol_r64_imm8_effect_step 0x30007f88 0x49 0xc4 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f33 : InstrSpec 0x30007f8c [0x4C, 0x31, 0xF3] (fun s => s.RIP = 0x30007f8c) (xorR64R64Effect 0x30007f8c 3 14)
      [.gpr 3, .gpr 14] [] [.reg 3, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007f8c 3 14).toInstrSpec (xor_r64_r64_effect_step 0x30007f8c 0x4c 0xf3 (by decide) (by decide)) pre_rip
  have f34 : InstrSpec 0x30007f8f [0x49, 0x31, 0xDB] (fun s => s.RIP = 0x30007f8f) (xorR64R64Effect 0x30007f8f 11 3)
      [.gpr 11, .gpr 3] [] [.reg 11, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007f8f 11 3).toInstrSpec (xor_r64_r64_effect_step 0x30007f8f 0x49 0xdb (by decide) (by decide)) pre_rip
  have f35 : InstrSpec 0x30007f92 [0x49, 0x31, 0xD8] (fun s => s.RIP = 0x30007f92) (xorR64R64Effect 0x30007f92 8 3)
      [.gpr 8, .gpr 3] [] [.reg 8, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007f92 8 3).toInstrSpec (xor_r64_r64_effect_step 0x30007f92 0x49 0xd8 (by decide) (by decide)) pre_rip
  have f36 : InstrSpec 0x30007f95 [0x49, 0x31, 0xD9] (fun s => s.RIP = 0x30007f95) (xorR64R64Effect 0x30007f95 9 3)
      [.gpr 9, .gpr 3] [] [.reg 9, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007f95 9 3).toInstrSpec (xor_r64_r64_effect_step 0x30007f95 0x49 0xd9 (by decide) (by decide)) pre_rip
  have f37 : InstrSpec 0x30007f98 [0x48, 0x31, 0xDF] (fun s => s.RIP = 0x30007f98) (xorR64R64Effect 0x30007f98 7 3)
      [.gpr 7, .gpr 3] [] [.reg 7, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007f98 7 3).toInstrSpec (xor_r64_r64_effect_step 0x30007f98 0x48 0xdf (by decide) (by decide)) pre_rip
  have f38 : InstrSpec 0x30007f9b [0x48, 0xC1, 0xC3, 0x20] (fun s => s.RIP = 0x30007f9b) (rolR64Effect 0x30007f9b 4 3 32)
      [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 3, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007f9b 4 3 32).toInstrSpec (rol_r64_imm8_effect_step 0x30007f9b 0x48 0xc3 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f39 : InstrSpec 0x30007f9f [0x48, 0x31, 0xD0] (fun s => s.RIP = 0x30007f9f) (xorR64R64Effect 0x30007f9f 0 2)
      [.gpr 0, .gpr 2] [] [.reg 0, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007f9f 0 2).toInstrSpec (xor_r64_r64_effect_step 0x30007f9f 0x48 0xd0 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 93) (RestInside.out (n := 93) f20 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 94) (ρ' := [(0, 79), (1, 73), (2, 89), (3, 85), (4, 4), (5, 5), (6, 93), (7, 67), (8, 91), (9, 61), (10, 71), (11, 59), (13, 65), (14, 83), (15, 77), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f66) f20 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 95) (RestInside.out (n := 95) f21 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 96) (ρ' := [(0, 79), (1, 73), (2, 89), (3, 85), (4, 4), (5, 5), (6, 93), (7, 67), (8, 91), (9, 95), (10, 71), (11, 59), (13, 65), (14, 83), (15, 77), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f69) f21 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 97) (RestInside.out (n := 97) f22 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 98) (ρ' := [(0, 79), (1, 73), (2, 89), (3, 85), (4, 4), (5, 5), (6, 93), (7, 97), (8, 91), (9, 95), (10, 71), (11, 59), (13, 65), (14, 83), (15, 77), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f6c) f22 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 99) (RestInside.out (n := 99) f23 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 100) (ρ' := [(0, 79), (1, 99), (2, 89), (3, 85), (4, 4), (5, 5), (6, 93), (7, 97), (8, 91), (9, 95), (10, 71), (11, 59), (13, 65), (14, 83), (15, 77), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f6f) f23 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 101) (RestInside.out (n := 101) f24 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 102) (ρ' := [(0, 79), (1, 99), (2, 89), (3, 85), (4, 4), (5, 5), (6, 93), (7, 97), (8, 91), (9, 95), (10, 71), (11, 59), (12, 101), (13, 65), (14, 83), (15, 77), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f72) f24 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 103) (RestInside.out (n := 103) f25 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 104) (ρ' := [(0, 79), (1, 99), (2, 89), (3, 85), (4, 4), (5, 5), (6, 93), (7, 97), (8, 103), (9, 95), (10, 71), (11, 59), (12, 101), (13, 65), (14, 83), (15, 77), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f75) f25 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 105) (RestInside.out (n := 105) f26 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 106) (ρ' := [(0, 79), (1, 99), (2, 89), (3, 85), (4, 4), (5, 5), (6, 93), (7, 97), (8, 103), (9, 95), (10, 71), (11, 59), (12, 101), (13, 105), (14, 83), (15, 77), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f78) f26 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 107) (RestInside.out (n := 107) f27 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 108) (ρ' := [(0, 79), (1, 99), (2, 89), (3, 85), (4, 4), (5, 5), (6, 93), (7, 97), (8, 103), (9, 107), (10, 71), (11, 59), (12, 101), (13, 105), (14, 83), (15, 77), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f7b) f27 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 109) (RestInside.out (n := 109) f28 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 110) (ρ' := [(0, 79), (1, 99), (2, 89), (3, 85), (4, 4), (5, 5), (6, 93), (7, 97), (8, 103), (9, 107), (10, 71), (11, 59), (12, 101), (13, 105), (14, 83), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f7e) f28 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 111) (RestInside.out (n := 111) f29 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 112) (ρ' := [(0, 79), (1, 99), (2, 89), (3, 85), (4, 4), (5, 5), (6, 93), (7, 111), (8, 103), (9, 107), (10, 71), (11, 59), (12, 101), (13, 105), (14, 83), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f81) f29 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 113) (RestInside.out (n := 113) f30 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 114) (ρ' := [(0, 79), (1, 99), (2, 89), (3, 85), (4, 4), (5, 5), (6, 93), (7, 111), (8, 103), (9, 107), (10, 71), (11, 59), (12, 101), (13, 105), (14, 113), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f84) f30 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 115) (RestInside.out (n := 115) f31 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 116) (ρ' := [(0, 79), (1, 99), (2, 89), (3, 85), (4, 4), (5, 5), (6, 93), (7, 111), (8, 103), (9, 107), (10, 71), (11, 59), (12, 101), (13, 105), (14, 115), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f88) f31 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 117) (RestInside.out (n := 117) f32 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 118) (ρ' := [(0, 79), (1, 99), (2, 89), (3, 85), (4, 4), (5, 5), (6, 93), (7, 111), (8, 103), (9, 107), (10, 71), (11, 59), (12, 117), (13, 105), (14, 115), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f8c) f32 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 119) (RestInside.out (n := 119) f33 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 120) (ρ' := [(0, 79), (1, 99), (2, 89), (3, 119), (4, 4), (5, 5), (6, 93), (7, 111), (8, 103), (9, 107), (10, 71), (11, 59), (12, 117), (13, 105), (14, 115), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f8f) f33 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 121) (RestInside.out (n := 121) f34 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 122) (ρ' := [(0, 79), (1, 99), (2, 89), (3, 119), (4, 4), (5, 5), (6, 93), (7, 111), (8, 103), (9, 107), (10, 71), (11, 121), (12, 117), (13, 105), (14, 115), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f92) f34 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 123) (RestInside.out (n := 123) f35 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 124) (ρ' := [(0, 79), (1, 99), (2, 89), (3, 119), (4, 4), (5, 5), (6, 93), (7, 111), (8, 123), (9, 107), (10, 71), (11, 121), (12, 117), (13, 105), (14, 115), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f95) f35 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 125) (RestInside.out (n := 125) f36 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 126) (ρ' := [(0, 79), (1, 99), (2, 89), (3, 119), (4, 4), (5, 5), (6, 93), (7, 111), (8, 123), (9, 125), (10, 71), (11, 121), (12, 117), (13, 105), (14, 115), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f98) f36 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 127) (RestInside.out (n := 127) f37 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 128) (ρ' := [(0, 79), (1, 99), (2, 89), (3, 119), (4, 4), (5, 5), (6, 93), (7, 127), (8, 123), (9, 125), (10, 71), (11, 121), (12, 117), (13, 105), (14, 115), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f9b) f37 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 129) (RestInside.out (n := 129) f38 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 130) (ρ' := [(0, 79), (1, 99), (2, 89), (3, 129), (4, 4), (5, 5), (6, 93), (7, 127), (8, 123), (9, 125), (10, 71), (11, 121), (12, 117), (13, 105), (14, 115), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f9f) f38 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 131) (RestInside.out (n := 131) f39 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 132) (ρ' := [(0, 131), (1, 99), (2, 89), (3, 129), (4, 4), (5, 5), (6, 93), (7, 127), (8, 123), (9, 125), (10, 71), (11, 121), (12, 117), (13, 105), (14, 115), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007fa2) f39 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l107f13_2 code

theorem rest_l107f13 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30007f13 bytes_l107f13) (entryMap (live .l107f13))
      82 0x30007f13 bytes_l107f13 b_l107f13 := by
  have f0 : InstrSpec 0x30007f13 [0x4C, 0x8B, 0x44, 0x24, 0x08] (LoadPre 0x30007f13 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x30007f13 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007f13 8 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 8, .rip] :=
    (movR64M64Effect_footprint 0x30007f13 8 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (mov_r64_m64_effect_step 0x30007f13 0x4c (by decide) 0 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x30007f18 [0x48, 0x8B, 0x74, 0x24, 0x10] (LoadPre 0x30007f18 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x30007f18 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007f18 6 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movR64M64Effect_footprint 0x30007f18 6 (.sib 4 none 0 (.d8 0x10))).toInstrSpec (mov_r64_m64_effect_step 0x30007f18 0x48 (by decide) 6 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f2 : InstrSpec 0x30007f1d [0x4D, 0x89, 0xC3] (fun s => s.RIP = 0x30007f1d) (movR64R64Effect 0x30007f1d 11 8)
      [.gpr 8] [] [.reg 11, .rip] :=
    (movR64R64Effect_footprint 0x30007f1d 11 8).toInstrSpec (mov_r64_r64_effect_step 0x30007f1d 0x4d 0xc3 (by decide) (by decide)) pre_rip
  have f3 : InstrSpec 0x30007f20 [0x49, 0xC1, 0xC3, 0x30] (fun s => s.RIP = 0x30007f20) (rolR64Effect 0x30007f20 4 11 48)
      [.gpr 11, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 11, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007f20 4 11 48).toInstrSpec (rol_r64_imm8_effect_step 0x30007f20 0x49 0xc3 0x30 (by decide) (by decide) (by decide)) pre_rip
  have f4 : InstrSpec 0x30007f24 [0x4C, 0x8B, 0x4C, 0x24, 0x18] (LoadPre 0x30007f24 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x30007f24 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007f24 9 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 4] [] [.reg 9, .rip] :=
    (movR64M64Effect_footprint 0x30007f24 9 (.sib 4 none 0 (.d8 0x18))).toInstrSpec (mov_r64_m64_effect_step 0x30007f24 0x4c (by decide) 1 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x30007f29 [0x49, 0x89, 0xF5] (fun s => s.RIP = 0x30007f29) (movR64R64Effect 0x30007f29 13 6)
      [.gpr 6] [] [.reg 13, .rip] :=
    (movR64R64Effect_footprint 0x30007f29 13 6).toInstrSpec (mov_r64_r64_effect_step 0x30007f29 0x49 0xf5 (by decide) (by decide)) pre_rip
  have f6 : InstrSpec 0x30007f2c [0x49, 0xC1, 0xC5, 0x30] (fun s => s.RIP = 0x30007f2c) (rolR64Effect 0x30007f2c 4 13 48)
      [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 13, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007f2c 4 13 48).toInstrSpec (rol_r64_imm8_effect_step 0x30007f2c 0x49 0xc5 0x30 (by decide) (by decide) (by decide)) pre_rip
  have f7 : InstrSpec 0x30007f30 [0x48, 0x8B, 0x7C, 0x24, 0x20] (LoadPre 0x30007f30 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x30007f30 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007f30 7 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (movR64M64Effect_footprint 0x30007f30 7 (.sib 4 none 0 (.d8 0x20))).toInstrSpec (mov_r64_m64_effect_step 0x30007f30 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f8 : InstrSpec 0x30007f35 [0x4D, 0x89, 0xCA] (fun s => s.RIP = 0x30007f35) (movR64R64Effect 0x30007f35 10 9)
      [.gpr 9] [] [.reg 10, .rip] :=
    (movR64R64Effect_footprint 0x30007f35 10 9).toInstrSpec (mov_r64_r64_effect_step 0x30007f35 0x4d 0xca (by decide) (by decide)) pre_rip
  have f9 : InstrSpec 0x30007f38 [0x49, 0xC1, 0xC2, 0x30] (fun s => s.RIP = 0x30007f38) (rolR64Effect 0x30007f38 4 10 48)
      [.gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007f38 4 10 48).toInstrSpec (rol_r64_imm8_effect_step 0x30007f38 0x49 0xc2 0x30 (by decide) (by decide) (by decide)) pre_rip
  have f10 : InstrSpec 0x30007f3c [0x48, 0x8B, 0x4C, 0x24, 0x28] (LoadPre 0x30007f3c (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x30007f3c + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007f3c 1 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movR64M64Effect_footprint 0x30007f3c 1 (.sib 4 none 0 (.d8 0x28))).toInstrSpec (mov_r64_m64_effect_step 0x30007f3c 0x48 (by decide) 1 (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f11 : InstrSpec 0x30007f41 [0x49, 0x89, 0xFF] (fun s => s.RIP = 0x30007f41) (movR64R64Effect 0x30007f41 15 7)
      [.gpr 7] [] [.reg 15, .rip] :=
    (movR64R64Effect_footprint 0x30007f41 15 7).toInstrSpec (mov_r64_r64_effect_step 0x30007f41 0x49 0xff (by decide) (by decide)) pre_rip
  have f12 : InstrSpec 0x30007f44 [0x49, 0xC1, 0xC7, 0x30] (fun s => s.RIP = 0x30007f44) (rolR64Effect 0x30007f44 4 15 48)
      [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 15, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007f44 4 15 48).toInstrSpec (rol_r64_imm8_effect_step 0x30007f44 0x49 0xc7 0x30 (by decide) (by decide) (by decide)) pre_rip
  have f13 : InstrSpec 0x30007f48 [0x48, 0x8B, 0x44, 0x24, 0x38] (LoadPre 0x30007f48 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x30007f48 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007f48 0 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30007f48 0 (.sib 4 none 0 (.d8 0x38))).toInstrSpec (mov_r64_m64_effect_step 0x30007f48 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f14 : InstrSpec 0x30007f4d [0x49, 0x89, 0xCE] (fun s => s.RIP = 0x30007f4d) (movR64R64Effect 0x30007f4d 14 1)
      [.gpr 1] [] [.reg 14, .rip] :=
    (movR64R64Effect_footprint 0x30007f4d 14 1).toInstrSpec (mov_r64_r64_effect_step 0x30007f4d 0x49 0xce (by decide) (by decide)) pre_rip
  have f15 : InstrSpec 0x30007f50 [0x49, 0xC1, 0xC6, 0x30] (fun s => s.RIP = 0x30007f50) (rolR64Effect 0x30007f50 4 14 48)
      [.gpr 14, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 14, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007f50 4 14 48).toInstrSpec (rol_r64_imm8_effect_step 0x30007f50 0x49 0xc6 0x30 (by decide) (by decide) (by decide)) pre_rip
  have f16 : InstrSpec 0x30007f54 [0x48, 0x8B, 0x5C, 0x24, 0x40] (LoadPre 0x30007f54 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x30007f54 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30007f54 3 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (movR64M64Effect_footprint 0x30007f54 3 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (mov_r64_m64_effect_step 0x30007f54 0x48 (by decide) 3 (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f17 : InstrSpec 0x30007f59 [0x48, 0x89, 0xC2] (fun s => s.RIP = 0x30007f59) (movR64R64Effect 0x30007f59 2 0)
      [.gpr 0] [] [.reg 2, .rip] :=
    (movR64R64Effect_footprint 0x30007f59 2 0).toInstrSpec (mov_r64_r64_effect_step 0x30007f59 0x48 0xc2 (by decide) (by decide)) pre_rip
  have f18 : InstrSpec 0x30007f5c [0x48, 0xC1, 0xC2, 0x30] (fun s => s.RIP = 0x30007f5c) (rolR64Effect 0x30007f5c 4 2 48)
      [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    (rolR64Effect_footprint 0x30007f5c 4 2 48).toInstrSpec (rol_r64_imm8_effect_step 0x30007f5c 0x48 0xc2 0x30 (by decide) (by decide) (by decide)) pre_rip
  have f19 : InstrSpec 0x30007f60 [0x4D, 0x31, 0xD8] (fun s => s.RIP = 0x30007f60) (xorR64R64Effect 0x30007f60 8 11)
      [.gpr 8, .gpr 11] [] [.reg 8, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30007f60 8 11).toInstrSpec (xor_r64_r64_effect_step 0x30007f60 0x4d 0xd8 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(4, 4), (5, 5), (8, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f18) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(4, 4), (5, 5), (6, 55), (8, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f1d) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(4, 4), (5, 5), (6, 55), (8, 53), (11, 57), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f20) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(4, 4), (5, 5), (6, 55), (8, 53), (11, 59), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f24) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(4, 4), (5, 5), (6, 55), (8, 53), (9, 61), (11, 59), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f29) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(4, 4), (5, 5), (6, 55), (8, 53), (9, 61), (11, 59), (13, 63), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f2c) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f6 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(4, 4), (5, 5), (6, 55), (8, 53), (9, 61), (11, 59), (13, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f30) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f7 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 68) (ρ' := [(4, 4), (5, 5), (6, 55), (7, 67), (8, 53), (9, 61), (11, 59), (13, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f35) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 69) (RestInside.out (n := 69) f8 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 70) (ρ' := [(4, 4), (5, 5), (6, 55), (7, 67), (8, 53), (9, 61), (10, 69), (11, 59), (13, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f38) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f9 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(4, 4), (5, 5), (6, 55), (7, 67), (8, 53), (9, 61), (10, 71), (11, 59), (13, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f3c) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f10 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(1, 73), (4, 4), (5, 5), (6, 55), (7, 67), (8, 53), (9, 61), (10, 71), (11, 59), (13, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f41) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f11 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(1, 73), (4, 4), (5, 5), (6, 55), (7, 67), (8, 53), (9, 61), (10, 71), (11, 59), (13, 65), (15, 75), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f44) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f12 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(1, 73), (4, 4), (5, 5), (6, 55), (7, 67), (8, 53), (9, 61), (10, 71), (11, 59), (13, 65), (15, 77), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f48) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f13 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 79), (1, 73), (4, 4), (5, 5), (6, 55), (7, 67), (8, 53), (9, 61), (10, 71), (11, 59), (13, 65), (15, 77), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f4d) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.out (n := 81) f14 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 82) (ρ' := [(0, 79), (1, 73), (4, 4), (5, 5), (6, 55), (7, 67), (8, 53), (9, 61), (10, 71), (11, 59), (13, 65), (14, 81), (15, 77), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f50) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 83) (RestInside.out (n := 83) f15 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 84) (ρ' := [(0, 79), (1, 73), (4, 4), (5, 5), (6, 55), (7, 67), (8, 53), (9, 61), (10, 71), (11, 59), (13, 65), (14, 83), (15, 77), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f54) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 85) (RestInside.out (n := 85) f16 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 86) (ρ' := [(0, 79), (1, 73), (3, 85), (4, 4), (5, 5), (6, 55), (7, 67), (8, 53), (9, 61), (10, 71), (11, 59), (13, 65), (14, 83), (15, 77), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f59) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 87) (RestInside.out (n := 87) f17 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 88) (ρ' := [(0, 79), (1, 73), (2, 87), (3, 85), (4, 4), (5, 5), (6, 55), (7, 67), (8, 53), (9, 61), (10, 71), (11, 59), (13, 65), (14, 83), (15, 77), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f5c) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 89) (RestInside.out (n := 89) f18 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 90) (ρ' := [(0, 79), (1, 73), (2, 89), (3, 85), (4, 4), (5, 5), (6, 55), (7, 67), (8, 53), (9, 61), (10, 71), (11, 59), (13, 65), (14, 83), (15, 77), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f60) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 91) (RestInside.out (n := 91) f19 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 92) (ρ' := [(0, 79), (1, 73), (2, 89), (3, 85), (4, 4), (5, 5), (6, 55), (7, 67), (8, 91), (9, 61), (10, 71), (11, 59), (13, 65), (14, 83), (15, 77), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30007f63) f19 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l107f13_1 code

theorem block_l107f13 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l107f13 :=
  Rest.liftedBlock (rest_l107f13 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l107f13 x hx)

theorem rest_l10805f [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x3000805f bytes_l10805f) (entryMap (live .l10805f))
      12 0x3000805f bytes_l10805f b_l10805f := by
  have f0 : InstrSpec 0x3000805f [0x48, 0xC7, 0x44, 0x24, 0x40, 0x00, 0x00, 0x00, 0x00] (StorePre 0x3000805f 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x3000805f + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x3000805f (.sib 4 none 0 (.d8 0x40)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x3000805f (.sib 4 none 0 (.d8 0x40)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x3000805f 0x48 (by decide) (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f1 : InstrSpec 0x30008068 [0x48, 0xC7, 0x44, 0x24, 0x38, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30008068 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x30008068 + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30008068 (.sib 4 none 0 (.d8 0x38)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30008068 (.sib 4 none 0 (.d8 0x38)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30008068 0x48 (by decide) (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f2 : InstrSpec 0x30008071 [0x48, 0xC7, 0x44, 0x24, 0x30, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30008071 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x30008071 + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30008071 (.sib 4 none 0 (.d8 0x30)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30008071 (.sib 4 none 0 (.d8 0x30)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30008071 0x48 (by decide) (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f3 : InstrSpec 0x3000807a [0x48, 0xC7, 0x44, 0x24, 0x28, 0x00, 0x00, 0x00, 0x00] (StorePre 0x3000807a 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x3000807a + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x3000807a (.sib 4 none 0 (.d8 0x28)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x3000807a (.sib 4 none 0 (.d8 0x28)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x3000807a 0x48 (by decide) (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f4 : InstrSpec 0x30008083 [0x48, 0xC7, 0x44, 0x24, 0x20, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30008083 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x30008083 + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30008083 (.sib 4 none 0 (.d8 0x20)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30008083 (.sib 4 none 0 (.d8 0x20)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30008083 0x48 (by decide) (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f5 : InstrSpec 0x3000808c [0x48, 0xC7, 0x44, 0x24, 0x18, 0x00, 0x00, 0x00, 0x00] (StorePre 0x3000808c 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x3000808c + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x3000808c (.sib 4 none 0 (.d8 0x18)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x3000808c (.sib 4 none 0 (.d8 0x18)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x3000808c 0x48 (by decide) (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f6 : InstrSpec 0x30008095 [0x48, 0xC7, 0x44, 0x24, 0x10, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30008095 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x30008095 + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30008095 (.sib 4 none 0 (.d8 0x10)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30008095 (.sib 4 none 0 (.d8 0x10)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30008095 0x48 (by decide) (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f7 : InstrSpec 0x3000809e [0x48, 0xC7, 0x44, 0x24, 0x08, 0x00, 0x00, 0x00, 0x00] (StorePre 0x3000809e 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x3000809e + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x3000809e (.sib 4 none 0 (.d8 0x8)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x3000809e (.sib 4 none 0 (.d8 0x8)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x3000809e 0x48 (by decide) (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f8 : InstrSpec 0x300080a7 [0x4C, 0x8B, 0xA4, 0x24, 0xE8, 0x00, 0x00, 0x00] (LoadPre 0x300080a7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe8)) s (0x300080a7 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x300080a7 12 (.sib 4 none 0 (.d32 0xe8)))
      [.gpr 4] [] [.reg 12, .rip] :=
    (movR64M64Effect_footprint 0x300080a7 12 (.sib 4 none 0 (.d32 0xe8))).toInstrSpec (mov_r64_m64_effect_step 0x300080a7 0x4c (by decide) 4 (.sib 4 none 0 (.d32 0xe8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f9 : InstrSpec 0x300080af [0x4D, 0x85, 0xE4] (fun s => s.RIP = 0x300080af) (testR64R64Effect 0x300080af 12 12)
      [.gpr 12, .gpr 12] [] [.flags, .rip] :=
    (testR64R64Effect_footprint 0x300080af 12 12).toInstrSpec (test_r64_r64_effect_step 0x300080af 0x4d 0xe4 (by decide) (by decide)) pre_rip
  have f10 : InstrSpec 0x300080b2 [0x48, 0x8B, 0xAC, 0x24, 0xF0, 0x00, 0x00, 0x00] (LoadPre 0x300080b2 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xf0)) s (0x300080b2 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x300080b2 5 (.sib 4 none 0 (.d32 0xf0)))
      [.gpr 4] [] [.reg 5, .rip] :=
    (movR64M64Effect_footprint 0x300080b2 5 (.sib 4 none 0 (.d32 0xf0))).toInstrSpec (mov_r64_m64_effect_step 0x300080b2 0x48 (by decide) 5 (.sib 4 none 0 (.d32 0xf0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 53) (RestInside.exec (n := 53) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008068) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 54) (RestInside.exec (n := 54) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008071) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 55) (RestInside.exec (n := 55) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000807a) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 56) (RestInside.exec (n := 56) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008083) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 57) (RestInside.exec (n := 57) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000808c) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 58) (RestInside.exec (n := 58) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008095) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 59) (RestInside.exec (n := 59) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000809e) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 60) (RestInside.exec (n := 60) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300080a7) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f8 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 61), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300080af) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f9 (.flag .ZF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 61), (13, 13), (19, 63), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300080b2) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f10 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (5, 65), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 61), (13, 13), (19, 63), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300080ba) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jcc (n := 67) (jcc_rel32_effect_step 0x300080ba 4 0x401) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem block_l10805f [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l10805f :=
  Rest.liftedBlock (rest_l10805f code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l10805f x hx)

theorem rest_l1080c0 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x300080c0 bytes_l1080c0) (entryMap (live .l1080c0))
      13 0x300080c0 bytes_l1080c0 b_l1080c0 := by
  have f0 : InstrSpec 0x300080c0 [0x48, 0xB8, 0xFC, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x0F] (fun s => s.RIP = 0x300080c0) (movR64Imm64Effect 0x300080c0 0 0xffffffffffffffc)
      [] [] [.reg 0, .rip] :=
    (movR64Imm64Effect_footprint 0x300080c0 0 0xffffffffffffffc).toInstrSpec (mov_r64_imm64_effect_step 0x300080c0 0x48 0xb8 (by decide) (by decide) 0xffffffffffffffc) pre_rip
  have f1 : InstrSpec 0x300080ca [0x48, 0x8B, 0x8C, 0x24, 0x40, 0x01, 0x00, 0x00] (LoadPre 0x300080ca (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x140)) s (0x300080ca + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x300080ca 1 (.sib 4 none 0 (.d32 0x140)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movR64M64Effect_footprint 0x300080ca 1 (.sib 4 none 0 (.d32 0x140))).toInstrSpec (mov_r64_m64_effect_step 0x300080ca 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f2 : InstrSpec 0x300080d2 [0x48, 0x21, 0xC1] (fun s => s.RIP = 0x300080d2) (andR64R64Effect 0x300080d2 1 0)
      [.gpr 1, .gpr 0] [] [.reg 1, .flags, .rip] :=
    (andR64R64Effect_footprint 0x300080d2 1 0).toInstrSpec (and_r64_r64_effect_step 0x300080d2 0x48 0xc1 (by decide) (by decide)) pre_rip
  have f3 : InstrSpec 0x300080d5 [0x48, 0xC1, 0xE1, 0x04] (fun s => s.RIP = 0x300080d5) (shlR64Effect 0x300080d5 4 1 4)
      [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 1, .flags, .rip] :=
    (shlR64Effect_footprint 0x300080d5 4 1 4).toInstrSpec (shl_r64_imm8_effect_step 0x300080d5 0x48 0xe1 0x4 (by decide) (by decide) (by decide)) pre_rip
  have f4 : InstrSpec 0x300080d9 [0x48, 0x01, 0xCD] (fun s => s.RIP = 0x300080d9) (addR64R64Effect 0x300080d9 5 1)
      [.gpr 5, .gpr 1] [] [.reg 5, .flags, .rip] :=
    (addR64R64Effect_footprint 0x300080d9 5 1).toInstrSpec (add_r64_r64_effect_step 0x300080d9 0x48 0xcd (by decide) (by decide)) pre_rip
  have f5 : InstrSpec 0x300080dc [0x48, 0x01, 0xCA] (fun s => s.RIP = 0x300080dc) (addR64R64Effect 0x300080dc 2 1)
      [.gpr 2, .gpr 1] [] [.reg 2, .flags, .rip] :=
    (addR64R64Effect_footprint 0x300080dc 2 1).toInstrSpec (add_r64_r64_effect_step 0x300080dc 0x48 0xca (by decide) (by decide)) pre_rip
  have f6 : InstrSpec 0x300080df [0x48, 0x89, 0x94, 0x24, 0xD8, 0x00, 0x00, 0x00] (StorePre 0x300080df 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd8)) s (0x300080df + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x300080df 2 (.sib 4 none 0 (.d32 0xd8)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300080df 2 (.sib 4 none 0 (.d32 0xd8))).toInstrSpec (mov_m64_r64_effect_step 0x300080df 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0xd8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f7 : InstrSpec 0x300080e7 [0x41, 0xC1, 0xE4, 0x04] (fun s => s.RIP = 0x300080e7) (shlR32Effect 0x300080e7 4 12 4)
      [.gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 12, .flags, .rip] :=
    (shlR32Effect_footprint 0x300080e7 4 12 4).toInstrSpec (shl_r32_imm8_rex_effect_step 0x300080e7 0x41 0xe4 0x4 (by decide) (by decide) (by decide)) pre_rip
  have f8 : InstrSpec 0x300080eb [0x48, 0x8B, 0x9C, 0x24, 0x50, 0x01, 0x00, 0x00] (LoadPre 0x300080eb (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x150)) s (0x300080eb + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x300080eb 3 (.sib 4 none 0 (.d32 0x150)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (movR64M64Effect_footprint 0x300080eb 3 (.sib 4 none 0 (.d32 0x150))).toInstrSpec (mov_r64_m64_effect_step 0x300080eb 0x48 (by decide) 3 (.sib 4 none 0 (.d32 0x150)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f9 : InstrSpec 0x300080f3 [0x45, 0x31, 0xED] (fun s => s.RIP = 0x300080f3) (xorR32R32Effect 0x300080f3 3 13 13)
      [.gpr 13, .gpr 13] [] [.reg 13, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x300080f3 3 13 13).toInstrSpec (xor_r32_r32_rex_effect_step 0x300080f3 0x45 0xed (by decide) (by decide)) pre_rip
  have f10 : InstrSpec 0x300080f6 [0x4C, 0x8D, 0xB4, 0x24, 0x98, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x300080f6) (leaR64Effect 0x300080f6 14 (.sib 4 none 0 (.d32 0x98)))
      [.gpr 4] [] [.reg 14, .rip] :=
    (leaR64Effect_footprint 0x300080f6 14 (.sib 4 none 0 (.d32 0x98))).toInstrSpec (lea_r64_effect_step 0x300080f6 0x4c (by decide) 6 (.sib 4 none 0 (.d32 0x98)) (by decide) (by decide) (by decide)) pre_rip
  have f11 : InstrSpec 0x300080fe [0x4C, 0x8D, 0xBC, 0x24, 0x00, 0x01, 0x00, 0x00] (fun s => s.RIP = 0x300080fe) (leaR64Effect 0x300080fe 15 (.sib 4 none 0 (.d32 0x100)))
      [.gpr 4] [] [.reg 15, .rip] :=
    (leaR64Effect_footprint 0x300080fe 15 (.sib 4 none 0 (.d32 0x100))).toInstrSpec (lea_r64_effect_step 0x300080fe 0x4c (by decide) 7 (.sib 4 none 0 (.d32 0x100)) (by decide) (by decide) (by decide)) pre_rip
  have f12 : InstrSpec 0x30008106 [0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30008106) (fun _ => nopEffect 0x30008106 10)
      [] [] [.rip] :=
    (nopEffect_footprint 0x30008106 10).toInstrSpec (nop_m_effect_step 0x30008106 [0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 53), (2, 2), (4, 4), (5, 5), (9, 9), (12, 12), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300080ca) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 53), (1, 55), (2, 2), (4, 4), (5, 5), (9, 9), (12, 12), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300080d2) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(0, 53), (1, 57), (2, 2), (4, 4), (5, 5), (9, 9), (12, 12), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300080d5) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 53), (1, 59), (2, 2), (4, 4), (5, 5), (9, 9), (12, 12), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300080d9) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(0, 53), (1, 59), (2, 2), (4, 4), (5, 61), (9, 9), (12, 12), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300080dc) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(0, 53), (1, 59), (2, 63), (4, 4), (5, 61), (9, 9), (12, 12), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300080df) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.exec (n := 65) (ρ' := [(0, 53), (1, 59), (2, 63), (4, 4), (5, 61), (9, 9), (12, 12), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300080e7) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 66) (RestInside.out (n := 66) f7 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 67) (ρ' := [(0, 53), (1, 59), (2, 63), (4, 4), (5, 61), (9, 9), (12, 66), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300080eb) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 68) (RestInside.out (n := 68) f8 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 69) (ρ' := [(0, 53), (1, 59), (2, 63), (3, 68), (4, 4), (5, 61), (9, 9), (12, 66), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300080f3) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 70) (RestInside.out (n := 70) f9 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 71) (ρ' := [(0, 53), (1, 59), (2, 63), (3, 68), (4, 4), (5, 61), (9, 9), (12, 66), (13, 70), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300080f6) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 72) (RestInside.out (n := 72) f10 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 73) (ρ' := [(0, 53), (1, 59), (2, 63), (3, 68), (4, 4), (5, 61), (9, 9), (12, 66), (13, 70), (14, 72), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300080fe) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 74) (RestInside.out (n := 74) f11 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 75) (ρ' := [(0, 53), (1, 59), (2, 63), (3, 68), (4, 4), (5, 61), (9, 9), (12, 66), (13, 70), (14, 72), (15, 74), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008106) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 76) (RestInside.exec (n := 76) (ρ' := [(0, 53), (1, 59), (2, 63), (3, 68), (4, 4), (5, 61), (9, 9), (12, 66), (13, 70), (14, 72), (15, 74), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008110) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact Rest.br (n := 77) (by decide) rfl

theorem block_l1080c0 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l1080c0 :=
  Rest.liftedBlock (rest_l1080c0 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l1080c0 x hx)

theorem rest_l108110 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30008110 bytes_l108110) (entryMap (live .l108110))
      15 0x30008110 bytes_l108110 b_l108110 := by
  have f0 : InstrSpec 0x30008110 [0x41, 0x8B, 0x41, 0x10] (LoadPre 0x30008110 (fun s => AddrMode.addr (.base 9 (.d8 0x10)) s (0x30008110 + BitVec.ofNat 64 4)) 4) (movR32M32Effect 0x30008110 0 (.base 9 (.d8 0x10)))
      [.gpr 9] [] [.reg 0, .rip] :=
    (movR32M32Effect_footprint 0x30008110 0 (.base 9 (.d8 0x10))).toInstrSpec (mov_r32_m32_effect_step 0x30008110 0x41 (by decide) 0 (.base 9 (.d8 0x10)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x30008114 [0x49, 0x8B, 0x09] (LoadPre 0x30008114 (fun s => AddrMode.addr (.base 9 .none) s (0x30008114 + BitVec.ofNat 64 3)) 8) (movR64M64Effect 0x30008114 1 (.base 9 .none))
      [.gpr 9] [] [.reg 1, .rip] :=
    (movR64M64Effect_footprint 0x30008114 1 (.base 9 .none)).toInstrSpec (mov_r64_m64_effect_step 0x30008114 0x49 (by decide) 1 (.base 9 .none) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f2 : InstrSpec 0x30008117 [0x41, 0x8B, 0x51, 0x08] (LoadPre 0x30008117 (fun s => AddrMode.addr (.base 9 (.d8 0x8)) s (0x30008117 + BitVec.ofNat 64 4)) 4) (movR32M32Effect 0x30008117 2 (.base 9 (.d8 0x8)))
      [.gpr 9] [] [.reg 2, .rip] :=
    (movR32M32Effect_footprint 0x30008117 2 (.base 9 (.d8 0x8))).toInstrSpec (mov_r32_m32_effect_step 0x30008117 0x41 (by decide) 2 (.base 9 (.d8 0x8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x3000811b [0x41, 0x8B, 0x71, 0x0C] (LoadPre 0x3000811b (fun s => AddrMode.addr (.base 9 (.d8 0xc)) s (0x3000811b + BitVec.ofNat 64 4)) 4) (movR32M32Effect 0x3000811b 6 (.base 9 (.d8 0xc)))
      [.gpr 9] [] [.reg 6, .rip] :=
    (movR32M32Effect_footprint 0x3000811b 6 (.base 9 (.d8 0xc))).toInstrSpec (mov_r32_m32_effect_step 0x3000811b 0x41 (by decide) 6 (.base 9 (.d8 0xc)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f4 : InstrSpec 0x3000811f [0x01, 0xC6] (fun s => s.RIP = 0x3000811f) (addR32R32Effect 0x3000811f 2 6 0)
      [.gpr 6, .gpr 0] [] [.reg 6, .flags, .rip] :=
    (addR32R32Effect_footprint 0x3000811f 2 6 0).toInstrSpec (add_r32_r32_effect_step 0x3000811f 0xc6 (by decide)) pre_rip
  have f5 : InstrSpec 0x30008121 [0x0F, 0xCE] (fun s => s.RIP = 0x30008121) (bswapR32Effect 0x30008121 2 6)
      [.gpr 6] [] [.reg 6, .rip] :=
    (bswapR32Effect_footprint 0x30008121 2 6).toInstrSpec (bswap_r32_effect_step 0x30008121 0xce (by decide)) pre_rip
  have f6 : InstrSpec 0x30008123 [0xFF, 0xC0] (fun s => s.RIP = 0x30008123) (incR32Effect 0x30008123 2 0)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    (incR32Effect_footprint 0x30008123 2 0).toInstrSpec (inc_r32_effect_step 0x30008123 0xc0 (by decide) (by decide)) pre_rip
  have f7 : InstrSpec 0x30008125 [0x41, 0x89, 0x41, 0x10] (StorePre 0x30008125 4 (fun s => AddrMode.addr (.base 9 (.d8 0x10)) s (0x30008125 + BitVec.ofNat 64 4)) 4) (movM32R32Effect 0x30008125 0 (.base 9 (.d8 0x10)))
      [.gpr 0, .gpr 9] [] [.rip] :=
    (movM32R32Effect_footprint 0x30008125 0 (.base 9 (.d8 0x10))).toInstrSpec (mov_m32_r32_effect_step 0x30008125 0x41 (by decide) 0 (.base 9 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f8 : InstrSpec 0x30008129 [0x48, 0x89, 0x8C, 0x24, 0x00, 0x01, 0x00, 0x00] (StorePre 0x30008129 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x100)) s (0x30008129 + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x30008129 1 (.sib 4 none 0 (.d32 0x100)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30008129 1 (.sib 4 none 0 (.d32 0x100))).toInstrSpec (mov_m64_r64_effect_step 0x30008129 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0x100)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f9 : InstrSpec 0x30008131 [0x89, 0x94, 0x24, 0x08, 0x01, 0x00, 0x00] (StorePre 0x30008131 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x108)) s (0x30008131 + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30008131 2 (.sib 4 none 0 (.d32 0x108)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30008131 2 (.sib 4 none 0 (.d32 0x108))).toInstrSpec (mov_m32_r32_low_effect_step 0x30008131 2 (.sib 4 none 0 (.d32 0x108)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f10 : InstrSpec 0x30008138 [0x89, 0xB4, 0x24, 0x0C, 0x01, 0x00, 0x00] (StorePre 0x30008138 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x10c)) s (0x30008138 + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30008138 6 (.sib 4 none 0 (.d32 0x10c)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30008138 6 (.sib 4 none 0 (.d32 0x10c))).toInstrSpec (mov_m32_r32_low_effect_step 0x30008138 6 (.sib 4 none 0 (.d32 0x10c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f11 : InstrSpec 0x3000813f [0x4C, 0x89, 0xF7] (fun s => s.RIP = 0x3000813f) (movR64R64Effect 0x3000813f 7 14)
      [.gpr 14] [] [.reg 7, .rip] :=
    (movR64R64Effect_footprint 0x3000813f 7 14).toInstrSpec (mov_r64_r64_effect_step 0x3000813f 0x4c 0xf7 (by decide) (by decide)) pre_rip
  have f12 : InstrSpec 0x30008142 [0x48, 0x89, 0xDE] (fun s => s.RIP = 0x30008142) (movR64R64Effect 0x30008142 6 3)
      [.gpr 3] [] [.reg 6, .rip] :=
    (movR64R64Effect_footprint 0x30008142 6 3).toInstrSpec (mov_r64_r64_effect_step 0x30008142 0x48 0xde (by decide) (by decide)) pre_rip
  have f13 : InstrSpec 0x30008145 [0x4C, 0x89, 0xFA] (fun s => s.RIP = 0x30008145) (movR64R64Effect 0x30008145 2 15)
      [.gpr 15] [] [.reg 2, .rip] :=
    (movR64R64Effect_footprint 0x30008145 2 15).toInstrSpec (mov_r64_r64_effect_step 0x30008145 0x4c 0xfa (by decide) (by decide)) pre_rip
  have f14 : InstrSpec 0x30008148 [0xE8, 0xB3, 0xCF, 0xFF, 0xFF] (PushPre 0x30008148 5) (callEffect (fun _ => 0x30005100) 0x3000814d)
      [.gpr 4] [] [.reg 4, .rip] :=
    (callEffect_footprint 0x30008148 0x30005100 0x3000814d).toInstrSpec (call_rel32_effect_step 0x30008148 0xffffcfb3 (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 53), (3, 3), (4, 4), (5, 5), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008114) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 53), (1, 55), (3, 3), (4, 4), (5, 5), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008117) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(0, 53), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000811b) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 53), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 59), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000811f) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(0, 53), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 61), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008121) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(0, 53), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008123) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f6 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 65), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008125) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.exec (n := 67) (ρ' := [(0, 65), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008129) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 68) (RestInside.exec (n := 68) (ρ' := [(0, 65), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008131) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 69) (RestInside.exec (n := 69) (ρ' := [(0, 65), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008138) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 70) (RestInside.exec (n := 70) (ρ' := [(0, 65), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000813f) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f11 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 65), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 71), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008142) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f12 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(0, 65), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 73), (7, 71), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008145) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f13 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(0, 65), (1, 55), (2, 75), (3, 3), (4, 4), (5, 5), (6, 73), (7, 71), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008148) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f14 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 65), (1, 55), (2, 75), (3, 3), (4, 77), (5, 5), (6, 73), (7, 71), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30005100) f14 (fun _ _ => rfl) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 79) (by decide) (by decide) rfl rfl

theorem block_l108110 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l108110 :=
  Rest.liftedBlock (rest_l108110 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l108110 x hx)

theorem rest_l10814d [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x3000814d bytes_l10814d) (entryMap (live .l10814d))
      8 0x3000814d bytes_l10814d b_l10814d := by
  have f0 : InstrSpec 0x3000814d [0x4C, 0x8B, 0x8C, 0x24, 0xF8, 0x00, 0x00, 0x00] (LoadPre 0x3000814d (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xf8)) s (0x3000814d + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x3000814d 9 (.sib 4 none 0 (.d32 0xf8)))
      [.gpr 4] [] [.reg 9, .rip] :=
    (movR64M64Effect_footprint 0x3000814d 9 (.sib 4 none 0 (.d32 0xf8))).toInstrSpec (mov_r64_m64_effect_step 0x3000814d 0x4c (by decide) 1 (.sib 4 none 0 (.d32 0xf8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x30008155 [0x48, 0x8B, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00] (LoadPre 0x30008155 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x98)) s (0x30008155 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30008155 0 (.sib 4 none 0 (.d32 0x98)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30008155 0 (.sib 4 none 0 (.d32 0x98))).toInstrSpec (mov_r64_m64_effect_step 0x30008155 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x98)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f2 : InstrSpec 0x3000815d [0x48, 0x8B, 0x8C, 0x24, 0xA0, 0x00, 0x00, 0x00] (LoadPre 0x3000815d (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa0)) s (0x3000815d + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x3000815d 1 (.sib 4 none 0 (.d32 0xa0)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movR64M64Effect_footprint 0x3000815d 1 (.sib 4 none 0 (.d32 0xa0))).toInstrSpec (mov_r64_m64_effect_step 0x3000815d 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0xa0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x30008165 [0x4A, 0x89, 0x4C, 0x2C, 0x10] (StorePre 0x30008165 5 (fun s => AddrMode.addr (.sib 4 (some 13) 0 (.d8 0x10)) s (0x30008165 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30008165 1 (.sib 4 (some 13) 0 (.d8 0x10)))
      [.gpr 1, .gpr 4, .gpr 13] [] [.rip] :=
    (movM64R64Effect_footprint 0x30008165 1 (.sib 4 (some 13) 0 (.d8 0x10))).toInstrSpec (mov_m64_r64_effect_step 0x30008165 0x4a (by decide) 1 (.sib 4 (some 13) 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f4 : InstrSpec 0x3000816a [0x4A, 0x89, 0x44, 0x2C, 0x08] (StorePre 0x3000816a 5 (fun s => AddrMode.addr (.sib 4 (some 13) 0 (.d8 0x8)) s (0x3000816a + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x3000816a 0 (.sib 4 (some 13) 0 (.d8 0x8)))
      [.gpr 0, .gpr 4, .gpr 13] [] [.rip] :=
    (movM64R64Effect_footprint 0x3000816a 0 (.sib 4 (some 13) 0 (.d8 0x8))).toInstrSpec (mov_m64_r64_effect_step 0x3000816a 0x4a (by decide) 0 (.sib 4 (some 13) 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f5 : InstrSpec 0x3000816f [0x49, 0x83, 0xC5, 0x10] (fun s => s.RIP = 0x3000816f) (addR64Imm8Effect 0x3000816f 13 0x10)
      [.gpr 13] [] [.reg 13, .flags, .rip] :=
    (addR64Imm8Effect_footprint 0x3000816f 13 0x10).toInstrSpec (add_r64_imm8_effect_step 0x3000816f 0x49 0xc5 0x10 (by decide) (by decide) (by decide)) pre_rip
  have f6 : InstrSpec 0x30008173 [0x4D, 0x39, 0xEC] (fun s => s.RIP = 0x30008173) (cmpR64R64Effect 0x30008173 12 13)
      [.gpr 12, .gpr 13] [] [.flags, .rip] :=
    (cmpR64R64Effect_footprint 0x30008173 12 13).toInstrSpec (cmp_r64_r64_effect_step 0x30008173 0x4d 0xec (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(3, 3), (4, 4), (5, 5), (9, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008155) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 55), (3, 3), (4, 4), (5, 5), (9, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000815d) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(0, 55), (1, 57), (3, 3), (4, 4), (5, 5), (9, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008165) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.exec (n := 59) (ρ' := [(0, 55), (1, 57), (3, 3), (4, 4), (5, 5), (9, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000816a) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 60) (RestInside.exec (n := 60) (ρ' := [(0, 55), (1, 57), (3, 3), (4, 4), (5, 5), (9, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000816f) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f5 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(0, 55), (1, 57), (3, 3), (4, 4), (5, 5), (9, 53), (12, 12), (13, 61), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008173) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f6 (.flag .ZF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(0, 55), (1, 57), (3, 3), (4, 4), (5, 5), (9, 53), (12, 12), (13, 61), (14, 14), (15, 15), (19, 63), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008176) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jcc (n := 65) (jcc_rel8_effect_step 0x30008176 5 0x98) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem block_l10814d [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l10814d :=
  Rest.liftedBlock (rest_l10814d code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l10814d x hx)

theorem rest_l108178_3 [Bindings] (code : CodeMap) :
    Rest (n := 153) code lifted (codeRange 0x30008178 bytes_l108178) [(0, 149), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (19, 151), (22, 22), (39, 39), (50, 50), (51, 51)]
      1 0x30008293 bytes_l108178_3 b_l108178_3 := by
  exact Rest.jcc (n := 153) (jcc_rel32_effect_step 0x30008293 4 0x228) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem rest_l108178_2 [Bindings] (code : CodeMap) :
    Rest (n := 128) code lifted (codeRange 0x30008178 bytes_l108178) [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 125), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]
      21 0x30008239 bytes_l108178_2 b_l108178_2 := by
  have f40 : InstrSpec 0x30008239 [0x0F, 0xB6, 0xB4, 0x24, 0x80, 0x00, 0x00, 0x00] (LoadPre 0x30008239 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x30008239 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008239 8 6 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x30008239 8 6 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (movzx_r32_m8_effect_step 0x30008239 6 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f41 : InstrSpec 0x30008241 [0x40, 0x88, 0x70, 0x01] (StorePre 0x30008241 4 (fun s => AddrMode.addr (.base 0 (.d8 0x1)) s (0x30008241 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008241 4 6 (.base 0 (.d8 0x1)))
      [.gpr 6, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008241 4 6 (.base 0 (.d8 0x1))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008241 0x40 (by decide) 6 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f42 : InstrSpec 0x30008245 [0x0F, 0xB6, 0x74, 0x24, 0x78] (LoadPre 0x30008245 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x30008245 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30008245 5 6 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x30008245 5 6 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (movzx_r32_m8_effect_step 0x30008245 6 (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f43 : InstrSpec 0x3000824a [0x40, 0x88, 0x70, 0x02] (StorePre 0x3000824a 4 (fun s => AddrMode.addr (.base 0 (.d8 0x2)) s (0x3000824a + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000824a 4 6 (.base 0 (.d8 0x2)))
      [.gpr 6, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000824a 4 6 (.base 0 (.d8 0x2))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000824a 0x40 (by decide) 6 (.base 0 (.d8 0x2)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f44 : InstrSpec 0x3000824e [0x0F, 0xB6, 0xB4, 0x24, 0x90, 0x00, 0x00, 0x00] (LoadPre 0x3000824e (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s (0x3000824e + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x3000824e 8 6 (.sib 4 none 0 (.d32 0x90)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x3000824e 8 6 (.sib 4 none 0 (.d32 0x90))).toInstrSpec (movzx_r32_m8_effect_step 0x3000824e 6 (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f45 : InstrSpec 0x30008256 [0x40, 0x88, 0x70, 0x03] (StorePre 0x30008256 4 (fun s => AddrMode.addr (.base 0 (.d8 0x3)) s (0x30008256 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008256 4 6 (.base 0 (.d8 0x3)))
      [.gpr 6, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008256 4 6 (.base 0 (.d8 0x3))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008256 0x40 (by decide) 6 (.base 0 (.d8 0x3)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f46 : InstrSpec 0x3000825a [0x40, 0x88, 0x78, 0x04] (StorePre 0x3000825a 4 (fun s => AddrMode.addr (.base 0 (.d8 0x4)) s (0x3000825a + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000825a 4 7 (.base 0 (.d8 0x4)))
      [.gpr 7, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000825a 4 7 (.base 0 (.d8 0x4))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000825a 0x40 (by decide) 7 (.base 0 (.d8 0x4)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f47 : InstrSpec 0x3000825e [0x44, 0x88, 0x40, 0x05] (StorePre 0x3000825e 4 (fun s => AddrMode.addr (.base 0 (.d8 0x5)) s (0x3000825e + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000825e 4 8 (.base 0 (.d8 0x5)))
      [.gpr 8, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000825e 4 8 (.base 0 (.d8 0x5))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000825e 0x44 (by decide) 0 (.base 0 (.d8 0x5)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f48 : InstrSpec 0x30008262 [0x44, 0x88, 0x48, 0x06] (StorePre 0x30008262 4 (fun s => AddrMode.addr (.base 0 (.d8 0x6)) s (0x30008262 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008262 4 9 (.base 0 (.d8 0x6)))
      [.gpr 9, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008262 4 9 (.base 0 (.d8 0x6))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008262 0x44 (by decide) 1 (.base 0 (.d8 0x6)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f49 : InstrSpec 0x30008266 [0x44, 0x88, 0x50, 0x07] (StorePre 0x30008266 4 (fun s => AddrMode.addr (.base 0 (.d8 0x7)) s (0x30008266 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008266 4 10 (.base 0 (.d8 0x7)))
      [.gpr 10, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008266 4 10 (.base 0 (.d8 0x7))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008266 0x44 (by decide) 2 (.base 0 (.d8 0x7)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f50 : InstrSpec 0x3000826a [0x44, 0x88, 0x58, 0x08] (StorePre 0x3000826a 4 (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s (0x3000826a + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000826a 4 11 (.base 0 (.d8 0x8)))
      [.gpr 11, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000826a 4 11 (.base 0 (.d8 0x8))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000826a 0x44 (by decide) 3 (.base 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f51 : InstrSpec 0x3000826e [0x88, 0x58, 0x09] (StorePre 0x3000826e 3 (fun s => AddrMode.addr (.base 0 (.d8 0x9)) s (0x3000826e + BitVec.ofNat 64 3)) 1) (movM8R8Effect 0x3000826e 3 3 (.base 0 (.d8 0x9)))
      [.gpr 3, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000826e 3 3 (.base 0 (.d8 0x9))).toInstrSpec (mov_m8_r8_effect_step 0x3000826e 3 (by decide) (.base 0 (.d8 0x9)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f52 : InstrSpec 0x30008271 [0x40, 0x88, 0x68, 0x0A] (StorePre 0x30008271 4 (fun s => AddrMode.addr (.base 0 (.d8 0xa)) s (0x30008271 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008271 4 5 (.base 0 (.d8 0xa)))
      [.gpr 5, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008271 4 5 (.base 0 (.d8 0xa))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008271 0x40 (by decide) 5 (.base 0 (.d8 0xa)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f53 : InstrSpec 0x30008275 [0x44, 0x88, 0x70, 0x0B] (StorePre 0x30008275 4 (fun s => AddrMode.addr (.base 0 (.d8 0xb)) s (0x30008275 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008275 4 14 (.base 0 (.d8 0xb)))
      [.gpr 14, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008275 4 14 (.base 0 (.d8 0xb))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008275 0x44 (by decide) 6 (.base 0 (.d8 0xb)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f54 : InstrSpec 0x30008279 [0x44, 0x88, 0x78, 0x0C] (StorePre 0x30008279 4 (fun s => AddrMode.addr (.base 0 (.d8 0xc)) s (0x30008279 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008279 4 15 (.base 0 (.d8 0xc)))
      [.gpr 15, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008279 4 15 (.base 0 (.d8 0xc))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008279 0x44 (by decide) 7 (.base 0 (.d8 0xc)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f55 : InstrSpec 0x3000827d [0x44, 0x88, 0x60, 0x0D] (StorePre 0x3000827d 4 (fun s => AddrMode.addr (.base 0 (.d8 0xd)) s (0x3000827d + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000827d 4 12 (.base 0 (.d8 0xd)))
      [.gpr 12, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000827d 4 12 (.base 0 (.d8 0xd))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000827d 0x44 (by decide) 4 (.base 0 (.d8 0xd)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f56 : InstrSpec 0x30008281 [0x44, 0x88, 0x68, 0x0E] (StorePre 0x30008281 4 (fun s => AddrMode.addr (.base 0 (.d8 0xe)) s (0x30008281 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008281 4 13 (.base 0 (.d8 0xe)))
      [.gpr 13, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008281 4 13 (.base 0 (.d8 0xe))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008281 0x44 (by decide) 5 (.base 0 (.d8 0xe)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f57 : InstrSpec 0x30008285 [0x88, 0x48, 0x0F] (StorePre 0x30008285 3 (fun s => AddrMode.addr (.base 0 (.d8 0xf)) s (0x30008285 + BitVec.ofNat 64 3)) 1) (movM8R8Effect 0x30008285 3 1 (.base 0 (.d8 0xf)))
      [.gpr 1, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008285 3 1 (.base 0 (.d8 0xf))).toInstrSpec (mov_m8_r8_effect_step 0x30008285 1 (by decide) (.base 0 (.d8 0xf)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f58 : InstrSpec 0x30008288 [0x48, 0x8B, 0x84, 0x24, 0xE8, 0x00, 0x00, 0x00] (LoadPre 0x30008288 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe8)) s (0x30008288 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30008288 0 (.sib 4 none 0 (.d32 0xe8)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30008288 0 (.sib 4 none 0 (.d32 0xe8))).toInstrSpec (mov_r64_m64_effect_step 0x30008288 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0xe8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f59 : InstrSpec 0x30008290 [0x83, 0xF8, 0x01] (fun s => s.RIP = 0x30008290) (cmpR32Imm8Effect 0x30008290 3 0 0x1)
      [.gpr 0] [] [.flags, .rip] :=
    (cmpR32Imm8Effect_footprint 0x30008290 3 0 0x1).toInstrSpec (cmp_r32_imm8_effect_step 0x30008290 0xf8 0x1 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 128) (RestInside.out (n := 128) f40 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 129) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 128), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008241) f40 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 130) (RestInside.exec (n := 130) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 128), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008245) f41 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 131) (RestInside.out (n := 131) f42 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 132) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 131), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000824a) f42 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 133) (RestInside.exec (n := 133) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 131), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000824e) f43 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 134) (RestInside.out (n := 134) f44 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 135) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008256) f44 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 136) (RestInside.exec (n := 136) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000825a) f45 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 137) (RestInside.exec (n := 137) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000825e) f46 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 138) (RestInside.exec (n := 138) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008262) f47 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 139) (RestInside.exec (n := 139) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008266) f48 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 140) (RestInside.exec (n := 140) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000826a) f49 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 141) (RestInside.exec (n := 141) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000826e) f50 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 142) (RestInside.exec (n := 142) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008271) f51 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 143) (RestInside.exec (n := 143) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008275) f52 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 144) (RestInside.exec (n := 144) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008279) f53 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 145) (RestInside.exec (n := 145) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000827d) f54 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 146) (RestInside.exec (n := 146) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008281) f55 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 147) (RestInside.exec (n := 147) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008285) f56 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 148) (RestInside.exec (n := 148) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008288) f57 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 149) (RestInside.out (n := 149) f58 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 150) (ρ' := [(0, 149), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008290) f58 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 151) (RestInside.out (n := 151) f59 (.flag .ZF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 152) (ρ' := [(0, 149), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (19, 151), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008293) f59 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l108178_3 code

theorem rest_l108178_1 [Bindings] (code : CodeMap) :
    Rest (n := 89) code lifted (codeRange 0x30008178 bytes_l108178) [(0, 70), (1, 60), (4, 4), (5, 5), (7, 75), (8, 79), (9, 83), (10, 87), (22, 22), (39, 39), (50, 50), (51, 51)]
      41 0x300081d8 bytes_l108178_1 b_l108178_1 := by
  have f20 : InstrSpec 0x300081d8 [0x44, 0x0F, 0xB6, 0x5C, 0x24, 0x10] (LoadPre 0x300081d8 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x300081d8 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300081d8 6 11 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 4] [] [.reg 11, .rip] :=
    (movzxR32M8Effect_footprint 0x300081d8 6 11 (.sib 4 none 0 (.d8 0x10))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300081d8 0x44 (by decide) 3 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f21 : InstrSpec 0x300081de [0x44, 0x32, 0x5D, 0x08] (LoadPre 0x300081de (fun s => AddrMode.addr (.base 5 (.d8 0x8)) s (0x300081de + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300081de 4 11 (.base 5 (.d8 0x8)))
      [.gpr 11, .gpr 5] [] [.reg 11, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300081de 4 11 (.base 5 (.d8 0x8))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300081de 0x44 (by decide) 3 (.base 5 (.d8 0x8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f22 : InstrSpec 0x300081e2 [0x0F, 0xB6, 0x5C, 0x24, 0x11] (LoadPre 0x300081e2 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x11)) s (0x300081e2 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x300081e2 5 3 (.sib 4 none 0 (.d8 0x11)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (movzxR32M8Effect_footprint 0x300081e2 5 3 (.sib 4 none 0 (.d8 0x11))).toInstrSpec (movzx_r32_m8_effect_step 0x300081e2 3 (.sib 4 none 0 (.d8 0x11)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f23 : InstrSpec 0x300081e7 [0x32, 0x5D, 0x09] (LoadPre 0x300081e7 (fun s => AddrMode.addr (.base 5 (.d8 0x9)) s (0x300081e7 + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x300081e7 3 3 (.base 5 (.d8 0x9)))
      [.gpr 3, .gpr 5] [] [.reg 3, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300081e7 3 3 (.base 5 (.d8 0x9))).toInstrSpec (xor_r8_m8_effect_step 0x300081e7 3 (by decide) (.base 5 (.d8 0x9)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f24 : InstrSpec 0x300081ea [0x48, 0x89, 0xEA] (fun s => s.RIP = 0x300081ea) (movR64R64Effect 0x300081ea 2 5)
      [.gpr 5] [] [.reg 2, .rip] :=
    (movR64R64Effect_footprint 0x300081ea 2 5).toInstrSpec (mov_r64_r64_effect_step 0x300081ea 0x48 0xea (by decide) (by decide)) pre_rip
  have f25 : InstrSpec 0x300081ed [0x0F, 0xB6, 0x6C, 0x24, 0x12] (LoadPre 0x300081ed (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x12)) s (0x300081ed + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x300081ed 5 5 (.sib 4 none 0 (.d8 0x12)))
      [.gpr 4] [] [.reg 5, .rip] :=
    (movzxR32M8Effect_footprint 0x300081ed 5 5 (.sib 4 none 0 (.d8 0x12))).toInstrSpec (movzx_r32_m8_effect_step 0x300081ed 5 (.sib 4 none 0 (.d8 0x12)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f26 : InstrSpec 0x300081f2 [0x40, 0x32, 0x6A, 0x0A] (LoadPre 0x300081f2 (fun s => AddrMode.addr (.base 2 (.d8 0xa)) s (0x300081f2 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300081f2 4 5 (.base 2 (.d8 0xa)))
      [.gpr 5, .gpr 2] [] [.reg 5, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300081f2 4 5 (.base 2 (.d8 0xa))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300081f2 0x40 (by decide) 5 (.base 2 (.d8 0xa)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f27 : InstrSpec 0x300081f6 [0x44, 0x0F, 0xB6, 0x74, 0x24, 0x13] (LoadPre 0x300081f6 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x13)) s (0x300081f6 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300081f6 6 14 (.sib 4 none 0 (.d8 0x13)))
      [.gpr 4] [] [.reg 14, .rip] :=
    (movzxR32M8Effect_footprint 0x300081f6 6 14 (.sib 4 none 0 (.d8 0x13))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300081f6 0x44 (by decide) 6 (.sib 4 none 0 (.d8 0x13)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f28 : InstrSpec 0x300081fc [0x44, 0x32, 0x72, 0x0B] (LoadPre 0x300081fc (fun s => AddrMode.addr (.base 2 (.d8 0xb)) s (0x300081fc + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300081fc 4 14 (.base 2 (.d8 0xb)))
      [.gpr 14, .gpr 2] [] [.reg 14, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300081fc 4 14 (.base 2 (.d8 0xb))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300081fc 0x44 (by decide) 6 (.base 2 (.d8 0xb)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f29 : InstrSpec 0x30008200 [0x44, 0x0F, 0xB6, 0x7C, 0x24, 0x14] (LoadPre 0x30008200 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s (0x30008200 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008200 6 15 (.sib 4 none 0 (.d8 0x14)))
      [.gpr 4] [] [.reg 15, .rip] :=
    (movzxR32M8Effect_footprint 0x30008200 6 15 (.sib 4 none 0 (.d8 0x14))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008200 0x44 (by decide) 7 (.sib 4 none 0 (.d8 0x14)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f30 : InstrSpec 0x30008206 [0x44, 0x32, 0x7A, 0x0C] (LoadPre 0x30008206 (fun s => AddrMode.addr (.base 2 (.d8 0xc)) s (0x30008206 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008206 4 15 (.base 2 (.d8 0xc)))
      [.gpr 15, .gpr 2] [] [.reg 15, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008206 4 15 (.base 2 (.d8 0xc))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008206 0x44 (by decide) 7 (.base 2 (.d8 0xc)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f31 : InstrSpec 0x3000820a [0x44, 0x0F, 0xB6, 0x64, 0x24, 0x15] (LoadPre 0x3000820a (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x15)) s (0x3000820a + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x3000820a 6 12 (.sib 4 none 0 (.d8 0x15)))
      [.gpr 4] [] [.reg 12, .rip] :=
    (movzxR32M8Effect_footprint 0x3000820a 6 12 (.sib 4 none 0 (.d8 0x15))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000820a 0x44 (by decide) 4 (.sib 4 none 0 (.d8 0x15)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f32 : InstrSpec 0x30008210 [0x44, 0x32, 0x62, 0x0D] (LoadPre 0x30008210 (fun s => AddrMode.addr (.base 2 (.d8 0xd)) s (0x30008210 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008210 4 12 (.base 2 (.d8 0xd)))
      [.gpr 12, .gpr 2] [] [.reg 12, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008210 4 12 (.base 2 (.d8 0xd))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008210 0x44 (by decide) 4 (.base 2 (.d8 0xd)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f33 : InstrSpec 0x30008214 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x16] (LoadPre 0x30008214 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x16)) s (0x30008214 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008214 6 13 (.sib 4 none 0 (.d8 0x16)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008214 6 13 (.sib 4 none 0 (.d8 0x16))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008214 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x16)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f34 : InstrSpec 0x3000821a [0x44, 0x32, 0x6A, 0x0E] (LoadPre 0x3000821a (fun s => AddrMode.addr (.base 2 (.d8 0xe)) s (0x3000821a + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000821a 4 13 (.base 2 (.d8 0xe)))
      [.gpr 13, .gpr 2] [] [.reg 13, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000821a 4 13 (.base 2 (.d8 0xe))).toInstrSpec (xor_r8_m8_rex_effect_step 0x3000821a 0x44 (by decide) 5 (.base 2 (.d8 0xe)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f35 : InstrSpec 0x3000821e [0x0F, 0xB6, 0x4C, 0x24, 0x17] (LoadPre 0x3000821e (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x17)) s (0x3000821e + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x3000821e 5 1 (.sib 4 none 0 (.d8 0x17)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x3000821e 5 1 (.sib 4 none 0 (.d8 0x17))).toInstrSpec (movzx_r32_m8_effect_step 0x3000821e 1 (.sib 4 none 0 (.d8 0x17)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f36 : InstrSpec 0x30008223 [0x32, 0x4A, 0x0F] (LoadPre 0x30008223 (fun s => AddrMode.addr (.base 2 (.d8 0xf)) s (0x30008223 + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x30008223 3 1 (.base 2 (.d8 0xf)))
      [.gpr 1, .gpr 2] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008223 3 1 (.base 2 (.d8 0xf))).toInstrSpec (xor_r8_m8_effect_step 0x30008223 1 (by decide) (.base 2 (.d8 0xf)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f37 : InstrSpec 0x30008226 [0x48, 0x8B, 0x84, 0x24, 0xD8, 0x00, 0x00, 0x00] (LoadPre 0x30008226 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd8)) s (0x30008226 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30008226 0 (.sib 4 none 0 (.d32 0xd8)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30008226 0 (.sib 4 none 0 (.d32 0xd8))).toInstrSpec (mov_r64_m64_effect_step 0x30008226 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0xd8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f38 : InstrSpec 0x3000822e [0x0F, 0xB6, 0xB4, 0x24, 0x88, 0x00, 0x00, 0x00] (LoadPre 0x3000822e (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x3000822e + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x3000822e 8 6 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x3000822e 8 6 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (movzx_r32_m8_effect_step 0x3000822e 6 (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f39 : InstrSpec 0x30008236 [0x40, 0x88, 0x30] (StorePre 0x30008236 3 (fun s => AddrMode.addr (.base 0 .none) s (0x30008236 + BitVec.ofNat 64 3)) 1) (movM8R8Effect 0x30008236 3 6 (.base 0 .none))
      [.gpr 6, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008236 3 6 (.base 0 .none)).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008236 0x40 (by decide) 6 (.base 0 .none) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 89) (RestInside.out (n := 89) f20 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 90) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (7, 75), (8, 79), (9, 83), (10, 87), (11, 89), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300081de) f20 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 91) (RestInside.out (n := 91) f21 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 92) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300081e2) f21 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 93) (RestInside.out (n := 93) f22 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 94) (ρ' := [(0, 70), (1, 60), (3, 93), (4, 4), (5, 5), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300081e7) f22 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 95) (RestInside.out (n := 95) f23 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 96) (ρ' := [(0, 70), (1, 60), (3, 95), (4, 4), (5, 5), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300081ea) f23 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 97) (RestInside.out (n := 97) f24 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 98) (ρ' := [(0, 70), (1, 60), (2, 97), (3, 95), (4, 4), (5, 5), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300081ed) f24 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 99) (RestInside.out (n := 99) f25 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 100) (ρ' := [(0, 70), (1, 60), (2, 97), (3, 95), (4, 4), (5, 99), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300081f2) f25 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 101) (RestInside.out (n := 101) f26 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 102) (ρ' := [(0, 70), (1, 60), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300081f6) f26 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 103) (RestInside.out (n := 103) f27 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 104) (ρ' := [(0, 70), (1, 60), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (14, 103), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300081fc) f27 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 105) (RestInside.out (n := 105) f28 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 106) (ρ' := [(0, 70), (1, 60), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (14, 105), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008200) f28 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 107) (RestInside.out (n := 107) f29 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 108) (ρ' := [(0, 70), (1, 60), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (14, 105), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008206) f29 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 109) (RestInside.out (n := 109) f30 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 110) (ρ' := [(0, 70), (1, 60), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000820a) f30 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 111) (RestInside.out (n := 111) f31 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 112) (ρ' := [(0, 70), (1, 60), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008210) f31 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 113) (RestInside.out (n := 113) f32 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 114) (ρ' := [(0, 70), (1, 60), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008214) f32 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 115) (RestInside.out (n := 115) f33 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 116) (ρ' := [(0, 70), (1, 60), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 115), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000821a) f33 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 117) (RestInside.out (n := 117) f34 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 118) (ρ' := [(0, 70), (1, 60), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000821e) f34 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 119) (RestInside.out (n := 119) f35 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 120) (ρ' := [(0, 70), (1, 119), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008223) f35 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 121) (RestInside.out (n := 121) f36 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 122) (ρ' := [(0, 70), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008226) f36 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 123) (RestInside.out (n := 123) f37 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 124) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000822e) f37 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 125) (RestInside.out (n := 125) f38 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 126) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 125), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008236) f38 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 127) (RestInside.exec (n := 127) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 125), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008239) f39 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l108178_2 code

theorem rest_l108178 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30008178 bytes_l108178) (entryMap (live .l108178))
      61 0x30008178 bytes_l108178 b_l108178 := by
  have f0 : InstrSpec 0x30008178 [0x0F, 0xB6, 0x44, 0x24, 0x08] (LoadPre 0x30008178 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x30008178 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30008178 5 0 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movzxR32M8Effect_footprint 0x30008178 5 0 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (movzx_r32_m8_effect_step 0x30008178 0 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x3000817d [0x0F, 0xB6, 0x4C, 0x24, 0x09] (LoadPre 0x3000817d (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x9)) s (0x3000817d + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x3000817d 5 1 (.sib 4 none 0 (.d8 0x9)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x3000817d 5 1 (.sib 4 none 0 (.d8 0x9))).toInstrSpec (movzx_r32_m8_effect_step 0x3000817d 1 (.sib 4 none 0 (.d8 0x9)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f2 : InstrSpec 0x30008182 [0x32, 0x45, 0x00] (LoadPre 0x30008182 (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s (0x30008182 + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x30008182 3 0 (.base 5 (.d8 0x0)))
      [.gpr 0, .gpr 5] [] [.reg 0, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008182 3 0 (.base 5 (.d8 0x0))).toInstrSpec (xor_r8_m8_effect_step 0x30008182 0 (by decide) (.base 5 (.d8 0x0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x30008185 [0x88, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00] (StorePre 0x30008185 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x30008185 + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x30008185 7 0 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008185 7 0 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (mov_m8_r8_effect_step 0x30008185 0 (by decide) (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f4 : InstrSpec 0x3000818c [0x32, 0x4D, 0x01] (LoadPre 0x3000818c (fun s => AddrMode.addr (.base 5 (.d8 0x1)) s (0x3000818c + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x3000818c 3 1 (.base 5 (.d8 0x1)))
      [.gpr 1, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000818c 3 1 (.base 5 (.d8 0x1))).toInstrSpec (xor_r8_m8_effect_step 0x3000818c 1 (by decide) (.base 5 (.d8 0x1)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x3000818f [0x88, 0x8C, 0x24, 0x80, 0x00, 0x00, 0x00] (StorePre 0x3000818f 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x3000818f + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x3000818f 7 1 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000818f 7 1 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (mov_m8_r8_effect_step 0x3000818f 1 (by decide) (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f6 : InstrSpec 0x30008196 [0x0F, 0xB6, 0x44, 0x24, 0x0A] (LoadPre 0x30008196 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xa)) s (0x30008196 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30008196 5 0 (.sib 4 none 0 (.d8 0xa)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movzxR32M8Effect_footprint 0x30008196 5 0 (.sib 4 none 0 (.d8 0xa))).toInstrSpec (movzx_r32_m8_effect_step 0x30008196 0 (.sib 4 none 0 (.d8 0xa)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f7 : InstrSpec 0x3000819b [0x32, 0x45, 0x02] (LoadPre 0x3000819b (fun s => AddrMode.addr (.base 5 (.d8 0x2)) s (0x3000819b + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x3000819b 3 0 (.base 5 (.d8 0x2)))
      [.gpr 0, .gpr 5] [] [.reg 0, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000819b 3 0 (.base 5 (.d8 0x2))).toInstrSpec (xor_r8_m8_effect_step 0x3000819b 0 (by decide) (.base 5 (.d8 0x2)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f8 : InstrSpec 0x3000819e [0x88, 0x44, 0x24, 0x78] (StorePre 0x3000819e 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x3000819e + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000819e 4 0 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000819e 4 0 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (mov_m8_r8_effect_step 0x3000819e 0 (by decide) (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f9 : InstrSpec 0x300081a2 [0x0F, 0xB6, 0x44, 0x24, 0x0B] (LoadPre 0x300081a2 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xb)) s (0x300081a2 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x300081a2 5 0 (.sib 4 none 0 (.d8 0xb)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movzxR32M8Effect_footprint 0x300081a2 5 0 (.sib 4 none 0 (.d8 0xb))).toInstrSpec (movzx_r32_m8_effect_step 0x300081a2 0 (.sib 4 none 0 (.d8 0xb)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f10 : InstrSpec 0x300081a7 [0x32, 0x45, 0x03] (LoadPre 0x300081a7 (fun s => AddrMode.addr (.base 5 (.d8 0x3)) s (0x300081a7 + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x300081a7 3 0 (.base 5 (.d8 0x3)))
      [.gpr 0, .gpr 5] [] [.reg 0, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300081a7 3 0 (.base 5 (.d8 0x3))).toInstrSpec (xor_r8_m8_effect_step 0x300081a7 0 (by decide) (.base 5 (.d8 0x3)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f11 : InstrSpec 0x300081aa [0x88, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00] (StorePre 0x300081aa 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s (0x300081aa + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x300081aa 7 0 (.sib 4 none 0 (.d32 0x90)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300081aa 7 0 (.sib 4 none 0 (.d32 0x90))).toInstrSpec (mov_m8_r8_effect_step 0x300081aa 0 (by decide) (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f12 : InstrSpec 0x300081b1 [0x0F, 0xB6, 0x7C, 0x24, 0x0C] (LoadPre 0x300081b1 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s (0x300081b1 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x300081b1 5 7 (.sib 4 none 0 (.d8 0xc)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (movzxR32M8Effect_footprint 0x300081b1 5 7 (.sib 4 none 0 (.d8 0xc))).toInstrSpec (movzx_r32_m8_effect_step 0x300081b1 7 (.sib 4 none 0 (.d8 0xc)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f13 : InstrSpec 0x300081b6 [0x40, 0x32, 0x7D, 0x04] (LoadPre 0x300081b6 (fun s => AddrMode.addr (.base 5 (.d8 0x4)) s (0x300081b6 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300081b6 4 7 (.base 5 (.d8 0x4)))
      [.gpr 7, .gpr 5] [] [.reg 7, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300081b6 4 7 (.base 5 (.d8 0x4))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300081b6 0x40 (by decide) 7 (.base 5 (.d8 0x4)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f14 : InstrSpec 0x300081ba [0x44, 0x0F, 0xB6, 0x44, 0x24, 0x0D] (LoadPre 0x300081ba (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xd)) s (0x300081ba + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300081ba 6 8 (.sib 4 none 0 (.d8 0xd)))
      [.gpr 4] [] [.reg 8, .rip] :=
    (movzxR32M8Effect_footprint 0x300081ba 6 8 (.sib 4 none 0 (.d8 0xd))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300081ba 0x44 (by decide) 0 (.sib 4 none 0 (.d8 0xd)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f15 : InstrSpec 0x300081c0 [0x44, 0x32, 0x45, 0x05] (LoadPre 0x300081c0 (fun s => AddrMode.addr (.base 5 (.d8 0x5)) s (0x300081c0 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300081c0 4 8 (.base 5 (.d8 0x5)))
      [.gpr 8, .gpr 5] [] [.reg 8, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300081c0 4 8 (.base 5 (.d8 0x5))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300081c0 0x44 (by decide) 0 (.base 5 (.d8 0x5)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f16 : InstrSpec 0x300081c4 [0x44, 0x0F, 0xB6, 0x4C, 0x24, 0x0E] (LoadPre 0x300081c4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xe)) s (0x300081c4 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300081c4 6 9 (.sib 4 none 0 (.d8 0xe)))
      [.gpr 4] [] [.reg 9, .rip] :=
    (movzxR32M8Effect_footprint 0x300081c4 6 9 (.sib 4 none 0 (.d8 0xe))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300081c4 0x44 (by decide) 1 (.sib 4 none 0 (.d8 0xe)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f17 : InstrSpec 0x300081ca [0x44, 0x32, 0x4D, 0x06] (LoadPre 0x300081ca (fun s => AddrMode.addr (.base 5 (.d8 0x6)) s (0x300081ca + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300081ca 4 9 (.base 5 (.d8 0x6)))
      [.gpr 9, .gpr 5] [] [.reg 9, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300081ca 4 9 (.base 5 (.d8 0x6))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300081ca 0x44 (by decide) 1 (.base 5 (.d8 0x6)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f18 : InstrSpec 0x300081ce [0x44, 0x0F, 0xB6, 0x54, 0x24, 0x0F] (LoadPre 0x300081ce (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xf)) s (0x300081ce + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300081ce 6 10 (.sib 4 none 0 (.d8 0xf)))
      [.gpr 4] [] [.reg 10, .rip] :=
    (movzxR32M8Effect_footprint 0x300081ce 6 10 (.sib 4 none 0 (.d8 0xf))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300081ce 0x44 (by decide) 2 (.sib 4 none 0 (.d8 0xf)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f19 : InstrSpec 0x300081d4 [0x44, 0x32, 0x55, 0x07] (LoadPre 0x300081d4 (fun s => AddrMode.addr (.base 5 (.d8 0x7)) s (0x300081d4 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300081d4 4 10 (.base 5 (.d8 0x7)))
      [.gpr 10, .gpr 5] [] [.reg 10, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300081d4 4 10 (.base 5 (.d8 0x7))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300081d4 0x44 (by decide) 2 (.base 5 (.d8 0x7)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 53), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000817d) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 53), (1, 55), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008182) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(0, 57), (1, 55), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008185) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.exec (n := 59) (ρ' := [(0, 57), (1, 55), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000818c) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 60) (RestInside.out (n := 60) f4 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 61) (ρ' := [(0, 57), (1, 60), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000818f) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 62) (RestInside.exec (n := 62) (ρ' := [(0, 57), (1, 60), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008196) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f6 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(0, 63), (1, 60), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000819b) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f7 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 65), (1, 60), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000819e) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.exec (n := 67) (ρ' := [(0, 65), (1, 60), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300081a2) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 68) (RestInside.out (n := 68) f9 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 69) (ρ' := [(0, 68), (1, 60), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300081a7) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 70) (RestInside.out (n := 70) f10 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 71) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300081aa) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 72) (RestInside.exec (n := 72) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300081b1) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f12 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (7, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300081b6) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f13 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (7, 75), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300081ba) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f14 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (7, 75), (8, 77), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300081c0) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f15 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (7, 75), (8, 79), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300081c4) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.out (n := 81) f16 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 82) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (7, 75), (8, 79), (9, 81), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300081ca) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 83) (RestInside.out (n := 83) f17 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 84) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (7, 75), (8, 79), (9, 83), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300081ce) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 85) (RestInside.out (n := 85) f18 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 86) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (7, 75), (8, 79), (9, 83), (10, 85), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300081d4) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 87) (RestInside.out (n := 87) f19 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 88) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (7, 75), (8, 79), (9, 83), (10, 87), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300081d8) f19 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l108178_1 code

theorem block_l108178 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l108178 :=
  Rest.liftedBlock (rest_l108178 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l108178 x hx)

theorem rest_l108299_3 [Bindings] (code : CodeMap) :
    Rest (n := 153) code lifted (codeRange 0x30008299 bytes_l108299) [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (19, 151), (22, 22), (39, 39), (50, 50), (51, 51)]
      1 0x300083c1 bytes_l108299_3 b_l108299_3 := by
  exact Rest.jcc (n := 153) (jcc_rel32_effect_step 0x300083c1 4 0xfa) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem rest_l108299_2 [Bindings] (code : CodeMap) :
    Rest (n := 128) code lifted (codeRange 0x30008299 bytes_l108299) [(0, 119), (1, 126), (2, 2), (3, 95), (4, 4), (5, 99), (6, 123), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]
      21 0x30008362 bytes_l108299_2 b_l108299_2 := by
  have f40 : InstrSpec 0x30008362 [0x0F, 0xB6, 0xB4, 0x24, 0x80, 0x00, 0x00, 0x00] (LoadPre 0x30008362 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x30008362 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008362 8 6 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x30008362 8 6 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (movzx_r32_m8_effect_step 0x30008362 6 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f41 : InstrSpec 0x3000836a [0x40, 0x88, 0x71, 0x11] (StorePre 0x3000836a 4 (fun s => AddrMode.addr (.base 1 (.d8 0x11)) s (0x3000836a + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000836a 4 6 (.base 1 (.d8 0x11)))
      [.gpr 6, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000836a 4 6 (.base 1 (.d8 0x11))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000836a 0x40 (by decide) 6 (.base 1 (.d8 0x11)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f42 : InstrSpec 0x3000836e [0x48, 0x8B, 0x8C, 0x24, 0xD8, 0x00, 0x00, 0x00] (LoadPre 0x3000836e (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd8)) s (0x3000836e + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x3000836e 1 (.sib 4 none 0 (.d32 0xd8)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movR64M64Effect_footprint 0x3000836e 1 (.sib 4 none 0 (.d32 0xd8))).toInstrSpec (mov_r64_m64_effect_step 0x3000836e 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0xd8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f43 : InstrSpec 0x30008376 [0x0F, 0xB6, 0x74, 0x24, 0x78] (LoadPre 0x30008376 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x30008376 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30008376 5 6 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x30008376 5 6 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (movzx_r32_m8_effect_step 0x30008376 6 (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f44 : InstrSpec 0x3000837b [0x40, 0x88, 0x71, 0x12] (StorePre 0x3000837b 4 (fun s => AddrMode.addr (.base 1 (.d8 0x12)) s (0x3000837b + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000837b 4 6 (.base 1 (.d8 0x12)))
      [.gpr 6, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000837b 4 6 (.base 1 (.d8 0x12))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000837b 0x40 (by decide) 6 (.base 1 (.d8 0x12)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f45 : InstrSpec 0x3000837f [0x0F, 0xB6, 0xB4, 0x24, 0x90, 0x00, 0x00, 0x00] (LoadPre 0x3000837f (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s (0x3000837f + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x3000837f 8 6 (.sib 4 none 0 (.d32 0x90)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x3000837f 8 6 (.sib 4 none 0 (.d32 0x90))).toInstrSpec (movzx_r32_m8_effect_step 0x3000837f 6 (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f46 : InstrSpec 0x30008387 [0x40, 0x88, 0x71, 0x13] (StorePre 0x30008387 4 (fun s => AddrMode.addr (.base 1 (.d8 0x13)) s (0x30008387 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008387 4 6 (.base 1 (.d8 0x13)))
      [.gpr 6, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008387 4 6 (.base 1 (.d8 0x13))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008387 0x40 (by decide) 6 (.base 1 (.d8 0x13)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f47 : InstrSpec 0x3000838b [0x40, 0x88, 0x79, 0x14] (StorePre 0x3000838b 4 (fun s => AddrMode.addr (.base 1 (.d8 0x14)) s (0x3000838b + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000838b 4 7 (.base 1 (.d8 0x14)))
      [.gpr 7, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000838b 4 7 (.base 1 (.d8 0x14))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000838b 0x40 (by decide) 7 (.base 1 (.d8 0x14)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f48 : InstrSpec 0x3000838f [0x44, 0x88, 0x41, 0x15] (StorePre 0x3000838f 4 (fun s => AddrMode.addr (.base 1 (.d8 0x15)) s (0x3000838f + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000838f 4 8 (.base 1 (.d8 0x15)))
      [.gpr 8, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000838f 4 8 (.base 1 (.d8 0x15))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000838f 0x44 (by decide) 0 (.base 1 (.d8 0x15)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f49 : InstrSpec 0x30008393 [0x44, 0x88, 0x49, 0x16] (StorePre 0x30008393 4 (fun s => AddrMode.addr (.base 1 (.d8 0x16)) s (0x30008393 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008393 4 9 (.base 1 (.d8 0x16)))
      [.gpr 9, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008393 4 9 (.base 1 (.d8 0x16))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008393 0x44 (by decide) 1 (.base 1 (.d8 0x16)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f50 : InstrSpec 0x30008397 [0x44, 0x88, 0x51, 0x17] (StorePre 0x30008397 4 (fun s => AddrMode.addr (.base 1 (.d8 0x17)) s (0x30008397 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008397 4 10 (.base 1 (.d8 0x17)))
      [.gpr 10, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008397 4 10 (.base 1 (.d8 0x17))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008397 0x44 (by decide) 2 (.base 1 (.d8 0x17)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f51 : InstrSpec 0x3000839b [0x44, 0x88, 0x59, 0x18] (StorePre 0x3000839b 4 (fun s => AddrMode.addr (.base 1 (.d8 0x18)) s (0x3000839b + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000839b 4 11 (.base 1 (.d8 0x18)))
      [.gpr 11, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000839b 4 11 (.base 1 (.d8 0x18))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000839b 0x44 (by decide) 3 (.base 1 (.d8 0x18)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f52 : InstrSpec 0x3000839f [0x88, 0x59, 0x19] (StorePre 0x3000839f 3 (fun s => AddrMode.addr (.base 1 (.d8 0x19)) s (0x3000839f + BitVec.ofNat 64 3)) 1) (movM8R8Effect 0x3000839f 3 3 (.base 1 (.d8 0x19)))
      [.gpr 3, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000839f 3 3 (.base 1 (.d8 0x19))).toInstrSpec (mov_m8_r8_effect_step 0x3000839f 3 (by decide) (.base 1 (.d8 0x19)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f53 : InstrSpec 0x300083a2 [0x40, 0x88, 0x69, 0x1A] (StorePre 0x300083a2 4 (fun s => AddrMode.addr (.base 1 (.d8 0x1a)) s (0x300083a2 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300083a2 4 5 (.base 1 (.d8 0x1a)))
      [.gpr 5, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x300083a2 4 5 (.base 1 (.d8 0x1a))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300083a2 0x40 (by decide) 5 (.base 1 (.d8 0x1a)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f54 : InstrSpec 0x300083a6 [0x44, 0x88, 0x71, 0x1B] (StorePre 0x300083a6 4 (fun s => AddrMode.addr (.base 1 (.d8 0x1b)) s (0x300083a6 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300083a6 4 14 (.base 1 (.d8 0x1b)))
      [.gpr 14, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x300083a6 4 14 (.base 1 (.d8 0x1b))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300083a6 0x44 (by decide) 6 (.base 1 (.d8 0x1b)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f55 : InstrSpec 0x300083aa [0x44, 0x88, 0x79, 0x1C] (StorePre 0x300083aa 4 (fun s => AddrMode.addr (.base 1 (.d8 0x1c)) s (0x300083aa + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300083aa 4 15 (.base 1 (.d8 0x1c)))
      [.gpr 15, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x300083aa 4 15 (.base 1 (.d8 0x1c))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300083aa 0x44 (by decide) 7 (.base 1 (.d8 0x1c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f56 : InstrSpec 0x300083ae [0x44, 0x88, 0x61, 0x1D] (StorePre 0x300083ae 4 (fun s => AddrMode.addr (.base 1 (.d8 0x1d)) s (0x300083ae + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300083ae 4 12 (.base 1 (.d8 0x1d)))
      [.gpr 12, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x300083ae 4 12 (.base 1 (.d8 0x1d))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300083ae 0x44 (by decide) 4 (.base 1 (.d8 0x1d)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f57 : InstrSpec 0x300083b2 [0x44, 0x88, 0x69, 0x1E] (StorePre 0x300083b2 4 (fun s => AddrMode.addr (.base 1 (.d8 0x1e)) s (0x300083b2 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300083b2 4 13 (.base 1 (.d8 0x1e)))
      [.gpr 13, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x300083b2 4 13 (.base 1 (.d8 0x1e))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300083b2 0x44 (by decide) 5 (.base 1 (.d8 0x1e)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f58 : InstrSpec 0x300083b6 [0x88, 0x41, 0x1F] (StorePre 0x300083b6 3 (fun s => AddrMode.addr (.base 1 (.d8 0x1f)) s (0x300083b6 + BitVec.ofNat 64 3)) 1) (movM8R8Effect 0x300083b6 3 0 (.base 1 (.d8 0x1f)))
      [.gpr 0, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x300083b6 3 0 (.base 1 (.d8 0x1f))).toInstrSpec (mov_m8_r8_effect_step 0x300083b6 0 (by decide) (.base 1 (.d8 0x1f)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f59 : InstrSpec 0x300083b9 [0x83, 0xBC, 0x24, 0xE8, 0x00, 0x00, 0x00, 0x02] (LoadPre 0x300083b9 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe8)) s (0x300083b9 + BitVec.ofNat 64 8)) 4) (cmpMImm8Effect 0x300083b9 8 32 (.sib 4 none 0 (.d32 0xe8)) 0x2)
      [.gpr 4] [] [.flags, .rip] :=
    (cmpMImm8Effect32_footprint 0x300083b9 8 (.sib 4 none 0 (.d32 0xe8)) 0x2).toInstrSpec (cmp_m32_imm8_effect_step 0x300083b9 (.sib 4 none 0 (.d32 0xe8)) (by decide) (by decide) (by decide) 0x2) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 128) (RestInside.out (n := 128) f40 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 129) (ρ' := [(0, 119), (1, 126), (2, 2), (3, 95), (4, 4), (5, 99), (6, 128), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000836a) f40 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 130) (RestInside.exec (n := 130) (ρ' := [(0, 119), (1, 126), (2, 2), (3, 95), (4, 4), (5, 99), (6, 128), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000836e) f41 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 131) (RestInside.out (n := 131) f42 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 132) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 128), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008376) f42 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 133) (RestInside.out (n := 133) f43 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 134) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 133), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000837b) f43 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 135) (RestInside.exec (n := 135) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 133), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000837f) f44 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 136) (RestInside.out (n := 136) f45 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 137) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008387) f45 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 138) (RestInside.exec (n := 138) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000838b) f46 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 139) (RestInside.exec (n := 139) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000838f) f47 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 140) (RestInside.exec (n := 140) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008393) f48 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 141) (RestInside.exec (n := 141) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008397) f49 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 142) (RestInside.exec (n := 142) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000839b) f50 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 143) (RestInside.exec (n := 143) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000839f) f51 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 144) (RestInside.exec (n := 144) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300083a2) f52 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 145) (RestInside.exec (n := 145) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300083a6) f53 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 146) (RestInside.exec (n := 146) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300083aa) f54 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 147) (RestInside.exec (n := 147) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300083ae) f55 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 148) (RestInside.exec (n := 148) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300083b2) f56 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 149) (RestInside.exec (n := 149) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300083b6) f57 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 150) (RestInside.exec (n := 150) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300083b9) f58 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 151) (RestInside.out (n := 151) f59 (.flag .ZF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 152) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (19, 151), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300083c1) f59 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l108299_3 code

theorem rest_l108299_1 [Bindings] (code : CodeMap) :
    Rest (n := 89) code lifted (codeRange 0x30008299 bytes_l108299) [(1, 70), (2, 2), (4, 4), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (22, 22), (39, 39), (50, 50), (51, 51)]
      41 0x300082fb bytes_l108299_1 b_l108299_1 := by
  have f20 : InstrSpec 0x300082fb [0x44, 0x0F, 0xB6, 0x5C, 0x24, 0x20] (LoadPre 0x300082fb (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x300082fb + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300082fb 6 11 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 4] [] [.reg 11, .rip] :=
    (movzxR32M8Effect_footprint 0x300082fb 6 11 (.sib 4 none 0 (.d8 0x20))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300082fb 0x44 (by decide) 3 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f21 : InstrSpec 0x30008301 [0x44, 0x32, 0x5A, 0x18] (LoadPre 0x30008301 (fun s => AddrMode.addr (.base 2 (.d8 0x18)) s (0x30008301 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008301 4 11 (.base 2 (.d8 0x18)))
      [.gpr 11, .gpr 2] [] [.reg 11, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008301 4 11 (.base 2 (.d8 0x18))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008301 0x44 (by decide) 3 (.base 2 (.d8 0x18)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f22 : InstrSpec 0x30008305 [0x0F, 0xB6, 0x5C, 0x24, 0x21] (LoadPre 0x30008305 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x21)) s (0x30008305 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30008305 5 3 (.sib 4 none 0 (.d8 0x21)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (movzxR32M8Effect_footprint 0x30008305 5 3 (.sib 4 none 0 (.d8 0x21))).toInstrSpec (movzx_r32_m8_effect_step 0x30008305 3 (.sib 4 none 0 (.d8 0x21)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f23 : InstrSpec 0x3000830a [0x32, 0x5A, 0x19] (LoadPre 0x3000830a (fun s => AddrMode.addr (.base 2 (.d8 0x19)) s (0x3000830a + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x3000830a 3 3 (.base 2 (.d8 0x19)))
      [.gpr 3, .gpr 2] [] [.reg 3, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000830a 3 3 (.base 2 (.d8 0x19))).toInstrSpec (xor_r8_m8_effect_step 0x3000830a 3 (by decide) (.base 2 (.d8 0x19)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f24 : InstrSpec 0x3000830d [0x0F, 0xB6, 0x6C, 0x24, 0x22] (LoadPre 0x3000830d (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x22)) s (0x3000830d + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x3000830d 5 5 (.sib 4 none 0 (.d8 0x22)))
      [.gpr 4] [] [.reg 5, .rip] :=
    (movzxR32M8Effect_footprint 0x3000830d 5 5 (.sib 4 none 0 (.d8 0x22))).toInstrSpec (movzx_r32_m8_effect_step 0x3000830d 5 (.sib 4 none 0 (.d8 0x22)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f25 : InstrSpec 0x30008312 [0x40, 0x32, 0x6A, 0x1A] (LoadPre 0x30008312 (fun s => AddrMode.addr (.base 2 (.d8 0x1a)) s (0x30008312 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008312 4 5 (.base 2 (.d8 0x1a)))
      [.gpr 5, .gpr 2] [] [.reg 5, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008312 4 5 (.base 2 (.d8 0x1a))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008312 0x40 (by decide) 5 (.base 2 (.d8 0x1a)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f26 : InstrSpec 0x30008316 [0x44, 0x0F, 0xB6, 0x74, 0x24, 0x23] (LoadPre 0x30008316 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x23)) s (0x30008316 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008316 6 14 (.sib 4 none 0 (.d8 0x23)))
      [.gpr 4] [] [.reg 14, .rip] :=
    (movzxR32M8Effect_footprint 0x30008316 6 14 (.sib 4 none 0 (.d8 0x23))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008316 0x44 (by decide) 6 (.sib 4 none 0 (.d8 0x23)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f27 : InstrSpec 0x3000831c [0x44, 0x32, 0x72, 0x1B] (LoadPre 0x3000831c (fun s => AddrMode.addr (.base 2 (.d8 0x1b)) s (0x3000831c + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000831c 4 14 (.base 2 (.d8 0x1b)))
      [.gpr 14, .gpr 2] [] [.reg 14, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000831c 4 14 (.base 2 (.d8 0x1b))).toInstrSpec (xor_r8_m8_rex_effect_step 0x3000831c 0x44 (by decide) 6 (.base 2 (.d8 0x1b)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f28 : InstrSpec 0x30008320 [0x44, 0x0F, 0xB6, 0x7C, 0x24, 0x24] (LoadPre 0x30008320 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x24)) s (0x30008320 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008320 6 15 (.sib 4 none 0 (.d8 0x24)))
      [.gpr 4] [] [.reg 15, .rip] :=
    (movzxR32M8Effect_footprint 0x30008320 6 15 (.sib 4 none 0 (.d8 0x24))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008320 0x44 (by decide) 7 (.sib 4 none 0 (.d8 0x24)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f29 : InstrSpec 0x30008326 [0x44, 0x32, 0x7A, 0x1C] (LoadPre 0x30008326 (fun s => AddrMode.addr (.base 2 (.d8 0x1c)) s (0x30008326 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008326 4 15 (.base 2 (.d8 0x1c)))
      [.gpr 15, .gpr 2] [] [.reg 15, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008326 4 15 (.base 2 (.d8 0x1c))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008326 0x44 (by decide) 7 (.base 2 (.d8 0x1c)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f30 : InstrSpec 0x3000832a [0x44, 0x0F, 0xB6, 0x64, 0x24, 0x25] (LoadPre 0x3000832a (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x25)) s (0x3000832a + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x3000832a 6 12 (.sib 4 none 0 (.d8 0x25)))
      [.gpr 4] [] [.reg 12, .rip] :=
    (movzxR32M8Effect_footprint 0x3000832a 6 12 (.sib 4 none 0 (.d8 0x25))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000832a 0x44 (by decide) 4 (.sib 4 none 0 (.d8 0x25)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f31 : InstrSpec 0x30008330 [0x44, 0x32, 0x62, 0x1D] (LoadPre 0x30008330 (fun s => AddrMode.addr (.base 2 (.d8 0x1d)) s (0x30008330 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008330 4 12 (.base 2 (.d8 0x1d)))
      [.gpr 12, .gpr 2] [] [.reg 12, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008330 4 12 (.base 2 (.d8 0x1d))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008330 0x44 (by decide) 4 (.base 2 (.d8 0x1d)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f32 : InstrSpec 0x30008334 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x26] (LoadPre 0x30008334 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x26)) s (0x30008334 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008334 6 13 (.sib 4 none 0 (.d8 0x26)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008334 6 13 (.sib 4 none 0 (.d8 0x26))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008334 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x26)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f33 : InstrSpec 0x3000833a [0x44, 0x32, 0x6A, 0x1E] (LoadPre 0x3000833a (fun s => AddrMode.addr (.base 2 (.d8 0x1e)) s (0x3000833a + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000833a 4 13 (.base 2 (.d8 0x1e)))
      [.gpr 13, .gpr 2] [] [.reg 13, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000833a 4 13 (.base 2 (.d8 0x1e))).toInstrSpec (xor_r8_m8_rex_effect_step 0x3000833a 0x44 (by decide) 5 (.base 2 (.d8 0x1e)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f34 : InstrSpec 0x3000833e [0x0F, 0xB6, 0x44, 0x24, 0x27] (LoadPre 0x3000833e (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x27)) s (0x3000833e + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x3000833e 5 0 (.sib 4 none 0 (.d8 0x27)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movzxR32M8Effect_footprint 0x3000833e 5 0 (.sib 4 none 0 (.d8 0x27))).toInstrSpec (movzx_r32_m8_effect_step 0x3000833e 0 (.sib 4 none 0 (.d8 0x27)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f35 : InstrSpec 0x30008343 [0x32, 0x42, 0x1F] (LoadPre 0x30008343 (fun s => AddrMode.addr (.base 2 (.d8 0x1f)) s (0x30008343 + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x30008343 3 0 (.base 2 (.d8 0x1f)))
      [.gpr 0, .gpr 2] [] [.reg 0, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008343 3 0 (.base 2 (.d8 0x1f))).toInstrSpec (xor_r8_m8_effect_step 0x30008343 0 (by decide) (.base 2 (.d8 0x1f)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f36 : InstrSpec 0x30008346 [0x48, 0x8B, 0x8C, 0x24, 0xD8, 0x00, 0x00, 0x00] (LoadPre 0x30008346 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd8)) s (0x30008346 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30008346 1 (.sib 4 none 0 (.d32 0xd8)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movR64M64Effect_footprint 0x30008346 1 (.sib 4 none 0 (.d32 0xd8))).toInstrSpec (mov_r64_m64_effect_step 0x30008346 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0xd8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f37 : InstrSpec 0x3000834e [0x0F, 0xB6, 0xB4, 0x24, 0x88, 0x00, 0x00, 0x00] (LoadPre 0x3000834e (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x3000834e + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x3000834e 8 6 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x3000834e 8 6 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (movzx_r32_m8_effect_step 0x3000834e 6 (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f38 : InstrSpec 0x30008356 [0x40, 0x88, 0x71, 0x10] (StorePre 0x30008356 4 (fun s => AddrMode.addr (.base 1 (.d8 0x10)) s (0x30008356 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008356 4 6 (.base 1 (.d8 0x10)))
      [.gpr 6, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008356 4 6 (.base 1 (.d8 0x10))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008356 0x40 (by decide) 6 (.base 1 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f39 : InstrSpec 0x3000835a [0x48, 0x8B, 0x8C, 0x24, 0xD8, 0x00, 0x00, 0x00] (LoadPre 0x3000835a (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd8)) s (0x3000835a + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x3000835a 1 (.sib 4 none 0 (.d32 0xd8)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movR64M64Effect_footprint 0x3000835a 1 (.sib 4 none 0 (.d32 0xd8))).toInstrSpec (mov_r64_m64_effect_step 0x3000835a 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0xd8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 89) (RestInside.out (n := 89) f20 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 90) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 89), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008301) f20 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 91) (RestInside.out (n := 91) f21 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 92) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008305) f21 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 93) (RestInside.out (n := 93) f22 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 94) (ρ' := [(1, 70), (2, 2), (3, 93), (4, 4), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000830a) f22 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 95) (RestInside.out (n := 95) f23 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 96) (ρ' := [(1, 70), (2, 2), (3, 95), (4, 4), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000830d) f23 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 97) (RestInside.out (n := 97) f24 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 98) (ρ' := [(1, 70), (2, 2), (3, 95), (4, 4), (5, 97), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008312) f24 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 99) (RestInside.out (n := 99) f25 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 100) (ρ' := [(1, 70), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008316) f25 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 101) (RestInside.out (n := 101) f26 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 102) (ρ' := [(1, 70), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (14, 101), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000831c) f26 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 103) (RestInside.out (n := 103) f27 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 104) (ρ' := [(1, 70), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (14, 103), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008320) f27 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 105) (RestInside.out (n := 105) f28 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 106) (ρ' := [(1, 70), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (14, 103), (15, 105), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008326) f28 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 107) (RestInside.out (n := 107) f29 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 108) (ρ' := [(1, 70), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000832a) f29 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 109) (RestInside.out (n := 109) f30 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 110) (ρ' := [(1, 70), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 109), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008330) f30 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 111) (RestInside.out (n := 111) f31 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 112) (ρ' := [(1, 70), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008334) f31 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 113) (RestInside.out (n := 113) f32 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 114) (ρ' := [(1, 70), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 113), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000833a) f32 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 115) (RestInside.out (n := 115) f33 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 116) (ρ' := [(1, 70), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000833e) f33 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 117) (RestInside.out (n := 117) f34 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 118) (ρ' := [(0, 117), (1, 70), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008343) f34 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 119) (RestInside.out (n := 119) f35 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 120) (ρ' := [(0, 119), (1, 70), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008346) f35 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 121) (RestInside.out (n := 121) f36 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 122) (ρ' := [(0, 119), (1, 121), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000834e) f36 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 123) (RestInside.out (n := 123) f37 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 124) (ρ' := [(0, 119), (1, 121), (2, 2), (3, 95), (4, 4), (5, 99), (6, 123), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008356) f37 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 125) (RestInside.exec (n := 125) (ρ' := [(0, 119), (1, 121), (2, 2), (3, 95), (4, 4), (5, 99), (6, 123), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000835a) f38 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 126) (RestInside.out (n := 126) f39 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 127) (ρ' := [(0, 119), (1, 126), (2, 2), (3, 95), (4, 4), (5, 99), (6, 123), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008362) f39 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l108299_2 code

theorem rest_l108299 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30008299 bytes_l108299) (entryMap (live .l108299))
      61 0x30008299 bytes_l108299 b_l108299 := by
  have f0 : InstrSpec 0x30008299 [0x0F, 0xB6, 0x4C, 0x24, 0x18] (LoadPre 0x30008299 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x30008299 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30008299 5 1 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008299 5 1 (.sib 4 none 0 (.d8 0x18))).toInstrSpec (movzx_r32_m8_effect_step 0x30008299 1 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x3000829e [0x0F, 0xB6, 0x74, 0x24, 0x19] (LoadPre 0x3000829e (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x19)) s (0x3000829e + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x3000829e 5 6 (.sib 4 none 0 (.d8 0x19)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x3000829e 5 6 (.sib 4 none 0 (.d8 0x19))).toInstrSpec (movzx_r32_m8_effect_step 0x3000829e 6 (.sib 4 none 0 (.d8 0x19)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f2 : InstrSpec 0x300082a3 [0x32, 0x4A, 0x10] (LoadPre 0x300082a3 (fun s => AddrMode.addr (.base 2 (.d8 0x10)) s (0x300082a3 + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x300082a3 3 1 (.base 2 (.d8 0x10)))
      [.gpr 1, .gpr 2] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300082a3 3 1 (.base 2 (.d8 0x10))).toInstrSpec (xor_r8_m8_effect_step 0x300082a3 1 (by decide) (.base 2 (.d8 0x10)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x300082a6 [0x88, 0x8C, 0x24, 0x88, 0x00, 0x00, 0x00] (StorePre 0x300082a6 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x300082a6 + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x300082a6 7 1 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300082a6 7 1 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (mov_m8_r8_effect_step 0x300082a6 1 (by decide) (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f4 : InstrSpec 0x300082ad [0x40, 0x32, 0x72, 0x11] (LoadPre 0x300082ad (fun s => AddrMode.addr (.base 2 (.d8 0x11)) s (0x300082ad + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300082ad 4 6 (.base 2 (.d8 0x11)))
      [.gpr 6, .gpr 2] [] [.reg 6, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300082ad 4 6 (.base 2 (.d8 0x11))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300082ad 0x40 (by decide) 6 (.base 2 (.d8 0x11)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x300082b1 [0x40, 0x88, 0xB4, 0x24, 0x80, 0x00, 0x00, 0x00] (StorePre 0x300082b1 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x300082b1 + BitVec.ofNat 64 8)) 1) (movM8R8Effect 0x300082b1 8 6 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300082b1 8 6 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300082b1 0x40 (by decide) 6 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f6 : InstrSpec 0x300082b9 [0x0F, 0xB6, 0x4C, 0x24, 0x1A] (LoadPre 0x300082b9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x1a)) s (0x300082b9 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x300082b9 5 1 (.sib 4 none 0 (.d8 0x1a)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300082b9 5 1 (.sib 4 none 0 (.d8 0x1a))).toInstrSpec (movzx_r32_m8_effect_step 0x300082b9 1 (.sib 4 none 0 (.d8 0x1a)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f7 : InstrSpec 0x300082be [0x32, 0x4A, 0x12] (LoadPre 0x300082be (fun s => AddrMode.addr (.base 2 (.d8 0x12)) s (0x300082be + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x300082be 3 1 (.base 2 (.d8 0x12)))
      [.gpr 1, .gpr 2] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300082be 3 1 (.base 2 (.d8 0x12))).toInstrSpec (xor_r8_m8_effect_step 0x300082be 1 (by decide) (.base 2 (.d8 0x12)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f8 : InstrSpec 0x300082c1 [0x88, 0x4C, 0x24, 0x78] (StorePre 0x300082c1 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x300082c1 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300082c1 4 1 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300082c1 4 1 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (mov_m8_r8_effect_step 0x300082c1 1 (by decide) (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f9 : InstrSpec 0x300082c5 [0x0F, 0xB6, 0x4C, 0x24, 0x1B] (LoadPre 0x300082c5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x1b)) s (0x300082c5 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x300082c5 5 1 (.sib 4 none 0 (.d8 0x1b)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300082c5 5 1 (.sib 4 none 0 (.d8 0x1b))).toInstrSpec (movzx_r32_m8_effect_step 0x300082c5 1 (.sib 4 none 0 (.d8 0x1b)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f10 : InstrSpec 0x300082ca [0x32, 0x4A, 0x13] (LoadPre 0x300082ca (fun s => AddrMode.addr (.base 2 (.d8 0x13)) s (0x300082ca + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x300082ca 3 1 (.base 2 (.d8 0x13)))
      [.gpr 1, .gpr 2] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300082ca 3 1 (.base 2 (.d8 0x13))).toInstrSpec (xor_r8_m8_effect_step 0x300082ca 1 (by decide) (.base 2 (.d8 0x13)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f11 : InstrSpec 0x300082cd [0x88, 0x8C, 0x24, 0x90, 0x00, 0x00, 0x00] (StorePre 0x300082cd 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s (0x300082cd + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x300082cd 7 1 (.sib 4 none 0 (.d32 0x90)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300082cd 7 1 (.sib 4 none 0 (.d32 0x90))).toInstrSpec (mov_m8_r8_effect_step 0x300082cd 1 (by decide) (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f12 : InstrSpec 0x300082d4 [0x0F, 0xB6, 0x7C, 0x24, 0x1C] (LoadPre 0x300082d4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x1c)) s (0x300082d4 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x300082d4 5 7 (.sib 4 none 0 (.d8 0x1c)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (movzxR32M8Effect_footprint 0x300082d4 5 7 (.sib 4 none 0 (.d8 0x1c))).toInstrSpec (movzx_r32_m8_effect_step 0x300082d4 7 (.sib 4 none 0 (.d8 0x1c)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f13 : InstrSpec 0x300082d9 [0x40, 0x32, 0x7A, 0x14] (LoadPre 0x300082d9 (fun s => AddrMode.addr (.base 2 (.d8 0x14)) s (0x300082d9 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300082d9 4 7 (.base 2 (.d8 0x14)))
      [.gpr 7, .gpr 2] [] [.reg 7, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300082d9 4 7 (.base 2 (.d8 0x14))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300082d9 0x40 (by decide) 7 (.base 2 (.d8 0x14)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f14 : InstrSpec 0x300082dd [0x44, 0x0F, 0xB6, 0x44, 0x24, 0x1D] (LoadPre 0x300082dd (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x1d)) s (0x300082dd + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300082dd 6 8 (.sib 4 none 0 (.d8 0x1d)))
      [.gpr 4] [] [.reg 8, .rip] :=
    (movzxR32M8Effect_footprint 0x300082dd 6 8 (.sib 4 none 0 (.d8 0x1d))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300082dd 0x44 (by decide) 0 (.sib 4 none 0 (.d8 0x1d)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f15 : InstrSpec 0x300082e3 [0x44, 0x32, 0x42, 0x15] (LoadPre 0x300082e3 (fun s => AddrMode.addr (.base 2 (.d8 0x15)) s (0x300082e3 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300082e3 4 8 (.base 2 (.d8 0x15)))
      [.gpr 8, .gpr 2] [] [.reg 8, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300082e3 4 8 (.base 2 (.d8 0x15))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300082e3 0x44 (by decide) 0 (.base 2 (.d8 0x15)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f16 : InstrSpec 0x300082e7 [0x44, 0x0F, 0xB6, 0x4C, 0x24, 0x1E] (LoadPre 0x300082e7 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x1e)) s (0x300082e7 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300082e7 6 9 (.sib 4 none 0 (.d8 0x1e)))
      [.gpr 4] [] [.reg 9, .rip] :=
    (movzxR32M8Effect_footprint 0x300082e7 6 9 (.sib 4 none 0 (.d8 0x1e))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300082e7 0x44 (by decide) 1 (.sib 4 none 0 (.d8 0x1e)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f17 : InstrSpec 0x300082ed [0x44, 0x32, 0x4A, 0x16] (LoadPre 0x300082ed (fun s => AddrMode.addr (.base 2 (.d8 0x16)) s (0x300082ed + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300082ed 4 9 (.base 2 (.d8 0x16)))
      [.gpr 9, .gpr 2] [] [.reg 9, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300082ed 4 9 (.base 2 (.d8 0x16))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300082ed 0x44 (by decide) 1 (.base 2 (.d8 0x16)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f18 : InstrSpec 0x300082f1 [0x44, 0x0F, 0xB6, 0x54, 0x24, 0x1F] (LoadPre 0x300082f1 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x1f)) s (0x300082f1 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300082f1 6 10 (.sib 4 none 0 (.d8 0x1f)))
      [.gpr 4] [] [.reg 10, .rip] :=
    (movzxR32M8Effect_footprint 0x300082f1 6 10 (.sib 4 none 0 (.d8 0x1f))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300082f1 0x44 (by decide) 2 (.sib 4 none 0 (.d8 0x1f)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f19 : InstrSpec 0x300082f7 [0x44, 0x32, 0x52, 0x17] (LoadPre 0x300082f7 (fun s => AddrMode.addr (.base 2 (.d8 0x17)) s (0x300082f7 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300082f7 4 10 (.base 2 (.d8 0x17)))
      [.gpr 10, .gpr 2] [] [.reg 10, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300082f7 4 10 (.base 2 (.d8 0x17))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300082f7 0x44 (by decide) 2 (.base 2 (.d8 0x17)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(1, 53), (2, 2), (4, 4), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000829e) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(1, 53), (2, 2), (4, 4), (6, 55), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300082a3) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(1, 57), (2, 2), (4, 4), (6, 55), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300082a6) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.exec (n := 59) (ρ' := [(1, 57), (2, 2), (4, 4), (6, 55), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300082ad) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 60) (RestInside.out (n := 60) f4 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 61) (ρ' := [(1, 57), (2, 2), (4, 4), (6, 60), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300082b1) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 62) (RestInside.exec (n := 62) (ρ' := [(1, 57), (2, 2), (4, 4), (6, 60), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300082b9) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f6 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(1, 63), (2, 2), (4, 4), (6, 60), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300082be) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f7 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(1, 65), (2, 2), (4, 4), (6, 60), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300082c1) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.exec (n := 67) (ρ' := [(1, 65), (2, 2), (4, 4), (6, 60), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300082c5) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 68) (RestInside.out (n := 68) f9 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 69) (ρ' := [(1, 68), (2, 2), (4, 4), (6, 60), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300082ca) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 70) (RestInside.out (n := 70) f10 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 71) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300082cd) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 72) (RestInside.exec (n := 72) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300082d4) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f12 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (7, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300082d9) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f13 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (7, 75), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300082dd) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f14 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (7, 75), (8, 77), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300082e3) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f15 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (7, 75), (8, 79), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300082e7) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.out (n := 81) f16 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 82) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (7, 75), (8, 79), (9, 81), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300082ed) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 83) (RestInside.out (n := 83) f17 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 84) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (7, 75), (8, 79), (9, 83), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300082f1) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 85) (RestInside.out (n := 85) f18 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 86) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (7, 75), (8, 79), (9, 83), (10, 85), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300082f7) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 87) (RestInside.out (n := 87) f19 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 88) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300082fb) f19 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l108299_1 code

theorem block_l108299 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l108299 :=
  Rest.liftedBlock (rest_l108299 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l108299 x hx)

theorem rest_l1083c7_2 [Bindings] (code : CodeMap) :
    Rest (n := 128) code lifted (codeRange 0x300083c7 bytes_l1083c7) [(0, 55), (1, 120), (2, 125), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]
      15 0x30008487 bytes_l1083c7_2 b_l1083c7_2 := by
  have f40 : InstrSpec 0x30008487 [0x0F, 0xB6, 0x54, 0x24, 0x78] (LoadPre 0x30008487 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x30008487 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30008487 5 2 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 4] [] [.reg 2, .rip] :=
    (movzxR32M8Effect_footprint 0x30008487 5 2 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (movzx_r32_m8_effect_step 0x30008487 2 (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f41 : InstrSpec 0x3000848c [0x88, 0x50, 0x22] (StorePre 0x3000848c 3 (fun s => AddrMode.addr (.base 0 (.d8 0x22)) s (0x3000848c + BitVec.ofNat 64 3)) 1) (movM8R8Effect 0x3000848c 3 2 (.base 0 (.d8 0x22)))
      [.gpr 2, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000848c 3 2 (.base 0 (.d8 0x22))).toInstrSpec (mov_m8_r8_effect_step 0x3000848c 2 (by decide) (.base 0 (.d8 0x22)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f42 : InstrSpec 0x3000848f [0x40, 0x88, 0x70, 0x23] (StorePre 0x3000848f 4 (fun s => AddrMode.addr (.base 0 (.d8 0x23)) s (0x3000848f + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000848f 4 6 (.base 0 (.d8 0x23)))
      [.gpr 6, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000848f 4 6 (.base 0 (.d8 0x23))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000848f 0x40 (by decide) 6 (.base 0 (.d8 0x23)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f43 : InstrSpec 0x30008493 [0x40, 0x88, 0x78, 0x24] (StorePre 0x30008493 4 (fun s => AddrMode.addr (.base 0 (.d8 0x24)) s (0x30008493 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008493 4 7 (.base 0 (.d8 0x24)))
      [.gpr 7, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008493 4 7 (.base 0 (.d8 0x24))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008493 0x40 (by decide) 7 (.base 0 (.d8 0x24)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f44 : InstrSpec 0x30008497 [0x44, 0x88, 0x40, 0x25] (StorePre 0x30008497 4 (fun s => AddrMode.addr (.base 0 (.d8 0x25)) s (0x30008497 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008497 4 8 (.base 0 (.d8 0x25)))
      [.gpr 8, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008497 4 8 (.base 0 (.d8 0x25))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008497 0x44 (by decide) 0 (.base 0 (.d8 0x25)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f45 : InstrSpec 0x3000849b [0x44, 0x88, 0x48, 0x26] (StorePre 0x3000849b 4 (fun s => AddrMode.addr (.base 0 (.d8 0x26)) s (0x3000849b + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000849b 4 9 (.base 0 (.d8 0x26)))
      [.gpr 9, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000849b 4 9 (.base 0 (.d8 0x26))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000849b 0x44 (by decide) 1 (.base 0 (.d8 0x26)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f46 : InstrSpec 0x3000849f [0x44, 0x88, 0x50, 0x27] (StorePre 0x3000849f 4 (fun s => AddrMode.addr (.base 0 (.d8 0x27)) s (0x3000849f + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000849f 4 10 (.base 0 (.d8 0x27)))
      [.gpr 10, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000849f 4 10 (.base 0 (.d8 0x27))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000849f 0x44 (by decide) 2 (.base 0 (.d8 0x27)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f47 : InstrSpec 0x300084a3 [0x44, 0x88, 0x58, 0x28] (StorePre 0x300084a3 4 (fun s => AddrMode.addr (.base 0 (.d8 0x28)) s (0x300084a3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300084a3 4 11 (.base 0 (.d8 0x28)))
      [.gpr 11, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x300084a3 4 11 (.base 0 (.d8 0x28))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300084a3 0x44 (by decide) 3 (.base 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f48 : InstrSpec 0x300084a7 [0x88, 0x58, 0x29] (StorePre 0x300084a7 3 (fun s => AddrMode.addr (.base 0 (.d8 0x29)) s (0x300084a7 + BitVec.ofNat 64 3)) 1) (movM8R8Effect 0x300084a7 3 3 (.base 0 (.d8 0x29)))
      [.gpr 3, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x300084a7 3 3 (.base 0 (.d8 0x29))).toInstrSpec (mov_m8_r8_effect_step 0x300084a7 3 (by decide) (.base 0 (.d8 0x29)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f49 : InstrSpec 0x300084aa [0x40, 0x88, 0x68, 0x2A] (StorePre 0x300084aa 4 (fun s => AddrMode.addr (.base 0 (.d8 0x2a)) s (0x300084aa + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300084aa 4 5 (.base 0 (.d8 0x2a)))
      [.gpr 5, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x300084aa 4 5 (.base 0 (.d8 0x2a))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300084aa 0x40 (by decide) 5 (.base 0 (.d8 0x2a)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f50 : InstrSpec 0x300084ae [0x44, 0x88, 0x70, 0x2B] (StorePre 0x300084ae 4 (fun s => AddrMode.addr (.base 0 (.d8 0x2b)) s (0x300084ae + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300084ae 4 14 (.base 0 (.d8 0x2b)))
      [.gpr 14, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x300084ae 4 14 (.base 0 (.d8 0x2b))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300084ae 0x44 (by decide) 6 (.base 0 (.d8 0x2b)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f51 : InstrSpec 0x300084b2 [0x44, 0x88, 0x78, 0x2C] (StorePre 0x300084b2 4 (fun s => AddrMode.addr (.base 0 (.d8 0x2c)) s (0x300084b2 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300084b2 4 15 (.base 0 (.d8 0x2c)))
      [.gpr 15, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x300084b2 4 15 (.base 0 (.d8 0x2c))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300084b2 0x44 (by decide) 7 (.base 0 (.d8 0x2c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f52 : InstrSpec 0x300084b6 [0x44, 0x88, 0x60, 0x2D] (StorePre 0x300084b6 4 (fun s => AddrMode.addr (.base 0 (.d8 0x2d)) s (0x300084b6 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300084b6 4 12 (.base 0 (.d8 0x2d)))
      [.gpr 12, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x300084b6 4 12 (.base 0 (.d8 0x2d))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300084b6 0x44 (by decide) 4 (.base 0 (.d8 0x2d)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f53 : InstrSpec 0x300084ba [0x44, 0x88, 0x68, 0x2E] (StorePre 0x300084ba 4 (fun s => AddrMode.addr (.base 0 (.d8 0x2e)) s (0x300084ba + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300084ba 4 13 (.base 0 (.d8 0x2e)))
      [.gpr 13, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x300084ba 4 13 (.base 0 (.d8 0x2e))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300084ba 0x44 (by decide) 5 (.base 0 (.d8 0x2e)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f54 : InstrSpec 0x300084be [0x88, 0x48, 0x2F] (StorePre 0x300084be 3 (fun s => AddrMode.addr (.base 0 (.d8 0x2f)) s (0x300084be + BitVec.ofNat 64 3)) 1) (movM8R8Effect 0x300084be 3 1 (.base 0 (.d8 0x2f)))
      [.gpr 1, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x300084be 3 1 (.base 0 (.d8 0x2f))).toInstrSpec (mov_m8_r8_effect_step 0x300084be 1 (by decide) (.base 0 (.d8 0x2f)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 128) (RestInside.out (n := 128) f40 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 129) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000848c) f40 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 130) (RestInside.exec (n := 130) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000848f) f41 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 131) (RestInside.exec (n := 131) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008493) f42 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 132) (RestInside.exec (n := 132) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008497) f43 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 133) (RestInside.exec (n := 133) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000849b) f44 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 134) (RestInside.exec (n := 134) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000849f) f45 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 135) (RestInside.exec (n := 135) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084a3) f46 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 136) (RestInside.exec (n := 136) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084a7) f47 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 137) (RestInside.exec (n := 137) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084aa) f48 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 138) (RestInside.exec (n := 138) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084ae) f49 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 139) (RestInside.exec (n := 139) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084b2) f50 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 140) (RestInside.exec (n := 140) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084b6) f51 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 141) (RestInside.exec (n := 141) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084ba) f52 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 142) (RestInside.exec (n := 142) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084be) f53 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 143) (RestInside.exec (n := 143) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084c1) f54 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact Rest.br (n := 144) (by decide) rfl

theorem rest_l1083c7_1 [Bindings] (code : CodeMap) :
    Rest (n := 90) code lifted (codeRange 0x300083c7 bytes_l1083c7) [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (22, 22), (39, 39), (50, 50), (51, 51)]
      35 0x30008426 bytes_l1083c7_1 b_l1083c7_1 := by
  have f20 : InstrSpec 0x30008426 [0x44, 0x0F, 0xB6, 0x5C, 0x24, 0x30] (LoadPre 0x30008426 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x30008426 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008426 6 11 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 4] [] [.reg 11, .rip] :=
    (movzxR32M8Effect_footprint 0x30008426 6 11 (.sib 4 none 0 (.d8 0x30))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008426 0x44 (by decide) 3 (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f21 : InstrSpec 0x3000842c [0x44, 0x32, 0x5A, 0x28] (LoadPre 0x3000842c (fun s => AddrMode.addr (.base 2 (.d8 0x28)) s (0x3000842c + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000842c 4 11 (.base 2 (.d8 0x28)))
      [.gpr 11, .gpr 2] [] [.reg 11, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000842c 4 11 (.base 2 (.d8 0x28))).toInstrSpec (xor_r8_m8_rex_effect_step 0x3000842c 0x44 (by decide) 3 (.base 2 (.d8 0x28)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f22 : InstrSpec 0x30008430 [0x0F, 0xB6, 0x5C, 0x24, 0x31] (LoadPre 0x30008430 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x31)) s (0x30008430 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30008430 5 3 (.sib 4 none 0 (.d8 0x31)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (movzxR32M8Effect_footprint 0x30008430 5 3 (.sib 4 none 0 (.d8 0x31))).toInstrSpec (movzx_r32_m8_effect_step 0x30008430 3 (.sib 4 none 0 (.d8 0x31)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f23 : InstrSpec 0x30008435 [0x32, 0x5A, 0x29] (LoadPre 0x30008435 (fun s => AddrMode.addr (.base 2 (.d8 0x29)) s (0x30008435 + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x30008435 3 3 (.base 2 (.d8 0x29)))
      [.gpr 3, .gpr 2] [] [.reg 3, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008435 3 3 (.base 2 (.d8 0x29))).toInstrSpec (xor_r8_m8_effect_step 0x30008435 3 (by decide) (.base 2 (.d8 0x29)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f24 : InstrSpec 0x30008438 [0x0F, 0xB6, 0x6C, 0x24, 0x32] (LoadPre 0x30008438 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x32)) s (0x30008438 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30008438 5 5 (.sib 4 none 0 (.d8 0x32)))
      [.gpr 4] [] [.reg 5, .rip] :=
    (movzxR32M8Effect_footprint 0x30008438 5 5 (.sib 4 none 0 (.d8 0x32))).toInstrSpec (movzx_r32_m8_effect_step 0x30008438 5 (.sib 4 none 0 (.d8 0x32)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f25 : InstrSpec 0x3000843d [0x40, 0x32, 0x6A, 0x2A] (LoadPre 0x3000843d (fun s => AddrMode.addr (.base 2 (.d8 0x2a)) s (0x3000843d + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000843d 4 5 (.base 2 (.d8 0x2a)))
      [.gpr 5, .gpr 2] [] [.reg 5, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000843d 4 5 (.base 2 (.d8 0x2a))).toInstrSpec (xor_r8_m8_rex_effect_step 0x3000843d 0x40 (by decide) 5 (.base 2 (.d8 0x2a)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f26 : InstrSpec 0x30008441 [0x44, 0x0F, 0xB6, 0x74, 0x24, 0x33] (LoadPre 0x30008441 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x33)) s (0x30008441 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008441 6 14 (.sib 4 none 0 (.d8 0x33)))
      [.gpr 4] [] [.reg 14, .rip] :=
    (movzxR32M8Effect_footprint 0x30008441 6 14 (.sib 4 none 0 (.d8 0x33))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008441 0x44 (by decide) 6 (.sib 4 none 0 (.d8 0x33)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f27 : InstrSpec 0x30008447 [0x44, 0x32, 0x72, 0x2B] (LoadPre 0x30008447 (fun s => AddrMode.addr (.base 2 (.d8 0x2b)) s (0x30008447 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008447 4 14 (.base 2 (.d8 0x2b)))
      [.gpr 14, .gpr 2] [] [.reg 14, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008447 4 14 (.base 2 (.d8 0x2b))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008447 0x44 (by decide) 6 (.base 2 (.d8 0x2b)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f28 : InstrSpec 0x3000844b [0x44, 0x0F, 0xB6, 0x7C, 0x24, 0x34] (LoadPre 0x3000844b (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x34)) s (0x3000844b + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x3000844b 6 15 (.sib 4 none 0 (.d8 0x34)))
      [.gpr 4] [] [.reg 15, .rip] :=
    (movzxR32M8Effect_footprint 0x3000844b 6 15 (.sib 4 none 0 (.d8 0x34))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000844b 0x44 (by decide) 7 (.sib 4 none 0 (.d8 0x34)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f29 : InstrSpec 0x30008451 [0x44, 0x32, 0x7A, 0x2C] (LoadPre 0x30008451 (fun s => AddrMode.addr (.base 2 (.d8 0x2c)) s (0x30008451 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008451 4 15 (.base 2 (.d8 0x2c)))
      [.gpr 15, .gpr 2] [] [.reg 15, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008451 4 15 (.base 2 (.d8 0x2c))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008451 0x44 (by decide) 7 (.base 2 (.d8 0x2c)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f30 : InstrSpec 0x30008455 [0x44, 0x0F, 0xB6, 0x64, 0x24, 0x35] (LoadPre 0x30008455 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x35)) s (0x30008455 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008455 6 12 (.sib 4 none 0 (.d8 0x35)))
      [.gpr 4] [] [.reg 12, .rip] :=
    (movzxR32M8Effect_footprint 0x30008455 6 12 (.sib 4 none 0 (.d8 0x35))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008455 0x44 (by decide) 4 (.sib 4 none 0 (.d8 0x35)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f31 : InstrSpec 0x3000845b [0x44, 0x32, 0x62, 0x2D] (LoadPre 0x3000845b (fun s => AddrMode.addr (.base 2 (.d8 0x2d)) s (0x3000845b + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000845b 4 12 (.base 2 (.d8 0x2d)))
      [.gpr 12, .gpr 2] [] [.reg 12, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000845b 4 12 (.base 2 (.d8 0x2d))).toInstrSpec (xor_r8_m8_rex_effect_step 0x3000845b 0x44 (by decide) 4 (.base 2 (.d8 0x2d)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f32 : InstrSpec 0x3000845f [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x36] (LoadPre 0x3000845f (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x36)) s (0x3000845f + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x3000845f 6 13 (.sib 4 none 0 (.d8 0x36)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x3000845f 6 13 (.sib 4 none 0 (.d8 0x36))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000845f 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x36)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f33 : InstrSpec 0x30008465 [0x44, 0x32, 0x6A, 0x2E] (LoadPre 0x30008465 (fun s => AddrMode.addr (.base 2 (.d8 0x2e)) s (0x30008465 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008465 4 13 (.base 2 (.d8 0x2e)))
      [.gpr 13, .gpr 2] [] [.reg 13, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008465 4 13 (.base 2 (.d8 0x2e))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008465 0x44 (by decide) 5 (.base 2 (.d8 0x2e)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f34 : InstrSpec 0x30008469 [0x0F, 0xB6, 0x4C, 0x24, 0x37] (LoadPre 0x30008469 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x37)) s (0x30008469 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30008469 5 1 (.sib 4 none 0 (.d8 0x37)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008469 5 1 (.sib 4 none 0 (.d8 0x37))).toInstrSpec (movzx_r32_m8_effect_step 0x30008469 1 (.sib 4 none 0 (.d8 0x37)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f35 : InstrSpec 0x3000846e [0x32, 0x4A, 0x2F] (LoadPre 0x3000846e (fun s => AddrMode.addr (.base 2 (.d8 0x2f)) s (0x3000846e + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x3000846e 3 1 (.base 2 (.d8 0x2f)))
      [.gpr 1, .gpr 2] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000846e 3 1 (.base 2 (.d8 0x2f))).toInstrSpec (xor_r8_m8_effect_step 0x3000846e 1 (by decide) (.base 2 (.d8 0x2f)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f36 : InstrSpec 0x30008471 [0x0F, 0xB6, 0x94, 0x24, 0x88, 0x00, 0x00, 0x00] (LoadPre 0x30008471 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x30008471 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008471 8 2 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 4] [] [.reg 2, .rip] :=
    (movzxR32M8Effect_footprint 0x30008471 8 2 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (movzx_r32_m8_effect_step 0x30008471 2 (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f37 : InstrSpec 0x30008479 [0x88, 0x50, 0x20] (StorePre 0x30008479 3 (fun s => AddrMode.addr (.base 0 (.d8 0x20)) s (0x30008479 + BitVec.ofNat 64 3)) 1) (movM8R8Effect 0x30008479 3 2 (.base 0 (.d8 0x20)))
      [.gpr 2, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008479 3 2 (.base 0 (.d8 0x20))).toInstrSpec (mov_m8_r8_effect_step 0x30008479 2 (by decide) (.base 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f38 : InstrSpec 0x3000847c [0x0F, 0xB6, 0x94, 0x24, 0x80, 0x00, 0x00, 0x00] (LoadPre 0x3000847c (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x3000847c + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x3000847c 8 2 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 4] [] [.reg 2, .rip] :=
    (movzxR32M8Effect_footprint 0x3000847c 8 2 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (movzx_r32_m8_effect_step 0x3000847c 2 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f39 : InstrSpec 0x30008484 [0x88, 0x50, 0x21] (StorePre 0x30008484 3 (fun s => AddrMode.addr (.base 0 (.d8 0x21)) s (0x30008484 + BitVec.ofNat 64 3)) 1) (movM8R8Effect 0x30008484 3 2 (.base 0 (.d8 0x21)))
      [.gpr 2, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008484 3 2 (.base 0 (.d8 0x21))).toInstrSpec (mov_m8_r8_effect_step 0x30008484 2 (by decide) (.base 0 (.d8 0x21)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 90) (RestInside.out (n := 90) f20 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 91) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 90), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000842c) f20 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 92) (RestInside.out (n := 92) f21 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 93) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008430) f21 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 94) (RestInside.out (n := 94) f22 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 95) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 94), (4, 4), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008435) f22 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 96) (RestInside.out (n := 96) f23 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 97) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 96), (4, 4), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008438) f23 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 98) (RestInside.out (n := 98) f24 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 99) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 96), (4, 4), (5, 98), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000843d) f24 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 100) (RestInside.out (n := 100) f25 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 101) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008441) f25 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 102) (RestInside.out (n := 102) f26 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 103) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (14, 102), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008447) f26 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 104) (RestInside.out (n := 104) f27 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 105) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (14, 104), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000844b) f27 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 106) (RestInside.out (n := 106) f28 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 107) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (14, 104), (15, 106), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008451) f28 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 108) (RestInside.out (n := 108) f29 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 109) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008455) f29 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 110) (RestInside.out (n := 110) f30 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 111) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 110), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000845b) f30 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 112) (RestInside.out (n := 112) f31 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 113) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000845f) f31 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 114) (RestInside.out (n := 114) f32 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 115) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 114), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008465) f32 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 116) (RestInside.out (n := 116) f33 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 117) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008469) f33 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 118) (RestInside.out (n := 118) f34 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 119) (ρ' := [(0, 55), (1, 118), (2, 2), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000846e) f34 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 120) (RestInside.out (n := 120) f35 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 121) (ρ' := [(0, 55), (1, 120), (2, 2), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008471) f35 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 122) (RestInside.out (n := 122) f36 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 123) (ρ' := [(0, 55), (1, 120), (2, 122), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008479) f36 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 124) (RestInside.exec (n := 124) (ρ' := [(0, 55), (1, 120), (2, 122), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000847c) f37 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 125) (RestInside.out (n := 125) f38 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 126) (ρ' := [(0, 55), (1, 120), (2, 125), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008484) f38 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 127) (RestInside.exec (n := 127) (ρ' := [(0, 55), (1, 120), (2, 125), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008487) f39 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l1083c7_2 code

theorem rest_l1083c7 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x300083c7 bytes_l1083c7) (entryMap (live .l1083c7))
      55 0x300083c7 bytes_l1083c7 b_l1083c7 := by
  have f0 : InstrSpec 0x300083c7 [0x0F, 0xB6, 0x74, 0x24, 0x28] (LoadPre 0x300083c7 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x300083c7 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x300083c7 5 6 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x300083c7 5 6 (.sib 4 none 0 (.d8 0x28))).toInstrSpec (movzx_r32_m8_effect_step 0x300083c7 6 (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x300083cc [0x48, 0x89, 0xC8] (fun s => s.RIP = 0x300083cc) (movR64R64Effect 0x300083cc 0 1)
      [.gpr 1] [] [.reg 0, .rip] :=
    (movR64R64Effect_footprint 0x300083cc 0 1).toInstrSpec (mov_r64_r64_effect_step 0x300083cc 0x48 0xc8 (by decide) (by decide)) pre_rip
  have f2 : InstrSpec 0x300083cf [0x0F, 0xB6, 0x4C, 0x24, 0x29] (LoadPre 0x300083cf (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x29)) s (0x300083cf + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x300083cf 5 1 (.sib 4 none 0 (.d8 0x29)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300083cf 5 1 (.sib 4 none 0 (.d8 0x29))).toInstrSpec (movzx_r32_m8_effect_step 0x300083cf 1 (.sib 4 none 0 (.d8 0x29)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x300083d4 [0x40, 0x32, 0x72, 0x20] (LoadPre 0x300083d4 (fun s => AddrMode.addr (.base 2 (.d8 0x20)) s (0x300083d4 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300083d4 4 6 (.base 2 (.d8 0x20)))
      [.gpr 6, .gpr 2] [] [.reg 6, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300083d4 4 6 (.base 2 (.d8 0x20))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300083d4 0x40 (by decide) 6 (.base 2 (.d8 0x20)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f4 : InstrSpec 0x300083d8 [0x40, 0x88, 0xB4, 0x24, 0x88, 0x00, 0x00, 0x00] (StorePre 0x300083d8 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x300083d8 + BitVec.ofNat 64 8)) 1) (movM8R8Effect 0x300083d8 8 6 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300083d8 8 6 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300083d8 0x40 (by decide) 6 (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f5 : InstrSpec 0x300083e0 [0x32, 0x4A, 0x21] (LoadPre 0x300083e0 (fun s => AddrMode.addr (.base 2 (.d8 0x21)) s (0x300083e0 + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x300083e0 3 1 (.base 2 (.d8 0x21)))
      [.gpr 1, .gpr 2] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300083e0 3 1 (.base 2 (.d8 0x21))).toInstrSpec (xor_r8_m8_effect_step 0x300083e0 1 (by decide) (.base 2 (.d8 0x21)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f6 : InstrSpec 0x300083e3 [0x88, 0x8C, 0x24, 0x80, 0x00, 0x00, 0x00] (StorePre 0x300083e3 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x300083e3 + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x300083e3 7 1 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300083e3 7 1 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (mov_m8_r8_effect_step 0x300083e3 1 (by decide) (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f7 : InstrSpec 0x300083ea [0x0F, 0xB6, 0x4C, 0x24, 0x2A] (LoadPre 0x300083ea (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2a)) s (0x300083ea + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x300083ea 5 1 (.sib 4 none 0 (.d8 0x2a)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300083ea 5 1 (.sib 4 none 0 (.d8 0x2a))).toInstrSpec (movzx_r32_m8_effect_step 0x300083ea 1 (.sib 4 none 0 (.d8 0x2a)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f8 : InstrSpec 0x300083ef [0x32, 0x4A, 0x22] (LoadPre 0x300083ef (fun s => AddrMode.addr (.base 2 (.d8 0x22)) s (0x300083ef + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x300083ef 3 1 (.base 2 (.d8 0x22)))
      [.gpr 1, .gpr 2] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300083ef 3 1 (.base 2 (.d8 0x22))).toInstrSpec (xor_r8_m8_effect_step 0x300083ef 1 (by decide) (.base 2 (.d8 0x22)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f9 : InstrSpec 0x300083f2 [0x88, 0x4C, 0x24, 0x78] (StorePre 0x300083f2 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x300083f2 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300083f2 4 1 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300083f2 4 1 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (mov_m8_r8_effect_step 0x300083f2 1 (by decide) (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f10 : InstrSpec 0x300083f6 [0x0F, 0xB6, 0x74, 0x24, 0x2B] (LoadPre 0x300083f6 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2b)) s (0x300083f6 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x300083f6 5 6 (.sib 4 none 0 (.d8 0x2b)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x300083f6 5 6 (.sib 4 none 0 (.d8 0x2b))).toInstrSpec (movzx_r32_m8_effect_step 0x300083f6 6 (.sib 4 none 0 (.d8 0x2b)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f11 : InstrSpec 0x300083fb [0x40, 0x32, 0x72, 0x23] (LoadPre 0x300083fb (fun s => AddrMode.addr (.base 2 (.d8 0x23)) s (0x300083fb + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300083fb 4 6 (.base 2 (.d8 0x23)))
      [.gpr 6, .gpr 2] [] [.reg 6, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300083fb 4 6 (.base 2 (.d8 0x23))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300083fb 0x40 (by decide) 6 (.base 2 (.d8 0x23)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f12 : InstrSpec 0x300083ff [0x0F, 0xB6, 0x7C, 0x24, 0x2C] (LoadPre 0x300083ff (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s (0x300083ff + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x300083ff 5 7 (.sib 4 none 0 (.d8 0x2c)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (movzxR32M8Effect_footprint 0x300083ff 5 7 (.sib 4 none 0 (.d8 0x2c))).toInstrSpec (movzx_r32_m8_effect_step 0x300083ff 7 (.sib 4 none 0 (.d8 0x2c)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f13 : InstrSpec 0x30008404 [0x40, 0x32, 0x7A, 0x24] (LoadPre 0x30008404 (fun s => AddrMode.addr (.base 2 (.d8 0x24)) s (0x30008404 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008404 4 7 (.base 2 (.d8 0x24)))
      [.gpr 7, .gpr 2] [] [.reg 7, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008404 4 7 (.base 2 (.d8 0x24))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008404 0x40 (by decide) 7 (.base 2 (.d8 0x24)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f14 : InstrSpec 0x30008408 [0x44, 0x0F, 0xB6, 0x44, 0x24, 0x2D] (LoadPre 0x30008408 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2d)) s (0x30008408 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008408 6 8 (.sib 4 none 0 (.d8 0x2d)))
      [.gpr 4] [] [.reg 8, .rip] :=
    (movzxR32M8Effect_footprint 0x30008408 6 8 (.sib 4 none 0 (.d8 0x2d))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008408 0x44 (by decide) 0 (.sib 4 none 0 (.d8 0x2d)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f15 : InstrSpec 0x3000840e [0x44, 0x32, 0x42, 0x25] (LoadPre 0x3000840e (fun s => AddrMode.addr (.base 2 (.d8 0x25)) s (0x3000840e + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000840e 4 8 (.base 2 (.d8 0x25)))
      [.gpr 8, .gpr 2] [] [.reg 8, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000840e 4 8 (.base 2 (.d8 0x25))).toInstrSpec (xor_r8_m8_rex_effect_step 0x3000840e 0x44 (by decide) 0 (.base 2 (.d8 0x25)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f16 : InstrSpec 0x30008412 [0x44, 0x0F, 0xB6, 0x4C, 0x24, 0x2E] (LoadPre 0x30008412 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2e)) s (0x30008412 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008412 6 9 (.sib 4 none 0 (.d8 0x2e)))
      [.gpr 4] [] [.reg 9, .rip] :=
    (movzxR32M8Effect_footprint 0x30008412 6 9 (.sib 4 none 0 (.d8 0x2e))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008412 0x44 (by decide) 1 (.sib 4 none 0 (.d8 0x2e)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f17 : InstrSpec 0x30008418 [0x44, 0x32, 0x4A, 0x26] (LoadPre 0x30008418 (fun s => AddrMode.addr (.base 2 (.d8 0x26)) s (0x30008418 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008418 4 9 (.base 2 (.d8 0x26)))
      [.gpr 9, .gpr 2] [] [.reg 9, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008418 4 9 (.base 2 (.d8 0x26))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008418 0x44 (by decide) 1 (.base 2 (.d8 0x26)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f18 : InstrSpec 0x3000841c [0x44, 0x0F, 0xB6, 0x54, 0x24, 0x2F] (LoadPre 0x3000841c (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2f)) s (0x3000841c + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x3000841c 6 10 (.sib 4 none 0 (.d8 0x2f)))
      [.gpr 4] [] [.reg 10, .rip] :=
    (movzxR32M8Effect_footprint 0x3000841c 6 10 (.sib 4 none 0 (.d8 0x2f))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000841c 0x44 (by decide) 2 (.sib 4 none 0 (.d8 0x2f)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f19 : InstrSpec 0x30008422 [0x44, 0x32, 0x52, 0x27] (LoadPre 0x30008422 (fun s => AddrMode.addr (.base 2 (.d8 0x27)) s (0x30008422 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008422 4 10 (.base 2 (.d8 0x27)))
      [.gpr 10, .gpr 2] [] [.reg 10, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008422 4 10 (.base 2 (.d8 0x27))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008422 0x44 (by decide) 2 (.base 2 (.d8 0x27)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(1, 1), (2, 2), (4, 4), (6, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300083cc) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 55), (1, 1), (2, 2), (4, 4), (6, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300083cf) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(0, 55), (1, 57), (2, 2), (4, 4), (6, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300083d4) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 55), (1, 57), (2, 2), (4, 4), (6, 59), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300083d8) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.exec (n := 61) (ρ' := [(0, 55), (1, 57), (2, 2), (4, 4), (6, 59), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300083e0) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 62) (RestInside.out (n := 62) f5 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 63) (ρ' := [(0, 55), (1, 62), (2, 2), (4, 4), (6, 59), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300083e3) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 64) (RestInside.exec (n := 64) (ρ' := [(0, 55), (1, 62), (2, 2), (4, 4), (6, 59), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300083ea) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f7 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 55), (1, 65), (2, 2), (4, 4), (6, 59), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300083ef) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f8 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 68) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 59), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300083f2) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 69) (RestInside.exec (n := 69) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 59), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300083f6) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 70) (RestInside.out (n := 70) f10 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 71) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 70), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300083fb) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 72) (RestInside.out (n := 72) f11 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 73) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300083ff) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 74) (RestInside.out (n := 74) f12 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 75) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (7, 74), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008404) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 76) (RestInside.out (n := 76) f13 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 77) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (7, 76), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008408) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 78) (RestInside.out (n := 78) f14 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 79) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (7, 76), (8, 78), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000840e) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 80) (RestInside.out (n := 80) f15 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 81) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (7, 76), (8, 80), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008412) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 82) (RestInside.out (n := 82) f16 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 83) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (7, 76), (8, 80), (9, 82), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008418) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 84) (RestInside.out (n := 84) f17 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 85) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (7, 76), (8, 80), (9, 84), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000841c) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 86) (RestInside.out (n := 86) f18 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 87) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (7, 76), (8, 80), (9, 84), (10, 86), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008422) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 88) (RestInside.out (n := 88) f19 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 89) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008426) f19 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l1083c7_1 code

theorem block_l1083c7 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l1083c7 :=
  Rest.liftedBlock (rest_l1083c7 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l1083c7 x hx)

theorem rest_l1084c1 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x300084c1 bytes_l1084c1) (entryMap (live .l1084c1))
      8 0x300084c1 bytes_l1084c1 b_l1084c1 := by
  have f0 : InstrSpec 0x300084c1 [0x48, 0x81, 0xC4, 0xD8, 0x06, 0x00, 0x00] (fun s => s.RIP = 0x300084c1) (addR64Imm32Effect 0x300084c1 4 0x6d8)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    (addR64Imm32Effect_footprint 0x300084c1 4 0x6d8).toInstrSpec (add_r64_imm32_effect_step 0x300084c1 0x48 0xc4 0x6d8 (by decide) (by decide) (by decide)) pre_rip
  have f1 : InstrSpec 0x300084c8 [0x5B] (PopPre 0x300084c8) (popR64Effect 0x300084c8 1 3)
      [.gpr 4] [] [.reg 3, .reg 4, .rip] :=
    (popR64Effect_footprint 0x300084c8 1 3).toInstrSpec (pop_r64_effect_step 0x300084c8 0x5b (by decide) (by decide)) (LoadPre.of_stateOf (by aes_lift_reads))
  have f2 : InstrSpec 0x300084c9 [0x41, 0x5C] (PopPre 0x300084c9) (popR64Effect 0x300084c9 2 12)
      [.gpr 4] [] [.reg 12, .reg 4, .rip] :=
    (popR64Effect_footprint 0x300084c9 2 12).toInstrSpec (pop_r64_rex_effect_step 0x300084c9 0x41 0x5c (by decide) (by decide) (by decide)) (LoadPre.of_stateOf (by aes_lift_reads))
  have f3 : InstrSpec 0x300084cb [0x41, 0x5D] (PopPre 0x300084cb) (popR64Effect 0x300084cb 2 13)
      [.gpr 4] [] [.reg 13, .reg 4, .rip] :=
    (popR64Effect_footprint 0x300084cb 2 13).toInstrSpec (pop_r64_rex_effect_step 0x300084cb 0x41 0x5d (by decide) (by decide) (by decide)) (LoadPre.of_stateOf (by aes_lift_reads))
  have f4 : InstrSpec 0x300084cd [0x41, 0x5E] (PopPre 0x300084cd) (popR64Effect 0x300084cd 2 14)
      [.gpr 4] [] [.reg 14, .reg 4, .rip] :=
    (popR64Effect_footprint 0x300084cd 2 14).toInstrSpec (pop_r64_rex_effect_step 0x300084cd 0x41 0x5e (by decide) (by decide) (by decide)) (LoadPre.of_stateOf (by aes_lift_reads))
  have f5 : InstrSpec 0x300084cf [0x41, 0x5F] (PopPre 0x300084cf) (popR64Effect 0x300084cf 2 15)
      [.gpr 4] [] [.reg 15, .reg 4, .rip] :=
    (popR64Effect_footprint 0x300084cf 2 15).toInstrSpec (pop_r64_rex_effect_step 0x300084cf 0x41 0x5f (by decide) (by decide) (by decide)) (LoadPre.of_stateOf (by aes_lift_reads))
  have f6 : InstrSpec 0x300084d1 [0x5D] (PopPre 0x300084d1) (popR64Effect 0x300084d1 1 5)
      [.gpr 4] [] [.reg 5, .reg 4, .rip] :=
    (popR64Effect_footprint 0x300084d1 1 5).toInstrSpec (pop_r64_effect_step 0x300084d1 0x5d (by decide) (by decide)) (LoadPre.of_stateOf (by aes_lift_reads))
  have f7 : InstrSpec 0x300084d2 [0xC3] (RetPre 0x300084d2) (retEffect)
      [.gpr 4] [] [.reg 4, .rip] :=
    (retEffect_footprint 0x300084d2).toInstrSpec (ret_effect_step 0x300084d2) (RetPre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 53), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084c8) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.out (n := 56) f1 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_
  refine RestInside.exec (n := 57) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 55), (4, 56), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084c9) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 58) (RestInside.out (n := 58) f2 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.out (n := 59) f2 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_
  refine RestInside.exec (n := 60) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 55), (4, 59), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 58), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084cb) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f3 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.out (n := 62) f3 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_
  refine RestInside.exec (n := 63) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 55), (4, 62), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 58), (13, 61), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084cd) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 64) (RestInside.out (n := 64) f4 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.out (n := 65) f4 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_
  refine RestInside.exec (n := 66) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 55), (4, 65), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 58), (13, 61), (14, 64), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084cf) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f5 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.out (n := 68) f5 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_
  refine RestInside.exec (n := 69) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 55), (4, 68), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 58), (13, 61), (14, 64), (15, 67), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084d1) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 70) (RestInside.out (n := 70) f6 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.out (n := 71) f6 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_
  refine RestInside.exec (n := 72) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 55), (4, 71), (5, 70), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 58), (13, 61), (14, 64), (15, 67), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084d2) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f7 (.target) trivial (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.out (n := 74) f7 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_
  exact RestInside.ret (n := 75) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 55), (4, 74), (5, 70), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 58), (13, 61), (14, 64), (15, 67), (22, 22), (39, 39), (50, 50), (51, 51)]) f7 (by decide) rfl rfl rfl (by decide)

theorem block_l1084c1 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l1084c1 :=
  Rest.liftedBlock (rest_l1084c1 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l1084c1 x hx)

section Steps

variable (code : CodeMap)
    (rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15 : BitVec 64)
    (cf pf af zf sf of : Bool) (df : BitVec 1)
    (xmm0 xmm1 xmm2 xmm3 xmm4 xmm5 xmm6 xmm7 xmm8 xmm9 xmm10 xmm11 xmm12 xmm13 xmm14 xmm15 : BitVec 128)
    (mxcsr : BitVec 32) (st0 st1 st2 st3 st4 st5 st6 st7 : BitVec 80) (fsw : BitVec 16)
    (fcc : BitVec 4) (ftw fcw : BitVec 16) (fpuPtr : BitVec 171) (mem : Ram)

set_option hygiene false in
local notation "args" =>
  (#v[⟨64, rax⟩, ⟨64, rcx⟩, ⟨64, rdx⟩, ⟨64, rbx⟩, ⟨64, rsp⟩, ⟨64, rbp⟩, ⟨64, rsi⟩, ⟨64, rdi⟩, ⟨64, r8⟩, ⟨64, r9⟩, ⟨64, r10⟩, ⟨64, r11⟩, ⟨64, r12⟩, ⟨64, r13⟩, ⟨64, r14⟩, ⟨64, r15⟩] : Vector Value 16) ++
  (#v[.ofBool cf, .ofBool pf, .ofBool af, .ofBool zf, .ofBool sf, .ofBool of, ⟨1, df⟩] : Vector Value 7) ++
  (#v[⟨128, xmm0⟩, ⟨128, xmm1⟩, ⟨128, xmm2⟩, ⟨128, xmm3⟩, ⟨128, xmm4⟩, ⟨128, xmm5⟩, ⟨128, xmm6⟩, ⟨128, xmm7⟩, ⟨128, xmm8⟩, ⟨128, xmm9⟩, ⟨128, xmm10⟩, ⟨128, xmm11⟩, ⟨128, xmm12⟩, ⟨128, xmm13⟩, ⟨128, xmm14⟩, ⟨128, xmm15⟩, ⟨32, mxcsr⟩, ⟨80, st0⟩, ⟨80, st1⟩, ⟨80, st2⟩, ⟨80, st3⟩, ⟨80, st4⟩, ⟨80, st5⟩, ⟨80, st6⟩, ⟨80, st7⟩, ⟨16, fsw⟩, ⟨4, fcc⟩, ⟨16, ftw⟩, ⟨16, fcw⟩, ⟨171, fpuPtr⟩] : Vector Value 30)

end Steps

end AesGcm.Proofs.Machine.LIR
