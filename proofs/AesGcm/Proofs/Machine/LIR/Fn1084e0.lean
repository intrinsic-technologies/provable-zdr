import AesGcm.Proofs.Machine.Instructions.Memory16
import AesGcm.Proofs.Machine.Instructions.HighByteStore
import AesGcm.Proofs.Machine.LIR.Program
import X86Proofs.Instructions.Branch.Triple
import AesGcm.Proofs.CFG.Lift.Generated.Values

namespace AesGcm.Proofs.Machine.LIR

open AesGcm.Proofs.Machine.Instructions
open X86 X86.Machine X86.UserProcess _root_.AesGcm.CFG AesGcm.CFG.CFG AesGcm.CFG.Lift _root_.X86Proofs

theorem rest_l1084e0 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x300084e0 bytes_l1084e0) (entryMap (live .l1084e0))
      14 0x300084e0 bytes_l1084e0 b_l1084e0 := by
  have f0 : InstrSpec 0x300084e0 [0x55] (PushPre 0x300084e0 1) (pushR64Effect 0x300084e0 1 5)
      [.gpr 4, .gpr 5] [] [.reg 4, .rip] :=
    (pushR64Effect_footprint 0x300084e0 1 5).toInstrSpec (push_r64_effect_step 0x300084e0 0x55 (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  have f1 : InstrSpec 0x300084e1 [0x41, 0x57] (PushPre 0x300084e1 2) (pushR64Effect 0x300084e1 2 15)
      [.gpr 4, .gpr 15] [] [.reg 4, .rip] :=
    (pushR64Effect_footprint 0x300084e1 2 15).toInstrSpec (push_r64_rex_effect_step 0x300084e1 0x41 0x57 (by decide) (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  have f2 : InstrSpec 0x300084e3 [0x41, 0x56] (PushPre 0x300084e3 2) (pushR64Effect 0x300084e3 2 14)
      [.gpr 4, .gpr 14] [] [.reg 4, .rip] :=
    (pushR64Effect_footprint 0x300084e3 2 14).toInstrSpec (push_r64_rex_effect_step 0x300084e3 0x41 0x56 (by decide) (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  have f3 : InstrSpec 0x300084e5 [0x41, 0x55] (PushPre 0x300084e5 2) (pushR64Effect 0x300084e5 2 13)
      [.gpr 4, .gpr 13] [] [.reg 4, .rip] :=
    (pushR64Effect_footprint 0x300084e5 2 13).toInstrSpec (push_r64_rex_effect_step 0x300084e5 0x41 0x55 (by decide) (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  have f4 : InstrSpec 0x300084e7 [0x41, 0x54] (PushPre 0x300084e7 2) (pushR64Effect 0x300084e7 2 12)
      [.gpr 4, .gpr 12] [] [.reg 4, .rip] :=
    (pushR64Effect_footprint 0x300084e7 2 12).toInstrSpec (push_r64_rex_effect_step 0x300084e7 0x41 0x54 (by decide) (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  have f5 : InstrSpec 0x300084e9 [0x53] (PushPre 0x300084e9 1) (pushR64Effect 0x300084e9 1 3)
      [.gpr 4, .gpr 3] [] [.reg 4, .rip] :=
    (pushR64Effect_footprint 0x300084e9 1 3).toInstrSpec (push_r64_effect_step 0x300084e9 0x53 (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  have f6 : InstrSpec 0x300084ea [0x48, 0x81, 0xEC, 0xD8, 0x08, 0x00, 0x00] (fun s => s.RIP = 0x300084ea) (subR64Imm32Effect 0x300084ea 4 0x8d8)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    (subR64Imm32Effect_footprint 0x300084ea 4 0x8d8).toInstrSpec (sub_r64_imm32_effect_step 0x300084ea 0x48 0xec 0x8d8 (by decide) (by decide) (by decide)) pre_rip
  have f7 : InstrSpec 0x300084f1 [0x48, 0x89, 0xF3] (fun s => s.RIP = 0x300084f1) (movR64R64Effect 0x300084f1 3 6)
      [.gpr 6] [] [.reg 3, .rip] :=
    (movR64R64Effect_footprint 0x300084f1 3 6).toInstrSpec (mov_r64_r64_effect_step 0x300084f1 0x48 0xf3 (by decide) (by decide)) pre_rip
  have f8 : InstrSpec 0x300084f4 [0x48, 0x8B, 0x07] (LoadPre 0x300084f4 (fun s => AddrMode.addr (.base 7 .none) s (0x300084f4 + BitVec.ofNat 64 3)) 8) (movR64M64Effect 0x300084f4 0 (.base 7 .none))
      [.gpr 7] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x300084f4 0 (.base 7 .none)).toInstrSpec (mov_r64_m64_effect_step 0x300084f4 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f9 : InstrSpec 0x300084f7 [0x31, 0xC9] (fun s => s.RIP = 0x300084f7) (xorR32R32Effect 0x300084f7 2 1 1)
      [.gpr 1, .gpr 1] [] [.reg 1, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x300084f7 2 1 1).toInstrSpec (xor_r32_r32_effect_step 0x300084f7 0xc9 (by decide)) pre_rip
  have f10 : InstrSpec 0x300084f9 [0x48, 0xBA, 0x00, 0x10, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x300084f9) (movR64Imm64Effect 0x300084f9 2 0x1000001000)
      [] [] [.reg 2, .rip] :=
    (movR64Imm64Effect_footprint 0x300084f9 2 0x1000001000).toInstrSpec (mov_r64_imm64_effect_step 0x300084f9 0x48 0xba (by decide) (by decide) 0x1000001000) pre_rip
  have f11 : InstrSpec 0x30008503 [0x48, 0xBE, 0x0F, 0x00, 0x0F, 0x00, 0x0F, 0x00, 0x0F, 0x00] (fun s => s.RIP = 0x30008503) (movR64Imm64Effect 0x30008503 6 0xf000f000f000f)
      [] [] [.reg 6, .rip] :=
    (movR64Imm64Effect_footprint 0x30008503 6 0xf000f000f000f).toInstrSpec (mov_r64_imm64_effect_step 0x30008503 0x48 0xbe (by decide) (by decide) 0xf000f000f000f) pre_rip
  have f12 : InstrSpec 0x3000850d [0x48, 0xBF, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11] (fun s => s.RIP = 0x3000850d) (movR64Imm64Effect 0x3000850d 7 0x1111111111111111)
      [] [] [.reg 7, .rip] :=
    (movR64Imm64Effect_footprint 0x3000850d 7 0x1111111111111111).toInstrSpec (mov_r64_imm64_effect_step 0x3000850d 0x48 0xbf (by decide) (by decide) 0x1111111111111111) pre_rip
  have f13 : InstrSpec 0x30008517 [0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30008517) (fun _ => nopEffect 0x30008517 9)
      [] [] [.rip] :=
    (nopEffect_footprint 0x30008517 9).toInstrSpec (nop_m_effect_step 0x30008517 [0x66] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(1, 1), (3, 3), (4, 53), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084e1) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(1, 1), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084e3) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(1, 1), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084e5) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(1, 1), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084e7) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(1, 1), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084e9) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(1, 1), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084ea) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f6 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(1, 1), (3, 3), (4, 65), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084f1) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f7 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 68) (ρ' := [(1, 1), (3, 67), (4, 65), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084f4) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 69) (RestInside.out (n := 69) f8 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 70) (ρ' := [(0, 69), (1, 1), (3, 67), (4, 65), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084f7) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f9 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 69), (1, 71), (3, 67), (4, 65), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300084f9) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f10 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(0, 69), (1, 71), (2, 73), (3, 67), (4, 65), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008503) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f11 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(0, 69), (1, 71), (2, 73), (3, 67), (4, 65), (5, 5), (6, 75), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000850d) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f12 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 69), (1, 71), (2, 73), (3, 67), (4, 65), (5, 5), (6, 75), (7, 77), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008517) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.exec (n := 79) (ρ' := [(0, 69), (1, 71), (2, 73), (3, 67), (4, 65), (5, 5), (6, 75), (7, 77), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008520) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact Rest.br (n := 80) (by decide) rfl

theorem block_l1084e0 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l1084e0 :=
  Rest.liftedBlock (rest_l1084e0 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l1084e0 x hx)

theorem rest_l108520_1 [Bindings] (code : CodeMap) :
    Rest (n := 92) code lifted (codeRange 0x30008520 bytes_l108520) [(0, 0), (1, 88), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 85), (9, 71), (10, 75), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 90), (22, 22), (39, 39), (50, 50), (51, 51)]
      1 0x3000856b bytes_l108520_1 b_l108520_1 := by
  exact Rest.jcc (n := 92) (jcc_rel8_effect_step 0x3000856b 5 0xb3) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem rest_l108520 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30008520 bytes_l108520) (entryMap (live .l108520))
      21 0x30008520 bytes_l108520 b_l108520 := by
  have f0 : InstrSpec 0x30008520 [0x44, 0x0F, 0xB7, 0x04, 0x48] (LoadPre 0x30008520 (fun s => AddrMode.addr (.sib 0 (some 1) 1 .none) s (0x30008520 + BitVec.ofNat 64 5)) 2) (movzxR32M16Effect 0x30008520 5 8 (.sib 0 (some 1) 1 .none))
      [.gpr 0, .gpr 1] [] [.reg 8, .rip] :=
    (movzxR32M16Effect_footprint 0x30008520 5 8 (.sib 0 (some 1) 1 .none)).toInstrSpec (movzx_r32_m16_rex_effect_step 0x30008520 0x44 (by decide) 0 (.sib 0 (some 1) 1 .none) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x30008525 [0x4D, 0x89, 0xC1] (fun s => s.RIP = 0x30008525) (movR64R64Effect 0x30008525 9 8)
      [.gpr 8] [] [.reg 9, .rip] :=
    (movR64R64Effect_footprint 0x30008525 9 8).toInstrSpec (mov_r64_r64_effect_step 0x30008525 0x4d 0xc1 (by decide) (by decide)) pre_rip
  have f2 : InstrSpec 0x30008528 [0x49, 0xC1, 0xE1, 0x18] (fun s => s.RIP = 0x30008528) (shlR64Effect 0x30008528 4 9 24)
      [.gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 9, .flags, .rip] :=
    (shlR64Effect_footprint 0x30008528 4 9 24).toInstrSpec (shl_r64_imm8_effect_step 0x30008528 0x49 0xe1 0x18 (by decide) (by decide) (by decide)) pre_rip
  have f3 : InstrSpec 0x3000852c [0x4D, 0x09, 0xC1] (fun s => s.RIP = 0x3000852c) (orR64R64Effect 0x3000852c 9 8)
      [.gpr 9, .gpr 8] [] [.reg 9, .flags, .rip] :=
    (orR64R64Effect_footprint 0x3000852c 9 8).toInstrSpec (or_r64_r64_effect_step 0x3000852c 0x4d 0xc1 (by decide) (by decide)) pre_rip
  have f4 : InstrSpec 0x3000852f [0x4C, 0x0F, 0xAF, 0xC2] (fun s => s.RIP = 0x3000852f) (imulR64R64Effect 0x3000852f 4 8 2)
      [.gpr 8, .gpr 2] [] [.reg 8, .flags, .rip] :=
    (imulR64R64Effect_footprint 0x3000852f 4 8 2).toInstrSpec (imul_r64_r64_effect_step 0x3000852f 0x4c (by decide) 0xc2 (by decide)) pre_rip
  have f5 : InstrSpec 0x30008533 [0x4D, 0x09, 0xC8] (fun s => s.RIP = 0x30008533) (orR64R64Effect 0x30008533 8 9)
      [.gpr 8, .gpr 9] [] [.reg 8, .flags, .rip] :=
    (orR64R64Effect_footprint 0x30008533 8 9).toInstrSpec (or_r64_r64_effect_step 0x30008533 0x4d 0xc8 (by decide) (by decide)) pre_rip
  have f6 : InstrSpec 0x30008536 [0x49, 0x21, 0xF0] (fun s => s.RIP = 0x30008536) (andR64R64Effect 0x30008536 8 6)
      [.gpr 8, .gpr 6] [] [.reg 8, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30008536 8 6).toInstrSpec (and_r64_r64_effect_step 0x30008536 0x49 0xf0 (by decide) (by decide)) pre_rip
  have f7 : InstrSpec 0x30008539 [0x4D, 0x89, 0xC1] (fun s => s.RIP = 0x30008539) (movR64R64Effect 0x30008539 9 8)
      [.gpr 8] [] [.reg 9, .rip] :=
    (movR64R64Effect_footprint 0x30008539 9 8).toInstrSpec (mov_r64_r64_effect_step 0x30008539 0x4d 0xc1 (by decide) (by decide)) pre_rip
  have f8 : InstrSpec 0x3000853c [0x49, 0xC1, 0xE1, 0x06] (fun s => s.RIP = 0x3000853c) (shlR64Effect 0x3000853c 4 9 6)
      [.gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 9, .flags, .rip] :=
    (shlR64Effect_footprint 0x3000853c 4 9 6).toInstrSpec (shl_r64_imm8_effect_step 0x3000853c 0x49 0xe1 0x6 (by decide) (by decide) (by decide)) pre_rip
  have f9 : InstrSpec 0x30008540 [0x4D, 0x09, 0xC1] (fun s => s.RIP = 0x30008540) (orR64R64Effect 0x30008540 9 8)
      [.gpr 9, .gpr 8] [] [.reg 9, .flags, .rip] :=
    (orR64R64Effect_footprint 0x30008540 9 8).toInstrSpec (or_r64_r64_effect_step 0x30008540 0x4d 0xc1 (by decide) (by decide)) pre_rip
  have f10 : InstrSpec 0x30008543 [0x4D, 0x89, 0xC2] (fun s => s.RIP = 0x30008543) (movR64R64Effect 0x30008543 10 8)
      [.gpr 8] [] [.reg 10, .rip] :=
    (movR64R64Effect_footprint 0x30008543 10 8).toInstrSpec (mov_r64_r64_effect_step 0x30008543 0x4d 0xc2 (by decide) (by decide)) pre_rip
  have f11 : InstrSpec 0x30008546 [0x49, 0xC1, 0xE2, 0x09] (fun s => s.RIP = 0x30008546) (shlR64Effect 0x30008546 4 10 9)
      [.gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    (shlR64Effect_footprint 0x30008546 4 10 9).toInstrSpec (shl_r64_imm8_effect_step 0x30008546 0x49 0xe2 0x9 (by decide) (by decide) (by decide)) pre_rip
  have f12 : InstrSpec 0x3000854a [0x4F, 0x8D, 0x04, 0xC2] (fun s => s.RIP = 0x3000854a) (leaR64Effect 0x3000854a 8 (.sib 10 (some 8) 3 .none))
      [.gpr 10, .gpr 8] [] [.reg 8, .rip] :=
    (leaR64Effect_footprint 0x3000854a 8 (.sib 10 (some 8) 3 .none)).toInstrSpec (lea_r64_effect_step 0x3000854a 0x4f (by decide) 0 (.sib 10 (some 8) 3 .none) (by decide) (by decide) (by decide)) pre_rip
  have f13 : InstrSpec 0x3000854e [0x4D, 0x09, 0xC8] (fun s => s.RIP = 0x3000854e) (orR64R64Effect 0x3000854e 8 9)
      [.gpr 8, .gpr 9] [] [.reg 8, .flags, .rip] :=
    (orR64R64Effect_footprint 0x3000854e 8 9).toInstrSpec (or_r64_r64_effect_step 0x3000854e 0x4d 0xc8 (by decide) (by decide)) pre_rip
  have f14 : InstrSpec 0x30008551 [0x49, 0x21, 0xF8] (fun s => s.RIP = 0x30008551) (andR64R64Effect 0x30008551 8 7)
      [.gpr 8, .gpr 7] [] [.reg 8, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30008551 8 7).toInstrSpec (and_r64_r64_effect_step 0x30008551 0x49 0xf8 (by decide) (by decide)) pre_rip
  have f15 : InstrSpec 0x30008554 [0x4F, 0x8D, 0x04, 0x80] (fun s => s.RIP = 0x30008554) (leaR64Effect 0x30008554 8 (.sib 8 (some 8) 2 .none))
      [.gpr 8, .gpr 8] [] [.reg 8, .rip] :=
    (leaR64Effect_footprint 0x30008554 8 (.sib 8 (some 8) 2 .none)).toInstrSpec (lea_r64_effect_step 0x30008554 0x4f (by decide) 0 (.sib 8 (some 8) 2 .none) (by decide) (by decide) (by decide)) pre_rip
  have f16 : InstrSpec 0x30008558 [0x4F, 0x8D, 0x04, 0x40] (fun s => s.RIP = 0x30008558) (leaR64Effect 0x30008558 8 (.sib 8 (some 8) 1 .none))
      [.gpr 8, .gpr 8] [] [.reg 8, .rip] :=
    (leaR64Effect_footprint 0x30008558 8 (.sib 8 (some 8) 1 .none)).toInstrSpec (lea_r64_effect_step 0x30008558 0x4f (by decide) 0 (.sib 8 (some 8) 1 .none) (by decide) (by decide) (by decide)) pre_rip
  have f17 : InstrSpec 0x3000855c [0x4C, 0x89, 0x84, 0xCC, 0x18, 0x05, 0x00, 0x00] (StorePre 0x3000855c 8 (fun s => AddrMode.addr (.sib 4 (some 1) 3 (.d32 0x518)) s (0x3000855c + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x3000855c 8 (.sib 4 (some 1) 3 (.d32 0x518)))
      [.gpr 8, .gpr 4, .gpr 1] [] [.rip] :=
    (movM64R64Effect_footprint 0x3000855c 8 (.sib 4 (some 1) 3 (.d32 0x518))).toInstrSpec (mov_m64_r64_effect_step 0x3000855c 0x4c (by decide) 0 (.sib 4 (some 1) 3 (.d32 0x518)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f18 : InstrSpec 0x30008564 [0x48, 0xFF, 0xC1] (fun s => s.RIP = 0x30008564) (incR64Effect 0x30008564 1)
      [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 1, .flags, .rip] :=
    (incR64Effect_footprint 0x30008564 1).toInstrSpec (inc_r64_effect_step 0x30008564 0x48 0xc1 (by decide) (by decide) (by decide)) pre_rip
  have f19 : InstrSpec 0x30008567 [0x48, 0x83, 0xF9, 0x78] (fun s => s.RIP = 0x30008567) (cmpR64Imm8Effect 0x30008567 1 0x78)
      [.gpr 1] [] [.flags, .rip] :=
    (cmpR64Imm8Effect_footprint 0x30008567 1 0x78).toInstrSpec (cmp_r64_imm8_effect_step 0x30008567 0x48 0xf9 0x78 (by decide) (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008525) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 53), (9, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008528) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 53), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000852c) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 53), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000852f) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008533) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 63), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008536) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f6 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008539) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f7 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 68) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000853c) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 69) (RestInside.out (n := 69) f8 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 70) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 69), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008540) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f9 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 71), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008543) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f10 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 71), (10, 73), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008546) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f11 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 71), (10, 75), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000854a) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f12 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 77), (9, 71), (10, 75), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000854e) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f13 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 79), (9, 71), (10, 75), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008551) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.out (n := 81) f14 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 82) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 81), (9, 71), (10, 75), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008554) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 83) (RestInside.out (n := 83) f15 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 84) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 83), (9, 71), (10, 75), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008558) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 85) (RestInside.out (n := 85) f16 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 86) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 85), (9, 71), (10, 75), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000855c) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 87) (RestInside.exec (n := 87) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 85), (9, 71), (10, 75), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008564) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 88) (RestInside.out (n := 88) f18 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 89) (ρ' := [(0, 0), (1, 88), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 85), (9, 71), (10, 75), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008567) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 90) (RestInside.out (n := 90) f19 (.flag .ZF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 91) (ρ' := [(0, 0), (1, 88), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 85), (9, 71), (10, 75), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 90), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000856b) f19 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l108520_1 code

theorem block_l108520 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l108520 :=
  Rest.liftedBlock (rest_l108520 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l108520 x hx)

theorem rest_l10856d [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x3000856d bytes_l10856d) (entryMap (live .l10856d))
      5 0x3000856d bytes_l10856d b_l10856d := by
  have f0 : InstrSpec 0x3000856d [0x48, 0x89, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00] (StorePre 0x3000856d 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x150)) s (0x3000856d + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x3000856d 0 (.sib 4 none 0 (.d32 0x150)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x3000856d 0 (.sib 4 none 0 (.d32 0x150))).toInstrSpec (mov_m64_r64_effect_step 0x3000856d 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x150)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f1 : InstrSpec 0x30008575 [0x48, 0x8D, 0xBC, 0x24, 0x58, 0x01, 0x00, 0x00] (fun s => s.RIP = 0x30008575) (leaR64Effect 0x30008575 7 (.sib 4 none 0 (.d32 0x158)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (leaR64Effect_footprint 0x30008575 7 (.sib 4 none 0 (.d32 0x158))).toInstrSpec (lea_r64_effect_step 0x30008575 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0x158)) (by decide) (by decide) (by decide)) pre_rip
  have f2 : InstrSpec 0x3000857d [0x48, 0x8D, 0xB4, 0x24, 0x18, 0x05, 0x00, 0x00] (fun s => s.RIP = 0x3000857d) (leaR64Effect 0x3000857d 6 (.sib 4 none 0 (.d32 0x518)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (leaR64Effect_footprint 0x3000857d 6 (.sib 4 none 0 (.d32 0x518))).toInstrSpec (lea_r64_effect_step 0x3000857d 0x48 (by decide) 6 (.sib 4 none 0 (.d32 0x518)) (by decide) (by decide) (by decide)) pre_rip
  have f3 : InstrSpec 0x30008585 [0xBA, 0xC0, 0x03, 0x00, 0x00] (fun s => s.RIP = 0x30008585) (movR32Imm32Effect 0x30008585 5 2 0x3c0)
      [] [] [.reg 2, .rip] :=
    (movR32Imm32Effect_footprint 0x30008585 5 2 0x3c0).toInstrSpec (mov_r32_imm32_effect_step 0x30008585 0xba (by decide) 0x3c0) pre_rip
  have f4 : InstrSpec 0x3000858a [0xFF, 0x15, 0x78, 0x8C, 0xff, 0x00] (GoesTo (CallMemPre 0x3000858a (.rip 0xff8c78)) (callEffect (callMemPtr 0x3000858a (.rip 0xff8c78)) (0x3000858a + BitVec.ofNat 64 (callMemLen (.rip 0xff8c78)))) 0x30003f00) (callEffect (callMemPtr 0x3000858a (.rip 0xff8c78)) (0x3000858a + BitVec.ofNat 64 (callMemLen (.rip 0xff8c78))))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callMemEffect_footprint 0x3000858a (.rip 0xff8c78)).toInstrSpec (call_m64_effect_step 0x3000858a (.rip 0xff8c78) (by decide) (by decide) (by decide)) (CallMemPre.of_addr rfl (by aes_lift_reads))).goesTo 0x30003f00
  refine Rest.ofInside (n := 53) (RestInside.exec (n := 53) (ρ' := [(0, 0), (3, 3), (4, 4), (5, 5), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008575) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 54) (RestInside.out (n := 54) f1 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 55) (ρ' := [(0, 0), (3, 3), (4, 4), (5, 5), (7, 54), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000857d) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 56) (RestInside.out (n := 56) f2 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 57) (ρ' := [(0, 0), (3, 3), (4, 4), (5, 5), (6, 56), (7, 54), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008585) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 58) (RestInside.out (n := 58) f3 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 59) (ρ' := [(0, 0), (2, 58), (3, 3), (4, 4), (5, 5), (6, 56), (7, 54), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000858a) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 60) (RestInside.out (n := 60) f4 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 61) (ρ' := [(0, 0), (2, 58), (3, 3), (4, 60), (5, 5), (6, 56), (7, 54), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30003f00) f4 (fun _ h => h.2) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 62) (by decide) (by decide) rfl rfl

theorem block_l10856d [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l10856d :=
  Rest.liftedBlock (rest_l10856d code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l10856d x hx)

theorem rest_l108590 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30008590 bytes_l108590) (entryMap (live .l108590))
      14 0x30008590 bytes_l108590 b_l108590 := by
  have f0 : InstrSpec 0x30008590 [0x4C, 0x8B, 0x0B] (LoadPre 0x30008590 (fun s => AddrMode.addr (.base 3 .none) s (0x30008590 + BitVec.ofNat 64 3)) 8) (movR64M64Effect 0x30008590 9 (.base 3 .none))
      [.gpr 3] [] [.reg 9, .rip] :=
    (movR64M64Effect_footprint 0x30008590 9 (.base 3 .none)).toInstrSpec (mov_r64_m64_effect_step 0x30008590 0x4c (by decide) 1 (.base 3 .none) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x30008593 [0x48, 0x8B, 0x43, 0x08] (LoadPre 0x30008593 (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s (0x30008593 + BitVec.ofNat 64 4)) 8) (movR64M64Effect 0x30008593 0 (.base 3 (.d8 0x8)))
      [.gpr 3] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30008593 0 (.base 3 (.d8 0x8))).toInstrSpec (mov_r64_m64_effect_step 0x30008593 0x48 (by decide) 0 (.base 3 (.d8 0x8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f2 : InstrSpec 0x30008597 [0x48, 0x89, 0x84, 0x24, 0xF0, 0x00, 0x00, 0x00] (StorePre 0x30008597 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xf0)) s (0x30008597 + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x30008597 0 (.sib 4 none 0 (.d32 0xf0)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30008597 0 (.sib 4 none 0 (.d32 0xf0))).toInstrSpec (mov_m64_r64_effect_step 0x30008597 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0xf0)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f3 : InstrSpec 0x3000859f [0x48, 0x8B, 0x53, 0x10] (LoadPre 0x3000859f (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s (0x3000859f + BitVec.ofNat 64 4)) 8) (movR64M64Effect 0x3000859f 2 (.base 3 (.d8 0x10)))
      [.gpr 3] [] [.reg 2, .rip] :=
    (movR64M64Effect_footprint 0x3000859f 2 (.base 3 (.d8 0x10))).toInstrSpec (mov_r64_m64_effect_step 0x3000859f 0x48 (by decide) 2 (.base 3 (.d8 0x10)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f4 : InstrSpec 0x300085a3 [0x48, 0x8B, 0x43, 0x18] (LoadPre 0x300085a3 (fun s => AddrMode.addr (.base 3 (.d8 0x18)) s (0x300085a3 + BitVec.ofNat 64 4)) 8) (movR64M64Effect 0x300085a3 0 (.base 3 (.d8 0x18)))
      [.gpr 3] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x300085a3 0 (.base 3 (.d8 0x18))).toInstrSpec (mov_r64_m64_effect_step 0x300085a3 0x48 (by decide) 0 (.base 3 (.d8 0x18)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x300085a7 [0x48, 0x89, 0xC1] (fun s => s.RIP = 0x300085a7) (movR64R64Effect 0x300085a7 1 0)
      [.gpr 0] [] [.reg 1, .rip] :=
    (movR64R64Effect_footprint 0x300085a7 1 0).toInstrSpec (mov_r64_r64_effect_step 0x300085a7 0x48 0xc1 (by decide) (by decide)) pre_rip
  have f6 : InstrSpec 0x300085aa [0x48, 0xC1, 0xE9, 0x02] (fun s => s.RIP = 0x300085aa) (shrR64Effect 0x300085aa 4 1 2)
      [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 1, .flags, .rip] :=
    (shrR64Effect_footprint 0x300085aa 4 1 2).toInstrSpec (shr_r64_imm8_effect_step 0x300085aa 0x48 0xe9 0x2 (by decide) (by decide) (by decide)) pre_rip
  have f7 : InstrSpec 0x300085ae [0x48, 0x89, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00] (StorePre 0x300085ae 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x140)) s (0x300085ae + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x300085ae 0 (.sib 4 none 0 (.d32 0x140)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300085ae 0 (.sib 4 none 0 (.d32 0x140))).toInstrSpec (mov_m64_r64_effect_step 0x300085ae 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f8 : InstrSpec 0x300085b6 [0x83, 0xE0, 0x03] (fun s => s.RIP = 0x300085b6) (andR32Imm8Effect 0x300085b6 3 0 0x3)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    (andR32Imm8Effect_footprint 0x300085b6 3 0 0x3).toInstrSpec (and_r32_imm8_effect_step 0x300085b6 0xe0 0x3 (by decide) (by decide)) pre_rip
  have f9 : InstrSpec 0x300085b9 [0x48, 0x89, 0x84, 0x24, 0xE8, 0x00, 0x00, 0x00] (StorePre 0x300085b9 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe8)) s (0x300085b9 + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x300085b9 0 (.sib 4 none 0 (.d32 0xe8)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300085b9 0 (.sib 4 none 0 (.d32 0xe8))).toInstrSpec (mov_m64_r64_effect_step 0x300085b9 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0xe8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f10 : InstrSpec 0x300085c1 [0x48, 0x89, 0x8C, 0x24, 0x48, 0x01, 0x00, 0x00] (StorePre 0x300085c1 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x148)) s (0x300085c1 + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x300085c1 1 (.sib 4 none 0 (.d32 0x148)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300085c1 1 (.sib 4 none 0 (.d32 0x148))).toInstrSpec (mov_m64_r64_effect_step 0x300085c1 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0x148)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f11 : InstrSpec 0x300085c9 [0x48, 0x85, 0xC9] (fun s => s.RIP = 0x300085c9) (testR64R64Effect 0x300085c9 1 1)
      [.gpr 1, .gpr 1] [] [.flags, .rip] :=
    (testR64R64Effect_footprint 0x300085c9 1 1).toInstrSpec (test_r64_r64_effect_step 0x300085c9 0x48 0xc9 (by decide) (by decide)) pre_rip
  have f12 : InstrSpec 0x300085cc [0x4C, 0x89, 0x8C, 0x24, 0xF8, 0x00, 0x00, 0x00] (StorePre 0x300085cc 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xf8)) s (0x300085cc + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x300085cc 9 (.sib 4 none 0 (.d32 0xf8)))
      [.gpr 9, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300085cc 9 (.sib 4 none 0 (.d32 0xf8))).toInstrSpec (mov_m64_r64_effect_step 0x300085cc 0x4c (by decide) 1 (.sib 4 none 0 (.d32 0xf8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008593) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008597) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.exec (n := 57) (ρ' := [(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000859f) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 58) (RestInside.out (n := 58) f3 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 59) (ρ' := [(0, 55), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300085a3) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 60) (RestInside.out (n := 60) f4 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 61) (ρ' := [(0, 60), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300085a7) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 62) (RestInside.out (n := 62) f5 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 63) (ρ' := [(0, 60), (1, 62), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300085aa) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 64) (RestInside.out (n := 64) f6 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 65) (ρ' := [(0, 60), (1, 64), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300085ae) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 66) (RestInside.exec (n := 66) (ρ' := [(0, 60), (1, 64), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300085b6) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f8 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 68) (ρ' := [(0, 67), (1, 64), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300085b9) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 69) (RestInside.exec (n := 69) (ρ' := [(0, 67), (1, 64), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300085c1) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 70) (RestInside.exec (n := 70) (ρ' := [(0, 67), (1, 64), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300085c9) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f11 (.flag .ZF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 67), (1, 64), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300085cc) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.exec (n := 73) (ρ' := [(0, 67), (1, 64), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300085d4) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact Rest.jcc (n := 74) (jcc_rel32_effect_step 0x300085d4 4 0xf2f) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem block_l108590 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l108590 :=
  Rest.liftedBlock (rest_l108590 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l108590 x hx)

theorem rest_l1085da [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x300085da bytes_l1085da) (entryMap (live .l1085da))
      3 0x300085da bytes_l1085da b_l1085da := by
  have f0 : InstrSpec 0x300085da [0x48, 0xC7, 0x84, 0x24, 0xE0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (StorePre 0x300085da 12 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe0)) s (0x300085da + BitVec.ofNat 64 12)) 8) (movM64Imm32Effect 0x300085da (.sib 4 none 0 (.d32 0xe0)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x300085da (.sib 4 none 0 (.d32 0xe0)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x300085da 0x48 (by decide) (.sib 4 none 0 (.d32 0xe0)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f1 : InstrSpec 0x300085e6 [0x48, 0x89, 0x94, 0x24, 0xD8, 0x00, 0x00, 0x00] (StorePre 0x300085e6 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd8)) s (0x300085e6 + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x300085e6 2 (.sib 4 none 0 (.d32 0xd8)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300085e6 2 (.sib 4 none 0 (.d32 0xd8))).toInstrSpec (mov_m64_r64_effect_step 0x300085e6 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0xd8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 53) (RestInside.exec (n := 53) (ρ' := [(2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300085e6) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 54) (RestInside.exec (n := 54) (ρ' := [(2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300085ee) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact Rest.jmp (n := 55) (jmp_rel32_effect_step 0x300085ee 0x8a5 (by decide)) (List.cons_ne_nil _ _) (by decide) rfl

theorem block_l1085da [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l1085da :=
  Rest.liftedBlock (rest_l1085da code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l1085da x hx)

theorem rest_l108600_3 [Bindings] (code : CodeMap) :
    Rest (n := 166) code lifted (codeRange 0x30008600 bytes_l108600) [(0, 0), (1, 1), (2, 164), (3, 74), (4, 4), (5, 56), (6, 151), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]
      20 0x300086df bytes_l108600_3 b_l108600_3 := by
  have f60 : InstrSpec 0x300086df [0x48, 0x31, 0xCA] (fun s => s.RIP = 0x300086df) (xorR64R64Effect 0x300086df 2 1)
      [.gpr 2, .gpr 1] [] [.reg 2, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300086df 2 1).toInstrSpec (xor_r64_r64_effect_step 0x300086df 0x48 0xca (by decide) (by decide)) pre_rip
  have f61 : InstrSpec 0x300086e2 [0x4C, 0x21, 0xF2] (fun s => s.RIP = 0x300086e2) (andR64R64Effect 0x300086e2 2 14)
      [.gpr 2, .gpr 14] [] [.reg 2, .flags, .rip] :=
    (andR64R64Effect_footprint 0x300086e2 2 14).toInstrSpec (and_r64_r64_effect_step 0x300086e2 0x4c 0xf2 (by decide) (by decide)) pre_rip
  have f62 : InstrSpec 0x300086e5 [0x48, 0x89, 0xD6] (fun s => s.RIP = 0x300086e5) (movR64R64Effect 0x300086e5 6 2)
      [.gpr 2] [] [.reg 6, .rip] :=
    (movR64R64Effect_footprint 0x300086e5 6 2).toInstrSpec (mov_r64_r64_effect_step 0x300086e5 0x48 0xd6 (by decide) (by decide)) pre_rip
  have f63 : InstrSpec 0x300086e8 [0x48, 0xC1, 0xE6, 0x08] (fun s => s.RIP = 0x300086e8) (shlR64Effect 0x300086e8 4 6 8)
      [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 6, .flags, .rip] :=
    (shlR64Effect_footprint 0x300086e8 4 6 8).toInstrSpec (shl_r64_imm8_effect_step 0x300086e8 0x48 0xe6 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f64 : InstrSpec 0x300086ec [0x48, 0x01, 0xD6] (fun s => s.RIP = 0x300086ec) (addR64R64Effect 0x300086ec 6 2)
      [.gpr 6, .gpr 2] [] [.reg 6, .flags, .rip] :=
    (addR64R64Effect_footprint 0x300086ec 6 2).toInstrSpec (add_r64_r64_effect_step 0x300086ec 0x48 0xd6 (by decide) (by decide)) pre_rip
  have f65 : InstrSpec 0x300086ef [0x48, 0x31, 0xCE] (fun s => s.RIP = 0x300086ef) (xorR64R64Effect 0x300086ef 6 1)
      [.gpr 6, .gpr 1] [] [.reg 6, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300086ef 6 1).toInstrSpec (xor_r64_r64_effect_step 0x300086ef 0x48 0xce (by decide) (by decide)) pre_rip
  have f66 : InstrSpec 0x300086f2 [0x48, 0x89, 0x74, 0x24, 0x38] (StorePre 0x300086f2 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x300086f2 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x300086f2 6 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300086f2 6 (.sib 4 none 0 (.d8 0x38))).toInstrSpec (mov_m64_r64_effect_step 0x300086f2 0x48 (by decide) 6 (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f67 : InstrSpec 0x300086f7 [0x48, 0x89, 0xC1] (fun s => s.RIP = 0x300086f7) (movR64R64Effect 0x300086f7 1 0)
      [.gpr 0] [] [.reg 1, .rip] :=
    (movR64R64Effect_footprint 0x300086f7 1 0).toInstrSpec (mov_r64_r64_effect_step 0x300086f7 0x48 0xc1 (by decide) (by decide)) pre_rip
  have f68 : InstrSpec 0x300086fa [0x48, 0xC1, 0xE9, 0x08] (fun s => s.RIP = 0x300086fa) (shrR64Effect 0x300086fa 4 1 8)
      [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 1, .flags, .rip] :=
    (shrR64Effect_footprint 0x300086fa 4 1 8).toInstrSpec (shr_r64_imm8_effect_step 0x300086fa 0x48 0xe9 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f69 : InstrSpec 0x300086fe [0x48, 0x31, 0xC1] (fun s => s.RIP = 0x300086fe) (xorR64R64Effect 0x300086fe 1 0)
      [.gpr 1, .gpr 0] [] [.reg 1, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300086fe 1 0).toInstrSpec (xor_r64_r64_effect_step 0x300086fe 0x48 0xc1 (by decide) (by decide)) pre_rip
  have f70 : InstrSpec 0x30008701 [0x4C, 0x21, 0xF1] (fun s => s.RIP = 0x30008701) (andR64R64Effect 0x30008701 1 14)
      [.gpr 1, .gpr 14] [] [.reg 1, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30008701 1 14).toInstrSpec (and_r64_r64_effect_step 0x30008701 0x4c 0xf1 (by decide) (by decide)) pre_rip
  have f71 : InstrSpec 0x30008704 [0x48, 0x89, 0xCA] (fun s => s.RIP = 0x30008704) (movR64R64Effect 0x30008704 2 1)
      [.gpr 1] [] [.reg 2, .rip] :=
    (movR64R64Effect_footprint 0x30008704 2 1).toInstrSpec (mov_r64_r64_effect_step 0x30008704 0x48 0xca (by decide) (by decide)) pre_rip
  have f72 : InstrSpec 0x30008707 [0x48, 0xC1, 0xE2, 0x08] (fun s => s.RIP = 0x30008707) (shlR64Effect 0x30008707 4 2 8)
      [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    (shlR64Effect_footprint 0x30008707 4 2 8).toInstrSpec (shl_r64_imm8_effect_step 0x30008707 0x48 0xe2 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f73 : InstrSpec 0x3000870b [0x48, 0x01, 0xCA] (fun s => s.RIP = 0x3000870b) (addR64R64Effect 0x3000870b 2 1)
      [.gpr 2, .gpr 1] [] [.reg 2, .flags, .rip] :=
    (addR64R64Effect_footprint 0x3000870b 2 1).toInstrSpec (add_r64_r64_effect_step 0x3000870b 0x48 0xca (by decide) (by decide)) pre_rip
  have f74 : InstrSpec 0x3000870e [0x48, 0x31, 0xC2] (fun s => s.RIP = 0x3000870e) (xorR64R64Effect 0x3000870e 2 0)
      [.gpr 2, .gpr 0] [] [.reg 2, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x3000870e 2 0).toInstrSpec (xor_r64_r64_effect_step 0x3000870e 0x48 0xc2 (by decide) (by decide)) pre_rip
  have f75 : InstrSpec 0x30008711 [0x48, 0x89, 0x54, 0x24, 0x40] (StorePre 0x30008711 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x30008711 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30008711 2 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30008711 2 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (mov_m64_r64_effect_step 0x30008711 0x48 (by decide) 2 (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f76 : InstrSpec 0x30008716 [0xBE, 0x08, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30008716) (movR32Imm32Effect 0x30008716 5 6 0x8)
      [] [] [.reg 6, .rip] :=
    (movR32Imm32Effect_footprint 0x30008716 5 6 0x8).toInstrSpec (mov_r32_imm32_effect_step 0x30008716 0xbe (by decide) 0x8) pre_rip
  have f77 : InstrSpec 0x3000871b [0x48, 0x8D, 0x5C, 0x24, 0x08] (fun s => s.RIP = 0x3000871b) (leaR64Effect 0x3000871b 3 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (leaR64Effect_footprint 0x3000871b 3 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (lea_r64_effect_step 0x3000871b 0x48 (by decide) 3 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) pre_rip
  have f78 : InstrSpec 0x30008720 [0x48, 0x89, 0xDF] (fun s => s.RIP = 0x30008720) (movR64R64Effect 0x30008720 7 3)
      [.gpr 3] [] [.reg 7, .rip] :=
    (movR64R64Effect_footprint 0x30008720 7 3).toInstrSpec (mov_r64_r64_effect_step 0x30008720 0x48 0xdf (by decide) (by decide)) pre_rip
  have f79 : InstrSpec 0x30008723 [0xE8, 0x68, 0x87, 0xFF, 0xFF] (PushPre 0x30008723 5) (callEffect (fun _ => 0x30000e90) 0x30008728)
      [.gpr 4] [] [.reg 4, .rip] :=
    (callEffect_footprint 0x30008723 0x30000e90 0x30008728).toInstrSpec (call_rel32_effect_step 0x30008723 0xffff8768 (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 166) (RestInside.out (n := 166) f60 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 167) (ρ' := [(0, 0), (1, 1), (2, 166), (3, 74), (4, 4), (5, 56), (6, 151), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086e2) f60 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 168) (RestInside.out (n := 168) f61 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 169) (ρ' := [(0, 0), (1, 1), (2, 168), (3, 74), (4, 4), (5, 56), (6, 151), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086e5) f61 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 170) (RestInside.out (n := 170) f62 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 171) (ρ' := [(0, 0), (1, 1), (2, 168), (3, 74), (4, 4), (5, 56), (6, 170), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086e8) f62 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 172) (RestInside.out (n := 172) f63 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 173) (ρ' := [(0, 0), (1, 1), (2, 168), (3, 74), (4, 4), (5, 56), (6, 172), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086ec) f63 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 174) (RestInside.out (n := 174) f64 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 175) (ρ' := [(0, 0), (1, 1), (2, 168), (3, 74), (4, 4), (5, 56), (6, 174), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086ef) f64 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 176) (RestInside.out (n := 176) f65 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 177) (ρ' := [(0, 0), (1, 1), (2, 168), (3, 74), (4, 4), (5, 56), (6, 176), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086f2) f65 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 178) (RestInside.exec (n := 178) (ρ' := [(0, 0), (1, 1), (2, 168), (3, 74), (4, 4), (5, 56), (6, 176), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086f7) f66 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 179) (RestInside.out (n := 179) f67 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 180) (ρ' := [(0, 0), (1, 179), (2, 168), (3, 74), (4, 4), (5, 56), (6, 176), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086fa) f67 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 181) (RestInside.out (n := 181) f68 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 182) (ρ' := [(0, 0), (1, 181), (2, 168), (3, 74), (4, 4), (5, 56), (6, 176), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086fe) f68 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 183) (RestInside.out (n := 183) f69 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 184) (ρ' := [(0, 0), (1, 183), (2, 168), (3, 74), (4, 4), (5, 56), (6, 176), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008701) f69 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 185) (RestInside.out (n := 185) f70 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 186) (ρ' := [(0, 0), (1, 185), (2, 168), (3, 74), (4, 4), (5, 56), (6, 176), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008704) f70 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 187) (RestInside.out (n := 187) f71 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 188) (ρ' := [(0, 0), (1, 185), (2, 187), (3, 74), (4, 4), (5, 56), (6, 176), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008707) f71 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 189) (RestInside.out (n := 189) f72 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 190) (ρ' := [(0, 0), (1, 185), (2, 189), (3, 74), (4, 4), (5, 56), (6, 176), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000870b) f72 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 191) (RestInside.out (n := 191) f73 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 192) (ρ' := [(0, 0), (1, 185), (2, 191), (3, 74), (4, 4), (5, 56), (6, 176), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000870e) f73 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 193) (RestInside.out (n := 193) f74 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 194) (ρ' := [(0, 0), (1, 185), (2, 193), (3, 74), (4, 4), (5, 56), (6, 176), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008711) f74 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 195) (RestInside.exec (n := 195) (ρ' := [(0, 0), (1, 185), (2, 193), (3, 74), (4, 4), (5, 56), (6, 176), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008716) f75 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 196) (RestInside.out (n := 196) f76 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 197) (ρ' := [(0, 0), (1, 185), (2, 193), (3, 74), (4, 4), (5, 56), (6, 196), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000871b) f76 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 198) (RestInside.out (n := 198) f77 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 199) (ρ' := [(0, 0), (1, 185), (2, 193), (3, 198), (4, 4), (5, 56), (6, 196), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008720) f77 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 200) (RestInside.out (n := 200) f78 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 201) (ρ' := [(0, 0), (1, 185), (2, 193), (3, 198), (4, 4), (5, 56), (6, 196), (7, 200), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008723) f78 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 202) (RestInside.out (n := 202) f79 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 203) (ρ' := [(0, 0), (1, 185), (2, 193), (3, 198), (4, 202), (5, 56), (6, 196), (7, 200), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30000e90) f79 (fun _ _ => rfl) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 204) (by decide) (by decide) rfl rfl

theorem rest_l108600_2 [Bindings] (code : CodeMap) :
    Rest (n := 128) code lifted (codeRange 0x30008600 bytes_l108600) [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 117), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]
      40 0x3000869a bytes_l108600_2 b_l108600_2 := by
  have f40 : InstrSpec 0x3000869a [0x48, 0x89, 0xF7] (fun s => s.RIP = 0x3000869a) (movR64R64Effect 0x3000869a 7 6)
      [.gpr 6] [] [.reg 7, .rip] :=
    (movR64R64Effect_footprint 0x3000869a 7 6).toInstrSpec (mov_r64_r64_effect_step 0x3000869a 0x48 0xf7 (by decide) (by decide)) pre_rip
  have f41 : InstrSpec 0x3000869d [0x48, 0xC1, 0xEF, 0x08] (fun s => s.RIP = 0x3000869d) (shrR64Effect 0x3000869d 4 7 8)
      [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 7, .flags, .rip] :=
    (shrR64Effect_footprint 0x3000869d 4 7 8).toInstrSpec (shr_r64_imm8_effect_step 0x3000869d 0x48 0xef 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f42 : InstrSpec 0x300086a1 [0x48, 0x31, 0xF7] (fun s => s.RIP = 0x300086a1) (xorR64R64Effect 0x300086a1 7 6)
      [.gpr 7, .gpr 6] [] [.reg 7, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300086a1 7 6).toInstrSpec (xor_r64_r64_effect_step 0x300086a1 0x48 0xf7 (by decide) (by decide)) pre_rip
  have f43 : InstrSpec 0x300086a4 [0x4C, 0x21, 0xF7] (fun s => s.RIP = 0x300086a4) (andR64R64Effect 0x300086a4 7 14)
      [.gpr 7, .gpr 14] [] [.reg 7, .flags, .rip] :=
    (andR64R64Effect_footprint 0x300086a4 7 14).toInstrSpec (and_r64_r64_effect_step 0x300086a4 0x4c 0xf7 (by decide) (by decide)) pre_rip
  have f44 : InstrSpec 0x300086a7 [0x49, 0x89, 0xF8] (fun s => s.RIP = 0x300086a7) (movR64R64Effect 0x300086a7 8 7)
      [.gpr 7] [] [.reg 8, .rip] :=
    (movR64R64Effect_footprint 0x300086a7 8 7).toInstrSpec (mov_r64_r64_effect_step 0x300086a7 0x49 0xf8 (by decide) (by decide)) pre_rip
  have f45 : InstrSpec 0x300086aa [0x49, 0xC1, 0xE0, 0x08] (fun s => s.RIP = 0x300086aa) (shlR64Effect 0x300086aa 4 8 8)
      [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 8, .flags, .rip] :=
    (shlR64Effect_footprint 0x300086aa 4 8 8).toInstrSpec (shl_r64_imm8_effect_step 0x300086aa 0x49 0xe0 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f46 : InstrSpec 0x300086ae [0x49, 0x01, 0xF8] (fun s => s.RIP = 0x300086ae) (addR64R64Effect 0x300086ae 8 7)
      [.gpr 8, .gpr 7] [] [.reg 8, .flags, .rip] :=
    (addR64R64Effect_footprint 0x300086ae 8 7).toInstrSpec (add_r64_r64_effect_step 0x300086ae 0x49 0xf8 (by decide) (by decide)) pre_rip
  have f47 : InstrSpec 0x300086b1 [0x49, 0x31, 0xF0] (fun s => s.RIP = 0x300086b1) (xorR64R64Effect 0x300086b1 8 6)
      [.gpr 8, .gpr 6] [] [.reg 8, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300086b1 8 6).toInstrSpec (xor_r64_r64_effect_step 0x300086b1 0x49 0xf0 (by decide) (by decide)) pre_rip
  have f48 : InstrSpec 0x300086b4 [0x4C, 0x89, 0x44, 0x24, 0x28] (StorePre 0x300086b4 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x300086b4 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x300086b4 8 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 8, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300086b4 8 (.sib 4 none 0 (.d8 0x28))).toInstrSpec (mov_m64_r64_effect_step 0x300086b4 0x4c (by decide) 0 (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f49 : InstrSpec 0x300086b9 [0x48, 0x89, 0xD6] (fun s => s.RIP = 0x300086b9) (movR64R64Effect 0x300086b9 6 2)
      [.gpr 2] [] [.reg 6, .rip] :=
    (movR64R64Effect_footprint 0x300086b9 6 2).toInstrSpec (mov_r64_r64_effect_step 0x300086b9 0x48 0xd6 (by decide) (by decide)) pre_rip
  have f50 : InstrSpec 0x300086bc [0x48, 0xC1, 0xEE, 0x08] (fun s => s.RIP = 0x300086bc) (shrR64Effect 0x300086bc 4 6 8)
      [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 6, .flags, .rip] :=
    (shrR64Effect_footprint 0x300086bc 4 6 8).toInstrSpec (shr_r64_imm8_effect_step 0x300086bc 0x48 0xee 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f51 : InstrSpec 0x300086c0 [0x48, 0x31, 0xD6] (fun s => s.RIP = 0x300086c0) (xorR64R64Effect 0x300086c0 6 2)
      [.gpr 6, .gpr 2] [] [.reg 6, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300086c0 6 2).toInstrSpec (xor_r64_r64_effect_step 0x300086c0 0x48 0xd6 (by decide) (by decide)) pre_rip
  have f52 : InstrSpec 0x300086c3 [0x4C, 0x21, 0xF6] (fun s => s.RIP = 0x300086c3) (andR64R64Effect 0x300086c3 6 14)
      [.gpr 6, .gpr 14] [] [.reg 6, .flags, .rip] :=
    (andR64R64Effect_footprint 0x300086c3 6 14).toInstrSpec (and_r64_r64_effect_step 0x300086c3 0x4c 0xf6 (by decide) (by decide)) pre_rip
  have f53 : InstrSpec 0x300086c6 [0x48, 0x89, 0xF7] (fun s => s.RIP = 0x300086c6) (movR64R64Effect 0x300086c6 7 6)
      [.gpr 6] [] [.reg 7, .rip] :=
    (movR64R64Effect_footprint 0x300086c6 7 6).toInstrSpec (mov_r64_r64_effect_step 0x300086c6 0x48 0xf7 (by decide) (by decide)) pre_rip
  have f54 : InstrSpec 0x300086c9 [0x48, 0xC1, 0xE7, 0x08] (fun s => s.RIP = 0x300086c9) (shlR64Effect 0x300086c9 4 7 8)
      [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 7, .flags, .rip] :=
    (shlR64Effect_footprint 0x300086c9 4 7 8).toInstrSpec (shl_r64_imm8_effect_step 0x300086c9 0x48 0xe7 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f55 : InstrSpec 0x300086cd [0x48, 0x01, 0xF7] (fun s => s.RIP = 0x300086cd) (addR64R64Effect 0x300086cd 7 6)
      [.gpr 7, .gpr 6] [] [.reg 7, .flags, .rip] :=
    (addR64R64Effect_footprint 0x300086cd 7 6).toInstrSpec (add_r64_r64_effect_step 0x300086cd 0x48 0xf7 (by decide) (by decide)) pre_rip
  have f56 : InstrSpec 0x300086d0 [0x48, 0x31, 0xD7] (fun s => s.RIP = 0x300086d0) (xorR64R64Effect 0x300086d0 7 2)
      [.gpr 7, .gpr 2] [] [.reg 7, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300086d0 7 2).toInstrSpec (xor_r64_r64_effect_step 0x300086d0 0x48 0xd7 (by decide) (by decide)) pre_rip
  have f57 : InstrSpec 0x300086d3 [0x48, 0x89, 0x7C, 0x24, 0x30] (StorePre 0x300086d3 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x300086d3 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x300086d3 7 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 7, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300086d3 7 (.sib 4 none 0 (.d8 0x30))).toInstrSpec (mov_m64_r64_effect_step 0x300086d3 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f58 : InstrSpec 0x300086d8 [0x48, 0x89, 0xCA] (fun s => s.RIP = 0x300086d8) (movR64R64Effect 0x300086d8 2 1)
      [.gpr 1] [] [.reg 2, .rip] :=
    (movR64R64Effect_footprint 0x300086d8 2 1).toInstrSpec (mov_r64_r64_effect_step 0x300086d8 0x48 0xca (by decide) (by decide)) pre_rip
  have f59 : InstrSpec 0x300086db [0x48, 0xC1, 0xEA, 0x08] (fun s => s.RIP = 0x300086db) (shrR64Effect 0x300086db 4 2 8)
      [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    (shrR64Effect_footprint 0x300086db 4 2 8).toInstrSpec (shr_r64_imm8_effect_step 0x300086db 0x48 0xea 0x8 (by decide) (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 128) (RestInside.out (n := 128) f40 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 129) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 128), (8, 117), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000869d) f40 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 130) (RestInside.out (n := 130) f41 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 131) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 130), (8, 117), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086a1) f41 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 132) (RestInside.out (n := 132) f42 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 133) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 132), (8, 117), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086a4) f42 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 134) (RestInside.out (n := 134) f43 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 135) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 134), (8, 117), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086a7) f43 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 136) (RestInside.out (n := 136) f44 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 137) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 134), (8, 136), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086aa) f44 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 138) (RestInside.out (n := 138) f45 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 139) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 134), (8, 138), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086ae) f45 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 140) (RestInside.out (n := 140) f46 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 141) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 134), (8, 140), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086b1) f46 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 142) (RestInside.out (n := 142) f47 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 143) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 134), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086b4) f47 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 144) (RestInside.exec (n := 144) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 134), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086b9) f48 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 145) (RestInside.out (n := 145) f49 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 146) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 145), (7, 134), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086bc) f49 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 147) (RestInside.out (n := 147) f50 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 148) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 147), (7, 134), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086c0) f50 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 149) (RestInside.out (n := 149) f51 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 150) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 149), (7, 134), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086c3) f51 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 151) (RestInside.out (n := 151) f52 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 152) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 151), (7, 134), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086c6) f52 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 153) (RestInside.out (n := 153) f53 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 154) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 151), (7, 153), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086c9) f53 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 155) (RestInside.out (n := 155) f54 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 156) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 151), (7, 155), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086cd) f54 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 157) (RestInside.out (n := 157) f55 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 158) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 151), (7, 157), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086d0) f55 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 159) (RestInside.out (n := 159) f56 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 160) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 151), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086d3) f56 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 161) (RestInside.exec (n := 161) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 151), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086d8) f57 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 162) (RestInside.out (n := 162) f58 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 163) (ρ' := [(0, 0), (1, 1), (2, 162), (3, 74), (4, 4), (5, 56), (6, 151), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086db) f58 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 164) (RestInside.out (n := 164) f59 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 165) (ρ' := [(0, 0), (1, 1), (2, 164), (3, 74), (4, 4), (5, 56), (6, 151), (7, 159), (8, 142), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300086df) f59 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l108600_3 code

theorem rest_l108600_1 [Bindings] (code : CodeMap) :
    Rest (n := 91) code lifted (codeRange 0x30008600 bytes_l108600) [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 83), (11, 89), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]
      60 0x30008654 bytes_l108600_1 b_l108600_1 := by
  have f20 : InstrSpec 0x30008654 [0x4D, 0x31, 0xCB] (fun s => s.RIP = 0x30008654) (xorR64R64Effect 0x30008654 11 9)
      [.gpr 11, .gpr 9] [] [.reg 11, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30008654 11 9).toInstrSpec (xor_r64_r64_effect_step 0x30008654 0x4d 0xcb (by decide) (by decide)) pre_rip
  have f21 : InstrSpec 0x30008657 [0x4C, 0x89, 0x5C, 0x24, 0x10] (StorePre 0x30008657 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x30008657 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30008657 11 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 11, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30008657 11 (.sib 4 none 0 (.d8 0x10))).toInstrSpec (mov_m64_r64_effect_step 0x30008657 0x4c (by decide) 3 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f22 : InstrSpec 0x3000865c [0x4D, 0x89, 0xC1] (fun s => s.RIP = 0x3000865c) (movR64R64Effect 0x3000865c 9 8)
      [.gpr 8] [] [.reg 9, .rip] :=
    (movR64R64Effect_footprint 0x3000865c 9 8).toInstrSpec (mov_r64_r64_effect_step 0x3000865c 0x4d 0xc1 (by decide) (by decide)) pre_rip
  have f23 : InstrSpec 0x3000865f [0x49, 0xC1, 0xE9, 0x08] (fun s => s.RIP = 0x3000865f) (shrR64Effect 0x3000865f 4 9 8)
      [.gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 9, .flags, .rip] :=
    (shrR64Effect_footprint 0x3000865f 4 9 8).toInstrSpec (shr_r64_imm8_effect_step 0x3000865f 0x49 0xe9 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f24 : InstrSpec 0x30008663 [0x4D, 0x31, 0xC1] (fun s => s.RIP = 0x30008663) (xorR64R64Effect 0x30008663 9 8)
      [.gpr 9, .gpr 8] [] [.reg 9, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30008663 9 8).toInstrSpec (xor_r64_r64_effect_step 0x30008663 0x4d 0xc1 (by decide) (by decide)) pre_rip
  have f25 : InstrSpec 0x30008666 [0x4D, 0x21, 0xF1] (fun s => s.RIP = 0x30008666) (andR64R64Effect 0x30008666 9 14)
      [.gpr 9, .gpr 14] [] [.reg 9, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30008666 9 14).toInstrSpec (and_r64_r64_effect_step 0x30008666 0x4d 0xf1 (by decide) (by decide)) pre_rip
  have f26 : InstrSpec 0x30008669 [0x4D, 0x89, 0xCA] (fun s => s.RIP = 0x30008669) (movR64R64Effect 0x30008669 10 9)
      [.gpr 9] [] [.reg 10, .rip] :=
    (movR64R64Effect_footprint 0x30008669 10 9).toInstrSpec (mov_r64_r64_effect_step 0x30008669 0x4d 0xca (by decide) (by decide)) pre_rip
  have f27 : InstrSpec 0x3000866c [0x49, 0xC1, 0xE2, 0x08] (fun s => s.RIP = 0x3000866c) (shlR64Effect 0x3000866c 4 10 8)
      [.gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    (shlR64Effect_footprint 0x3000866c 4 10 8).toInstrSpec (shl_r64_imm8_effect_step 0x3000866c 0x49 0xe2 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f28 : InstrSpec 0x30008670 [0x4D, 0x01, 0xCA] (fun s => s.RIP = 0x30008670) (addR64R64Effect 0x30008670 10 9)
      [.gpr 10, .gpr 9] [] [.reg 10, .flags, .rip] :=
    (addR64R64Effect_footprint 0x30008670 10 9).toInstrSpec (add_r64_r64_effect_step 0x30008670 0x4d 0xca (by decide) (by decide)) pre_rip
  have f29 : InstrSpec 0x30008673 [0x4D, 0x31, 0xC2] (fun s => s.RIP = 0x30008673) (xorR64R64Effect 0x30008673 10 8)
      [.gpr 10, .gpr 8] [] [.reg 10, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30008673 10 8).toInstrSpec (xor_r64_r64_effect_step 0x30008673 0x4d 0xc2 (by decide) (by decide)) pre_rip
  have f30 : InstrSpec 0x30008676 [0x4C, 0x89, 0x54, 0x24, 0x18] (StorePre 0x30008676 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x30008676 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30008676 10 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 10, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30008676 10 (.sib 4 none 0 (.d8 0x18))).toInstrSpec (mov_m64_r64_effect_step 0x30008676 0x4c (by decide) 2 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f31 : InstrSpec 0x3000867b [0x49, 0x89, 0xF8] (fun s => s.RIP = 0x3000867b) (movR64R64Effect 0x3000867b 8 7)
      [.gpr 7] [] [.reg 8, .rip] :=
    (movR64R64Effect_footprint 0x3000867b 8 7).toInstrSpec (mov_r64_r64_effect_step 0x3000867b 0x49 0xf8 (by decide) (by decide)) pre_rip
  have f32 : InstrSpec 0x3000867e [0x49, 0xC1, 0xE8, 0x08] (fun s => s.RIP = 0x3000867e) (shrR64Effect 0x3000867e 4 8 8)
      [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 8, .flags, .rip] :=
    (shrR64Effect_footprint 0x3000867e 4 8 8).toInstrSpec (shr_r64_imm8_effect_step 0x3000867e 0x49 0xe8 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f33 : InstrSpec 0x30008682 [0x49, 0x31, 0xF8] (fun s => s.RIP = 0x30008682) (xorR64R64Effect 0x30008682 8 7)
      [.gpr 8, .gpr 7] [] [.reg 8, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30008682 8 7).toInstrSpec (xor_r64_r64_effect_step 0x30008682 0x49 0xf8 (by decide) (by decide)) pre_rip
  have f34 : InstrSpec 0x30008685 [0x4D, 0x21, 0xF0] (fun s => s.RIP = 0x30008685) (andR64R64Effect 0x30008685 8 14)
      [.gpr 8, .gpr 14] [] [.reg 8, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30008685 8 14).toInstrSpec (and_r64_r64_effect_step 0x30008685 0x4d 0xf0 (by decide) (by decide)) pre_rip
  have f35 : InstrSpec 0x30008688 [0x4D, 0x89, 0xC1] (fun s => s.RIP = 0x30008688) (movR64R64Effect 0x30008688 9 8)
      [.gpr 8] [] [.reg 9, .rip] :=
    (movR64R64Effect_footprint 0x30008688 9 8).toInstrSpec (mov_r64_r64_effect_step 0x30008688 0x4d 0xc1 (by decide) (by decide)) pre_rip
  have f36 : InstrSpec 0x3000868b [0x49, 0xC1, 0xE1, 0x08] (fun s => s.RIP = 0x3000868b) (shlR64Effect 0x3000868b 4 9 8)
      [.gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 9, .flags, .rip] :=
    (shlR64Effect_footprint 0x3000868b 4 9 8).toInstrSpec (shl_r64_imm8_effect_step 0x3000868b 0x49 0xe1 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f37 : InstrSpec 0x3000868f [0x4D, 0x01, 0xC1] (fun s => s.RIP = 0x3000868f) (addR64R64Effect 0x3000868f 9 8)
      [.gpr 9, .gpr 8] [] [.reg 9, .flags, .rip] :=
    (addR64R64Effect_footprint 0x3000868f 9 8).toInstrSpec (add_r64_r64_effect_step 0x3000868f 0x4d 0xc1 (by decide) (by decide)) pre_rip
  have f38 : InstrSpec 0x30008692 [0x49, 0x31, 0xF9] (fun s => s.RIP = 0x30008692) (xorR64R64Effect 0x30008692 9 7)
      [.gpr 9, .gpr 7] [] [.reg 9, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30008692 9 7).toInstrSpec (xor_r64_r64_effect_step 0x30008692 0x49 0xf9 (by decide) (by decide)) pre_rip
  have f39 : InstrSpec 0x30008695 [0x4C, 0x89, 0x4C, 0x24, 0x20] (StorePre 0x30008695 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x30008695 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30008695 9 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 9, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30008695 9 (.sib 4 none 0 (.d8 0x20))).toInstrSpec (mov_m64_r64_effect_step 0x30008695 0x4c (by decide) 1 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 91) (RestInside.out (n := 91) f20 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 92) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 83), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008657) f20 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 93) (RestInside.exec (n := 93) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 83), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000865c) f21 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 94) (RestInside.out (n := 94) f22 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 95) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 94), (10, 83), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000865f) f22 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 96) (RestInside.out (n := 96) f23 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 97) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 96), (10, 83), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008663) f23 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 98) (RestInside.out (n := 98) f24 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 99) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 98), (10, 83), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008666) f24 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 100) (RestInside.out (n := 100) f25 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 101) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 100), (10, 83), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008669) f25 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 102) (RestInside.out (n := 102) f26 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 103) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 100), (10, 102), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000866c) f26 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 104) (RestInside.out (n := 104) f27 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 105) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 100), (10, 104), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008670) f27 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 106) (RestInside.out (n := 106) f28 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 107) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 100), (10, 106), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008673) f28 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 108) (RestInside.out (n := 108) f29 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 109) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 100), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008676) f29 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 110) (RestInside.exec (n := 110) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 100), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000867b) f30 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 111) (RestInside.out (n := 111) f31 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 112) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 111), (9, 100), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000867e) f31 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 113) (RestInside.out (n := 113) f32 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 114) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 113), (9, 100), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008682) f32 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 115) (RestInside.out (n := 115) f33 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 116) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 115), (9, 100), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008685) f33 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 117) (RestInside.out (n := 117) f34 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 118) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 117), (9, 100), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008688) f34 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 119) (RestInside.out (n := 119) f35 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 120) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 117), (9, 119), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000868b) f35 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 121) (RestInside.out (n := 121) f36 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 122) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 117), (9, 121), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000868f) f36 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 123) (RestInside.out (n := 123) f37 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 124) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 117), (9, 123), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008692) f37 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 125) (RestInside.out (n := 125) f38 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 126) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 117), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008695) f38 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 127) (RestInside.exec (n := 127) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 117), (9, 125), (10, 108), (11, 91), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000869a) f39 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l108600_2 code

theorem rest_l108600 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30008600 bytes_l108600) (entryMap (live .l108600))
      80 0x30008600 bytes_l108600 b_l108600 := by
  have f0 : InstrSpec 0x30008600 [0x48, 0x8B, 0xAC, 0x24, 0xE0, 0x00, 0x00, 0x00] (LoadPre 0x30008600 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe0)) s (0x30008600 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30008600 5 (.sib 4 none 0 (.d32 0xe0)))
      [.gpr 4] [] [.reg 5, .rip] :=
    (movR64M64Effect_footprint 0x30008600 5 (.sib 4 none 0 (.d32 0xe0))).toInstrSpec (mov_r64_m64_effect_step 0x30008600 0x48 (by decide) 5 (.sib 4 none 0 (.d32 0xe0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x30008608 [0x48, 0x89, 0xAC, 0x24, 0xE0, 0x00, 0x00, 0x00] (StorePre 0x30008608 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe0)) s (0x30008608 + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x30008608 5 (.sib 4 none 0 (.d32 0xe0)))
      [.gpr 5, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30008608 5 (.sib 4 none 0 (.d32 0xe0))).toInstrSpec (mov_m64_r64_effect_step 0x30008608 0x48 (by decide) 5 (.sib 4 none 0 (.d32 0xe0)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f2 : InstrSpec 0x30008610 [0x48, 0xC1, 0xE5, 0x06] (fun s => s.RIP = 0x30008610) (shlR64Effect 0x30008610 4 5 6)
      [.gpr 5, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 5, .flags, .rip] :=
    (shlR64Effect_footprint 0x30008610 4 5 6).toInstrSpec (shl_r64_imm8_effect_step 0x30008610 0x48 0xe5 0x6 (by decide) (by decide) (by decide)) pre_rip
  have f3 : InstrSpec 0x30008614 [0x4D, 0x89, 0xD3] (fun s => s.RIP = 0x30008614) (movR64R64Effect 0x30008614 11 10)
      [.gpr 10] [] [.reg 11, .rip] :=
    (movR64R64Effect_footprint 0x30008614 11 10).toInstrSpec (mov_r64_r64_effect_step 0x30008614 0x4d 0xd3 (by decide) (by decide)) pre_rip
  have f4 : InstrSpec 0x30008617 [0x49, 0xC1, 0xEB, 0x08] (fun s => s.RIP = 0x30008617) (shrR64Effect 0x30008617 4 11 8)
      [.gpr 11, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 11, .flags, .rip] :=
    (shrR64Effect_footprint 0x30008617 4 11 8).toInstrSpec (shr_r64_imm8_effect_step 0x30008617 0x49 0xeb 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f5 : InstrSpec 0x3000861b [0x4D, 0x31, 0xD3] (fun s => s.RIP = 0x3000861b) (xorR64R64Effect 0x3000861b 11 10)
      [.gpr 11, .gpr 10] [] [.reg 11, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x3000861b 11 10).toInstrSpec (xor_r64_r64_effect_step 0x3000861b 0x4d 0xd3 (by decide) (by decide)) pre_rip
  have f6 : InstrSpec 0x3000861e [0x49, 0xBE, 0x00, 0x00, 0xFF, 0x00, 0x00, 0x00, 0xFF, 0x00] (fun s => s.RIP = 0x3000861e) (movR64Imm64Effect 0x3000861e 14 0xff000000ff0000)
      [] [] [.reg 14, .rip] :=
    (movR64Imm64Effect_footprint 0x3000861e 14 0xff000000ff0000).toInstrSpec (mov_r64_imm64_effect_step 0x3000861e 0x49 0xbe (by decide) (by decide) 0xff000000ff0000) pre_rip
  have f7 : InstrSpec 0x30008628 [0x4D, 0x21, 0xF3] (fun s => s.RIP = 0x30008628) (andR64R64Effect 0x30008628 11 14)
      [.gpr 11, .gpr 14] [] [.reg 11, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30008628 11 14).toInstrSpec (and_r64_r64_effect_step 0x30008628 0x4d 0xf3 (by decide) (by decide)) pre_rip
  have f8 : InstrSpec 0x3000862b [0x4C, 0x89, 0xDB] (fun s => s.RIP = 0x3000862b) (movR64R64Effect 0x3000862b 3 11)
      [.gpr 11] [] [.reg 3, .rip] :=
    (movR64R64Effect_footprint 0x3000862b 3 11).toInstrSpec (mov_r64_r64_effect_step 0x3000862b 0x4c 0xdb (by decide) (by decide)) pre_rip
  have f9 : InstrSpec 0x3000862e [0x48, 0xC1, 0xE3, 0x08] (fun s => s.RIP = 0x3000862e) (shlR64Effect 0x3000862e 4 3 8)
      [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 3, .flags, .rip] :=
    (shlR64Effect_footprint 0x3000862e 4 3 8).toInstrSpec (shl_r64_imm8_effect_step 0x3000862e 0x48 0xe3 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f10 : InstrSpec 0x30008632 [0x4C, 0x01, 0xDB] (fun s => s.RIP = 0x30008632) (addR64R64Effect 0x30008632 3 11)
      [.gpr 3, .gpr 11] [] [.reg 3, .flags, .rip] :=
    (addR64R64Effect_footprint 0x30008632 3 11).toInstrSpec (add_r64_r64_effect_step 0x30008632 0x4c 0xdb (by decide) (by decide)) pre_rip
  have f11 : InstrSpec 0x30008635 [0x4C, 0x31, 0xD3] (fun s => s.RIP = 0x30008635) (xorR64R64Effect 0x30008635 3 10)
      [.gpr 3, .gpr 10] [] [.reg 3, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30008635 3 10).toInstrSpec (xor_r64_r64_effect_step 0x30008635 0x4c 0xd3 (by decide) (by decide)) pre_rip
  have f12 : InstrSpec 0x30008638 [0x48, 0x89, 0x5C, 0x24, 0x08] (StorePre 0x30008638 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x30008638 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30008638 3 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 3, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30008638 3 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (mov_m64_r64_effect_step 0x30008638 0x48 (by decide) 3 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f13 : InstrSpec 0x3000863d [0x4D, 0x89, 0xCA] (fun s => s.RIP = 0x3000863d) (movR64R64Effect 0x3000863d 10 9)
      [.gpr 9] [] [.reg 10, .rip] :=
    (movR64R64Effect_footprint 0x3000863d 10 9).toInstrSpec (mov_r64_r64_effect_step 0x3000863d 0x4d 0xca (by decide) (by decide)) pre_rip
  have f14 : InstrSpec 0x30008640 [0x49, 0xC1, 0xEA, 0x08] (fun s => s.RIP = 0x30008640) (shrR64Effect 0x30008640 4 10 8)
      [.gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    (shrR64Effect_footprint 0x30008640 4 10 8).toInstrSpec (shr_r64_imm8_effect_step 0x30008640 0x49 0xea 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f15 : InstrSpec 0x30008644 [0x4D, 0x31, 0xCA] (fun s => s.RIP = 0x30008644) (xorR64R64Effect 0x30008644 10 9)
      [.gpr 10, .gpr 9] [] [.reg 10, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30008644 10 9).toInstrSpec (xor_r64_r64_effect_step 0x30008644 0x4d 0xca (by decide) (by decide)) pre_rip
  have f16 : InstrSpec 0x30008647 [0x4D, 0x21, 0xF2] (fun s => s.RIP = 0x30008647) (andR64R64Effect 0x30008647 10 14)
      [.gpr 10, .gpr 14] [] [.reg 10, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30008647 10 14).toInstrSpec (and_r64_r64_effect_step 0x30008647 0x4d 0xf2 (by decide) (by decide)) pre_rip
  have f17 : InstrSpec 0x3000864a [0x4D, 0x89, 0xD3] (fun s => s.RIP = 0x3000864a) (movR64R64Effect 0x3000864a 11 10)
      [.gpr 10] [] [.reg 11, .rip] :=
    (movR64R64Effect_footprint 0x3000864a 11 10).toInstrSpec (mov_r64_r64_effect_step 0x3000864a 0x4d 0xd3 (by decide) (by decide)) pre_rip
  have f18 : InstrSpec 0x3000864d [0x49, 0xC1, 0xE3, 0x08] (fun s => s.RIP = 0x3000864d) (shlR64Effect 0x3000864d 4 11 8)
      [.gpr 11, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 11, .flags, .rip] :=
    (shlR64Effect_footprint 0x3000864d 4 11 8).toInstrSpec (shl_r64_imm8_effect_step 0x3000864d 0x49 0xe3 0x8 (by decide) (by decide) (by decide)) pre_rip
  have f19 : InstrSpec 0x30008651 [0x4D, 0x01, 0xD3] (fun s => s.RIP = 0x30008651) (addR64R64Effect 0x30008651 11 10)
      [.gpr 11, .gpr 10] [] [.reg 11, .flags, .rip] :=
    (addR64R64Effect_footprint 0x30008651 11 10).toInstrSpec (add_r64_r64_effect_step 0x30008651 0x4d 0xd3 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (5, 53), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008608) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.exec (n := 55) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (5, 53), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008610) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 56) (RestInside.out (n := 56) f2 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 57) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008614) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 58) (RestInside.out (n := 58) f3 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 59) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 58), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008617) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 60) (RestInside.out (n := 60) f4 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 61) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 60), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000861b) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 62) (RestInside.out (n := 62) f5 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 63) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 62), (12, 12), (13, 13), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000861e) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 64) (RestInside.out (n := 64) f6 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 65) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 62), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008628) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 66) (RestInside.out (n := 66) f7 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 67) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 66), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000862b) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 68) (RestInside.out (n := 68) f8 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 69) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 68), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 66), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000862e) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 70) (RestInside.out (n := 70) f9 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 71) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 70), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 66), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008632) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 72) (RestInside.out (n := 72) f10 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 73) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 72), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 66), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008635) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 74) (RestInside.out (n := 74) f11 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 75) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 66), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008638) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 76) (RestInside.exec (n := 76) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 66), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000863d) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f13 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 77), (11, 66), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008640) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f14 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 79), (11, 66), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008644) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.out (n := 81) f15 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 82) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 81), (11, 66), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008647) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 83) (RestInside.out (n := 83) f16 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 84) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 83), (11, 66), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000864a) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 85) (RestInside.out (n := 85) f17 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 86) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 83), (11, 85), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000864d) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 87) (RestInside.out (n := 87) f18 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 88) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 83), (11, 87), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008651) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 89) (RestInside.out (n := 89) f19 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 90) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 74), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 83), (11, 89), (12, 12), (13, 13), (14, 64), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008654) f19 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l108600_1 code

theorem block_l108600 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l108600 :=
  Rest.liftedBlock (rest_l108600 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l108600 x hx)

theorem rest_l108728 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30008728 bytes_l108728) (entryMap (live .l108728))
      20 0x30008728 bytes_l108728 b_l108728 := by
  have f0 : InstrSpec 0x30008728 [0x48, 0x8B, 0x84, 0x24, 0xD8, 0x04, 0x00, 0x00] (LoadPre 0x30008728 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x4d8)) s (0x30008728 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30008728 0 (.sib 4 none 0 (.d32 0x4d8)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30008728 0 (.sib 4 none 0 (.d32 0x4d8))).toInstrSpec (mov_r64_m64_effect_step 0x30008728 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x4d8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x30008730 [0x48, 0x31, 0x44, 0x24, 0x08] (StorePre 0x30008730 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x30008730 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30008730 5 64 0 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30008730 5 0 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (xor_m64_r64_effect_step 0x30008730 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f2 : InstrSpec 0x30008735 [0x48, 0x8B, 0x84, 0x24, 0xE0, 0x04, 0x00, 0x00] (LoadPre 0x30008735 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x4e0)) s (0x30008735 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30008735 0 (.sib 4 none 0 (.d32 0x4e0)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30008735 0 (.sib 4 none 0 (.d32 0x4e0))).toInstrSpec (mov_r64_m64_effect_step 0x30008735 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x4e0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x3000873d [0x48, 0x31, 0x44, 0x24, 0x10] (StorePre 0x3000873d 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x3000873d + BitVec.ofNat 64 5)) 8) (xorMREffect 0x3000873d 5 64 0 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x3000873d 5 0 (.sib 4 none 0 (.d8 0x10))).toInstrSpec (xor_m64_r64_effect_step 0x3000873d 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f4 : InstrSpec 0x30008742 [0x48, 0x8B, 0x84, 0x24, 0xE8, 0x04, 0x00, 0x00] (LoadPre 0x30008742 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x4e8)) s (0x30008742 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30008742 0 (.sib 4 none 0 (.d32 0x4e8)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30008742 0 (.sib 4 none 0 (.d32 0x4e8))).toInstrSpec (mov_r64_m64_effect_step 0x30008742 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x4e8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x3000874a [0x48, 0x31, 0x44, 0x24, 0x18] (StorePre 0x3000874a 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x3000874a + BitVec.ofNat 64 5)) 8) (xorMREffect 0x3000874a 5 64 0 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x3000874a 5 0 (.sib 4 none 0 (.d8 0x18))).toInstrSpec (xor_m64_r64_effect_step 0x3000874a 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f6 : InstrSpec 0x3000874f [0x48, 0x8B, 0x84, 0x24, 0xF0, 0x04, 0x00, 0x00] (LoadPre 0x3000874f (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x4f0)) s (0x3000874f + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x3000874f 0 (.sib 4 none 0 (.d32 0x4f0)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x3000874f 0 (.sib 4 none 0 (.d32 0x4f0))).toInstrSpec (mov_r64_m64_effect_step 0x3000874f 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x4f0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f7 : InstrSpec 0x30008757 [0x48, 0x31, 0x44, 0x24, 0x20] (StorePre 0x30008757 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x30008757 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30008757 5 64 0 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30008757 5 0 (.sib 4 none 0 (.d8 0x20))).toInstrSpec (xor_m64_r64_effect_step 0x30008757 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f8 : InstrSpec 0x3000875c [0x48, 0x8B, 0x84, 0x24, 0xF8, 0x04, 0x00, 0x00] (LoadPre 0x3000875c (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x4f8)) s (0x3000875c + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x3000875c 0 (.sib 4 none 0 (.d32 0x4f8)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x3000875c 0 (.sib 4 none 0 (.d32 0x4f8))).toInstrSpec (mov_r64_m64_effect_step 0x3000875c 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x4f8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f9 : InstrSpec 0x30008764 [0x48, 0x31, 0x44, 0x24, 0x28] (StorePre 0x30008764 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x30008764 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30008764 5 64 0 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30008764 5 0 (.sib 4 none 0 (.d8 0x28))).toInstrSpec (xor_m64_r64_effect_step 0x30008764 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f10 : InstrSpec 0x30008769 [0x48, 0x8B, 0x84, 0x24, 0x00, 0x05, 0x00, 0x00] (LoadPre 0x30008769 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x500)) s (0x30008769 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30008769 0 (.sib 4 none 0 (.d32 0x500)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30008769 0 (.sib 4 none 0 (.d32 0x500))).toInstrSpec (mov_r64_m64_effect_step 0x30008769 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x500)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f11 : InstrSpec 0x30008771 [0x48, 0x31, 0x44, 0x24, 0x30] (StorePre 0x30008771 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x30008771 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30008771 5 64 0 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30008771 5 0 (.sib 4 none 0 (.d8 0x30))).toInstrSpec (xor_m64_r64_effect_step 0x30008771 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f12 : InstrSpec 0x30008776 [0x48, 0x8B, 0x84, 0x24, 0x08, 0x05, 0x00, 0x00] (LoadPre 0x30008776 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x508)) s (0x30008776 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30008776 0 (.sib 4 none 0 (.d32 0x508)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30008776 0 (.sib 4 none 0 (.d32 0x508))).toInstrSpec (mov_r64_m64_effect_step 0x30008776 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x508)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f13 : InstrSpec 0x3000877e [0x48, 0x31, 0x44, 0x24, 0x38] (StorePre 0x3000877e 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x3000877e + BitVec.ofNat 64 5)) 8) (xorMREffect 0x3000877e 5 64 0 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x3000877e 5 0 (.sib 4 none 0 (.d8 0x38))).toInstrSpec (xor_m64_r64_effect_step 0x3000877e 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f14 : InstrSpec 0x30008783 [0x48, 0x8B, 0x84, 0x24, 0x10, 0x05, 0x00, 0x00] (LoadPre 0x30008783 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x510)) s (0x30008783 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30008783 0 (.sib 4 none 0 (.d32 0x510)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30008783 0 (.sib 4 none 0 (.d32 0x510))).toInstrSpec (mov_r64_m64_effect_step 0x30008783 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x510)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f15 : InstrSpec 0x3000878b [0x48, 0x31, 0x44, 0x24, 0x40] (StorePre 0x3000878b 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x3000878b + BitVec.ofNat 64 5)) 8) (xorMREffect 0x3000878b 5 64 0 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x3000878b 5 0 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (xor_m64_r64_effect_step 0x3000878b 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f16 : InstrSpec 0x30008790 [0xBA, 0x08, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30008790) (movR32Imm32Effect 0x30008790 5 2 0x8)
      [] [] [.reg 2, .rip] :=
    (movR32Imm32Effect_footprint 0x30008790 5 2 0x8).toInstrSpec (mov_r32_imm32_effect_step 0x30008790 0xba (by decide) 0x8) pre_rip
  have f17 : InstrSpec 0x30008795 [0x48, 0x8D, 0xBC, 0x24, 0x98, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30008795) (leaR64Effect 0x30008795 7 (.sib 4 none 0 (.d32 0x98)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (leaR64Effect_footprint 0x30008795 7 (.sib 4 none 0 (.d32 0x98))).toInstrSpec (lea_r64_effect_step 0x30008795 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0x98)) (by decide) (by decide) (by decide)) pre_rip
  have f18 : InstrSpec 0x3000879d [0x48, 0x89, 0xDE] (fun s => s.RIP = 0x3000879d) (movR64R64Effect 0x3000879d 6 3)
      [.gpr 3] [] [.reg 6, .rip] :=
    (movR64R64Effect_footprint 0x3000879d 6 3).toInstrSpec (mov_r64_r64_effect_step 0x3000879d 0x48 0xde (by decide) (by decide)) pre_rip
  have f19 : InstrSpec 0x300087a0 [0xE8, 0x6B, 0x1A, 0x00, 0x00] (PushPre 0x300087a0 5) (callEffect (fun _ => 0x3000a210) 0x300087a5)
      [.gpr 4] [] [.reg 4, .rip] :=
    (callEffect_footprint 0x300087a0 0x3000a210 0x300087a5).toInstrSpec (call_rel32_effect_step 0x300087a0 0x1a6b (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 53), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008730) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.exec (n := 55) (ρ' := [(0, 53), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008735) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 56) (RestInside.out (n := 56) f2 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 57) (ρ' := [(0, 56), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000873d) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 58) (RestInside.exec (n := 58) (ρ' := [(0, 56), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008742) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f4 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 59), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000874a) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.exec (n := 61) (ρ' := [(0, 59), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000874f) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 62) (RestInside.out (n := 62) f6 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 63) (ρ' := [(0, 62), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008757) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 64) (RestInside.exec (n := 64) (ρ' := [(0, 62), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000875c) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f8 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 65), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008764) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.exec (n := 67) (ρ' := [(0, 65), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008769) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 68) (RestInside.out (n := 68) f10 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 69) (ρ' := [(0, 68), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008771) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 70) (RestInside.exec (n := 70) (ρ' := [(0, 68), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008776) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f12 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 71), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000877e) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.exec (n := 73) (ρ' := [(0, 71), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008783) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 74) (RestInside.out (n := 74) f14 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 75) (ρ' := [(0, 74), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000878b) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 76) (RestInside.exec (n := 76) (ρ' := [(0, 74), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008790) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f16 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 74), (2, 77), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008795) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f17 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 74), (2, 77), (3, 3), (4, 4), (5, 5), (7, 79), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000879d) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.out (n := 81) f18 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 82) (ρ' := [(0, 74), (2, 77), (3, 3), (4, 4), (5, 5), (6, 81), (7, 79), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300087a0) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 83) (RestInside.out (n := 83) f19 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 84) (ρ' := [(0, 74), (2, 77), (3, 3), (4, 83), (5, 5), (6, 81), (7, 79), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000a210) f19 (fun _ _ => rfl) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 85) (by decide) (by decide) rfl rfl

theorem block_l108728 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l108728 :=
  Rest.liftedBlock (rest_l108728 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l108728 x hx)

theorem rest_l1087a5_15 [Bindings] (code : CodeMap) :
    Rest (n := 539) code lifted (codeRange 0x300087a5 bytes_l1087a5) [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]
      13 0x30008e50 bytes_l1087a5_15 b_l1087a5_15 := by
  have f300 : InstrSpec 0x30008e50 [0x44, 0x88, 0x4C, 0x28, 0x3A] (StorePre 0x30008e50 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3a)) s (0x30008e50 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008e50 5 9 (.sib 0 (some 5) 0 (.d8 0x3a)))
      [.gpr 9, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008e50 5 9 (.sib 0 (some 5) 0 (.d8 0x3a))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008e50 0x44 (by decide) 1 (.sib 0 (some 5) 0 (.d8 0x3a)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f301 : InstrSpec 0x30008e55 [0x44, 0x88, 0x44, 0x28, 0x3B] (StorePre 0x30008e55 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3b)) s (0x30008e55 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008e55 5 8 (.sib 0 (some 5) 0 (.d8 0x3b)))
      [.gpr 8, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008e55 5 8 (.sib 0 (some 5) 0 (.d8 0x3b))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008e55 0x44 (by decide) 0 (.sib 0 (some 5) 0 (.d8 0x3b)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f302 : InstrSpec 0x30008e5a [0x40, 0x88, 0x7C, 0x28, 0x3C] (StorePre 0x30008e5a 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3c)) s (0x30008e5a + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008e5a 5 7 (.sib 0 (some 5) 0 (.d8 0x3c)))
      [.gpr 7, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008e5a 5 7 (.sib 0 (some 5) 0 (.d8 0x3c))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008e5a 0x40 (by decide) 7 (.sib 0 (some 5) 0 (.d8 0x3c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f303 : InstrSpec 0x30008e5f [0x40, 0x88, 0x74, 0x28, 0x3D] (StorePre 0x30008e5f 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3d)) s (0x30008e5f + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008e5f 5 6 (.sib 0 (some 5) 0 (.d8 0x3d)))
      [.gpr 6, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008e5f 5 6 (.sib 0 (some 5) 0 (.d8 0x3d))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008e5f 0x40 (by decide) 6 (.sib 0 (some 5) 0 (.d8 0x3d)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f304 : InstrSpec 0x30008e64 [0x88, 0x54, 0x28, 0x3E] (StorePre 0x30008e64 4 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3e)) s (0x30008e64 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008e64 4 2 (.sib 0 (some 5) 0 (.d8 0x3e)))
      [.gpr 2, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008e64 4 2 (.sib 0 (some 5) 0 (.d8 0x3e))).toInstrSpec (mov_m8_r8_effect_step 0x30008e64 2 (by decide) (.sib 0 (some 5) 0 (.d8 0x3e)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f305 : InstrSpec 0x30008e68 [0x48, 0x89, 0xC2] (fun s => s.RIP = 0x30008e68) (movR64R64Effect 0x30008e68 2 0)
      [.gpr 0] [] [.reg 2, .rip] :=
    (movR64R64Effect_footprint 0x30008e68 2 0).toInstrSpec (mov_r64_r64_effect_step 0x30008e68 0x48 0xc2 (by decide) (by decide)) pre_rip
  have f306 : InstrSpec 0x30008e6b [0x88, 0x4C, 0x28, 0x3F] (StorePre 0x30008e6b 4 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3f)) s (0x30008e6b + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008e6b 4 1 (.sib 0 (some 5) 0 (.d8 0x3f)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008e6b 4 1 (.sib 0 (some 5) 0 (.d8 0x3f))).toInstrSpec (mov_m8_r8_effect_step 0x30008e6b 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x3f)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f307 : InstrSpec 0x30008e6f [0x48, 0x8B, 0x8C, 0x24, 0xE0, 0x00, 0x00, 0x00] (LoadPre 0x30008e6f (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe0)) s (0x30008e6f + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30008e6f 1 (.sib 4 none 0 (.d32 0xe0)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movR64M64Effect_footprint 0x30008e6f 1 (.sib 4 none 0 (.d32 0xe0))).toInstrSpec (mov_r64_m64_effect_step 0x30008e6f 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0xe0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f308 : InstrSpec 0x30008e77 [0x48, 0xFF, 0xC1] (fun s => s.RIP = 0x30008e77) (incR64Effect 0x30008e77 1)
      [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 1, .flags, .rip] :=
    (incR64Effect_footprint 0x30008e77 1).toInstrSpec (inc_r64_effect_step 0x30008e77 0x48 0xc1 (by decide) (by decide) (by decide)) pre_rip
  have f309 : InstrSpec 0x30008e7a [0x48, 0x89, 0x8C, 0x24, 0xE0, 0x00, 0x00, 0x00] (StorePre 0x30008e7a 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe0)) s (0x30008e7a + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x30008e7a 1 (.sib 4 none 0 (.d32 0xe0)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30008e7a 1 (.sib 4 none 0 (.d32 0xe0))).toInstrSpec (mov_m64_r64_effect_step 0x30008e7a 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0xe0)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f310 : InstrSpec 0x30008e82 [0x48, 0x39, 0x8C, 0x24, 0x48, 0x01, 0x00, 0x00] (LoadPre 0x30008e82 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x148)) s (0x30008e82 + BitVec.ofNat 64 8)) 8) (cmpMREffect 0x30008e82 8 64 1 (.sib 4 none 0 (.d32 0x148)))
      [.gpr 1, .gpr 4] [] [.flags, .rip] :=
    (cmpMREffect64_footprint 0x30008e82 8 1 (.sib 4 none 0 (.d32 0x148))).toInstrSpec (cmp_m64_r64_effect_step 0x30008e82 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0x148)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f311 : InstrSpec 0x30008e8a [0x4C, 0x8B, 0x8C, 0x24, 0xF8, 0x00, 0x00, 0x00] (LoadPre 0x30008e8a (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xf8)) s (0x30008e8a + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30008e8a 9 (.sib 4 none 0 (.d32 0xf8)))
      [.gpr 4] [] [.reg 9, .rip] :=
    (movR64M64Effect_footprint 0x30008e8a 9 (.sib 4 none 0 (.d32 0xf8))).toInstrSpec (mov_r64_m64_effect_step 0x30008e8a 0x4c (by decide) 1 (.sib 4 none 0 (.d32 0xf8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 539) (RestInside.exec (n := 539) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e55) f300 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 540) (RestInside.exec (n := 540) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e5a) f301 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 541) (RestInside.exec (n := 541) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e5f) f302 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 542) (RestInside.exec (n := 542) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e64) f303 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 543) (RestInside.exec (n := 543) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e68) f304 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 544) (RestInside.out (n := 544) f305 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 545) (ρ' := [(0, 375), (1, 373), (2, 544), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e6b) f305 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 546) (RestInside.exec (n := 546) (ρ' := [(0, 375), (1, 373), (2, 544), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e6f) f306 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 547) (RestInside.out (n := 547) f307 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 548) (ρ' := [(0, 375), (1, 547), (2, 544), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e77) f307 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 549) (RestInside.out (n := 549) f308 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 550) (ρ' := [(0, 375), (1, 549), (2, 544), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e7a) f308 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 551) (RestInside.exec (n := 551) (ρ' := [(0, 375), (1, 549), (2, 544), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e82) f309 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 552) (RestInside.out (n := 552) f310 (.flag .ZF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 553) (ρ' := [(0, 375), (1, 549), (2, 544), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (19, 552), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e8a) f310 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 554) (RestInside.out (n := 554) f311 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 555) (ρ' := [(0, 375), (1, 549), (2, 544), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 554), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (19, 552), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e92) f311 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jcc (n := 556) (jcc_rel32_effect_step 0x30008e92 4 0x671) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem rest_l1087a5_14 [Bindings] (code : CodeMap) :
    Rest (n := 512) code lifted (codeRange 0x300087a5 bytes_l1087a5) [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 509), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]
      33 0x30008de6 bytes_l1087a5_14 b_l1087a5_14 := by
  have f280 : InstrSpec 0x30008de6 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x4E] (LoadPre 0x30008de6 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4e)) s (0x30008de6 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008de6 6 13 (.sib 4 none 0 (.d8 0x4e)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008de6 6 13 (.sib 4 none 0 (.d8 0x4e))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008de6 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x4e)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f281 : InstrSpec 0x30008dec [0x44, 0x88, 0x6C, 0x28, 0x2D] (StorePre 0x30008dec 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2d)) s (0x30008dec + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008dec 5 13 (.sib 0 (some 5) 0 (.d8 0x2d)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008dec 5 13 (.sib 0 (some 5) 0 (.d8 0x2d))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008dec 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x2d)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f282 : InstrSpec 0x30008df1 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x4D] (LoadPre 0x30008df1 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4d)) s (0x30008df1 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008df1 6 13 (.sib 4 none 0 (.d8 0x4d)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008df1 6 13 (.sib 4 none 0 (.d8 0x4d))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008df1 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x4d)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f283 : InstrSpec 0x30008df7 [0x44, 0x88, 0x6C, 0x28, 0x2E] (StorePre 0x30008df7 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2e)) s (0x30008df7 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008df7 5 13 (.sib 0 (some 5) 0 (.d8 0x2e)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008df7 5 13 (.sib 0 (some 5) 0 (.d8 0x2e))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008df7 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x2e)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f284 : InstrSpec 0x30008dfc [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x4C] (LoadPre 0x30008dfc (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4c)) s (0x30008dfc + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008dfc 6 13 (.sib 4 none 0 (.d8 0x4c)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008dfc 6 13 (.sib 4 none 0 (.d8 0x4c))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008dfc 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x4c)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f285 : InstrSpec 0x30008e02 [0x44, 0x88, 0x6C, 0x28, 0x2F] (StorePre 0x30008e02 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2f)) s (0x30008e02 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008e02 5 13 (.sib 0 (some 5) 0 (.d8 0x2f)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008e02 5 13 (.sib 0 (some 5) 0 (.d8 0x2f))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008e02 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x2f)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f286 : InstrSpec 0x30008e07 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x4B] (LoadPre 0x30008e07 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4b)) s (0x30008e07 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008e07 6 13 (.sib 4 none 0 (.d8 0x4b)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008e07 6 13 (.sib 4 none 0 (.d8 0x4b))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008e07 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x4b)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f287 : InstrSpec 0x30008e0d [0x44, 0x88, 0x6C, 0x28, 0x30] (StorePre 0x30008e0d 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x30)) s (0x30008e0d + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008e0d 5 13 (.sib 0 (some 5) 0 (.d8 0x30)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008e0d 5 13 (.sib 0 (some 5) 0 (.d8 0x30))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008e0d 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f288 : InstrSpec 0x30008e12 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x4A] (LoadPre 0x30008e12 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4a)) s (0x30008e12 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008e12 6 13 (.sib 4 none 0 (.d8 0x4a)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008e12 6 13 (.sib 4 none 0 (.d8 0x4a))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008e12 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x4a)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f289 : InstrSpec 0x30008e18 [0x44, 0x88, 0x6C, 0x28, 0x31] (StorePre 0x30008e18 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x31)) s (0x30008e18 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008e18 5 13 (.sib 0 (some 5) 0 (.d8 0x31)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008e18 5 13 (.sib 0 (some 5) 0 (.d8 0x31))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008e18 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x31)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f290 : InstrSpec 0x30008e1d [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x49] (LoadPre 0x30008e1d (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x49)) s (0x30008e1d + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008e1d 6 13 (.sib 4 none 0 (.d8 0x49)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008e1d 6 13 (.sib 4 none 0 (.d8 0x49))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008e1d 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x49)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f291 : InstrSpec 0x30008e23 [0x44, 0x88, 0x6C, 0x28, 0x32] (StorePre 0x30008e23 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x32)) s (0x30008e23 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008e23 5 13 (.sib 0 (some 5) 0 (.d8 0x32)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008e23 5 13 (.sib 0 (some 5) 0 (.d8 0x32))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008e23 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x32)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f292 : InstrSpec 0x30008e28 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x48] (LoadPre 0x30008e28 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s (0x30008e28 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008e28 6 13 (.sib 4 none 0 (.d8 0x48)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008e28 6 13 (.sib 4 none 0 (.d8 0x48))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008e28 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x48)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f293 : InstrSpec 0x30008e2e [0x44, 0x88, 0x6C, 0x28, 0x33] (StorePre 0x30008e2e 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x33)) s (0x30008e2e + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008e2e 5 13 (.sib 0 (some 5) 0 (.d8 0x33)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008e2e 5 13 (.sib 0 (some 5) 0 (.d8 0x33))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008e2e 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x33)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f294 : InstrSpec 0x30008e33 [0x44, 0x88, 0x64, 0x28, 0x34] (StorePre 0x30008e33 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x34)) s (0x30008e33 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008e33 5 12 (.sib 0 (some 5) 0 (.d8 0x34)))
      [.gpr 12, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008e33 5 12 (.sib 0 (some 5) 0 (.d8 0x34))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008e33 0x44 (by decide) 4 (.sib 0 (some 5) 0 (.d8 0x34)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f295 : InstrSpec 0x30008e38 [0x44, 0x88, 0x7C, 0x28, 0x35] (StorePre 0x30008e38 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x35)) s (0x30008e38 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008e38 5 15 (.sib 0 (some 5) 0 (.d8 0x35)))
      [.gpr 15, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008e38 5 15 (.sib 0 (some 5) 0 (.d8 0x35))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008e38 0x44 (by decide) 7 (.sib 0 (some 5) 0 (.d8 0x35)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f296 : InstrSpec 0x30008e3d [0x44, 0x88, 0x74, 0x28, 0x36] (StorePre 0x30008e3d 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x36)) s (0x30008e3d + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008e3d 5 14 (.sib 0 (some 5) 0 (.d8 0x36)))
      [.gpr 14, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008e3d 5 14 (.sib 0 (some 5) 0 (.d8 0x36))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008e3d 0x44 (by decide) 6 (.sib 0 (some 5) 0 (.d8 0x36)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f297 : InstrSpec 0x30008e42 [0x88, 0x5C, 0x28, 0x37] (StorePre 0x30008e42 4 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x37)) s (0x30008e42 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008e42 4 3 (.sib 0 (some 5) 0 (.d8 0x37)))
      [.gpr 3, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008e42 4 3 (.sib 0 (some 5) 0 (.d8 0x37))).toInstrSpec (mov_m8_r8_effect_step 0x30008e42 3 (by decide) (.sib 0 (some 5) 0 (.d8 0x37)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f298 : InstrSpec 0x30008e46 [0x44, 0x88, 0x5C, 0x28, 0x38] (StorePre 0x30008e46 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x38)) s (0x30008e46 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008e46 5 11 (.sib 0 (some 5) 0 (.d8 0x38)))
      [.gpr 11, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008e46 5 11 (.sib 0 (some 5) 0 (.d8 0x38))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008e46 0x44 (by decide) 3 (.sib 0 (some 5) 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f299 : InstrSpec 0x30008e4b [0x44, 0x88, 0x54, 0x28, 0x39] (StorePre 0x30008e4b 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x39)) s (0x30008e4b + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008e4b 5 10 (.sib 0 (some 5) 0 (.d8 0x39)))
      [.gpr 10, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008e4b 5 10 (.sib 0 (some 5) 0 (.d8 0x39))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008e4b 0x44 (by decide) 2 (.sib 0 (some 5) 0 (.d8 0x39)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 512) (RestInside.out (n := 512) f280 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 513) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 512), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008dec) f280 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 514) (RestInside.exec (n := 514) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 512), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008df1) f281 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 515) (RestInside.out (n := 515) f282 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 516) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 515), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008df7) f282 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 517) (RestInside.exec (n := 517) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 515), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008dfc) f283 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 518) (RestInside.out (n := 518) f284 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 519) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 518), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e02) f284 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 520) (RestInside.exec (n := 520) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 518), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e07) f285 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 521) (RestInside.out (n := 521) f286 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 522) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 521), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e0d) f286 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 523) (RestInside.exec (n := 523) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 521), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e12) f287 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 524) (RestInside.out (n := 524) f288 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 525) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 524), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e18) f288 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 526) (RestInside.exec (n := 526) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 524), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e1d) f289 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 527) (RestInside.out (n := 527) f290 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 528) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 527), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e23) f290 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 529) (RestInside.exec (n := 529) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 527), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e28) f291 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 530) (RestInside.out (n := 530) f292 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 531) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e2e) f292 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 532) (RestInside.exec (n := 532) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e33) f293 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 533) (RestInside.exec (n := 533) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e38) f294 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 534) (RestInside.exec (n := 534) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e3d) f295 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 535) (RestInside.exec (n := 535) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e42) f296 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 536) (RestInside.exec (n := 536) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e46) f297 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 537) (RestInside.exec (n := 537) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e4b) f298 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 538) (RestInside.exec (n := 538) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 530), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e50) f299 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l1087a5_15 code

theorem rest_l1087a5_13 [Bindings] (code : CodeMap) :
    Rest (n := 482) code lifted (codeRange 0x300087a5 bytes_l1087a5) [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 479), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]
      53 0x30008d78 bytes_l1087a5_13 b_l1087a5_13 := by
  have f260 : InstrSpec 0x30008d78 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x58] (LoadPre 0x30008d78 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x58)) s (0x30008d78 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008d78 6 13 (.sib 4 none 0 (.d8 0x58)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008d78 6 13 (.sib 4 none 0 (.d8 0x58))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008d78 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x58)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f261 : InstrSpec 0x30008d7e [0x44, 0x88, 0x6C, 0x28, 0x23] (StorePre 0x30008d7e 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x23)) s (0x30008d7e + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008d7e 5 13 (.sib 0 (some 5) 0 (.d8 0x23)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008d7e 5 13 (.sib 0 (some 5) 0 (.d8 0x23))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008d7e 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x23)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f262 : InstrSpec 0x30008d83 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x57] (LoadPre 0x30008d83 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x57)) s (0x30008d83 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008d83 6 13 (.sib 4 none 0 (.d8 0x57)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008d83 6 13 (.sib 4 none 0 (.d8 0x57))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008d83 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x57)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f263 : InstrSpec 0x30008d89 [0x44, 0x88, 0x6C, 0x28, 0x24] (StorePre 0x30008d89 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x24)) s (0x30008d89 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008d89 5 13 (.sib 0 (some 5) 0 (.d8 0x24)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008d89 5 13 (.sib 0 (some 5) 0 (.d8 0x24))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008d89 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x24)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f264 : InstrSpec 0x30008d8e [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x56] (LoadPre 0x30008d8e (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x56)) s (0x30008d8e + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008d8e 6 13 (.sib 4 none 0 (.d8 0x56)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008d8e 6 13 (.sib 4 none 0 (.d8 0x56))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008d8e 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x56)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f265 : InstrSpec 0x30008d94 [0x44, 0x88, 0x6C, 0x28, 0x25] (StorePre 0x30008d94 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x25)) s (0x30008d94 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008d94 5 13 (.sib 0 (some 5) 0 (.d8 0x25)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008d94 5 13 (.sib 0 (some 5) 0 (.d8 0x25))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008d94 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x25)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f266 : InstrSpec 0x30008d99 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x55] (LoadPre 0x30008d99 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x55)) s (0x30008d99 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008d99 6 13 (.sib 4 none 0 (.d8 0x55)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008d99 6 13 (.sib 4 none 0 (.d8 0x55))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008d99 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x55)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f267 : InstrSpec 0x30008d9f [0x44, 0x88, 0x6C, 0x28, 0x26] (StorePre 0x30008d9f 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x26)) s (0x30008d9f + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008d9f 5 13 (.sib 0 (some 5) 0 (.d8 0x26)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008d9f 5 13 (.sib 0 (some 5) 0 (.d8 0x26))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008d9f 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x26)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f268 : InstrSpec 0x30008da4 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x54] (LoadPre 0x30008da4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x54)) s (0x30008da4 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008da4 6 13 (.sib 4 none 0 (.d8 0x54)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008da4 6 13 (.sib 4 none 0 (.d8 0x54))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008da4 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x54)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f269 : InstrSpec 0x30008daa [0x44, 0x88, 0x6C, 0x28, 0x27] (StorePre 0x30008daa 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x27)) s (0x30008daa + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008daa 5 13 (.sib 0 (some 5) 0 (.d8 0x27)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008daa 5 13 (.sib 0 (some 5) 0 (.d8 0x27))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008daa 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x27)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f270 : InstrSpec 0x30008daf [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x53] (LoadPre 0x30008daf (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x53)) s (0x30008daf + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008daf 6 13 (.sib 4 none 0 (.d8 0x53)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008daf 6 13 (.sib 4 none 0 (.d8 0x53))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008daf 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x53)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f271 : InstrSpec 0x30008db5 [0x44, 0x88, 0x6C, 0x28, 0x28] (StorePre 0x30008db5 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x28)) s (0x30008db5 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008db5 5 13 (.sib 0 (some 5) 0 (.d8 0x28)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008db5 5 13 (.sib 0 (some 5) 0 (.d8 0x28))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008db5 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f272 : InstrSpec 0x30008dba [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x52] (LoadPre 0x30008dba (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x52)) s (0x30008dba + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008dba 6 13 (.sib 4 none 0 (.d8 0x52)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008dba 6 13 (.sib 4 none 0 (.d8 0x52))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008dba 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x52)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f273 : InstrSpec 0x30008dc0 [0x44, 0x88, 0x6C, 0x28, 0x29] (StorePre 0x30008dc0 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x29)) s (0x30008dc0 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008dc0 5 13 (.sib 0 (some 5) 0 (.d8 0x29)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008dc0 5 13 (.sib 0 (some 5) 0 (.d8 0x29))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008dc0 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x29)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f274 : InstrSpec 0x30008dc5 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x51] (LoadPre 0x30008dc5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x51)) s (0x30008dc5 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008dc5 6 13 (.sib 4 none 0 (.d8 0x51)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008dc5 6 13 (.sib 4 none 0 (.d8 0x51))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008dc5 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x51)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f275 : InstrSpec 0x30008dcb [0x44, 0x88, 0x6C, 0x28, 0x2A] (StorePre 0x30008dcb 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2a)) s (0x30008dcb + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008dcb 5 13 (.sib 0 (some 5) 0 (.d8 0x2a)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008dcb 5 13 (.sib 0 (some 5) 0 (.d8 0x2a))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008dcb 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x2a)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f276 : InstrSpec 0x30008dd0 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x50] (LoadPre 0x30008dd0 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x50)) s (0x30008dd0 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008dd0 6 13 (.sib 4 none 0 (.d8 0x50)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008dd0 6 13 (.sib 4 none 0 (.d8 0x50))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008dd0 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x50)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f277 : InstrSpec 0x30008dd6 [0x44, 0x88, 0x6C, 0x28, 0x2B] (StorePre 0x30008dd6 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2b)) s (0x30008dd6 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008dd6 5 13 (.sib 0 (some 5) 0 (.d8 0x2b)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008dd6 5 13 (.sib 0 (some 5) 0 (.d8 0x2b))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008dd6 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x2b)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f278 : InstrSpec 0x30008ddb [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x4F] (LoadPre 0x30008ddb (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4f)) s (0x30008ddb + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008ddb 6 13 (.sib 4 none 0 (.d8 0x4f)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008ddb 6 13 (.sib 4 none 0 (.d8 0x4f))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008ddb 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x4f)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f279 : InstrSpec 0x30008de1 [0x44, 0x88, 0x6C, 0x28, 0x2C] (StorePre 0x30008de1 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2c)) s (0x30008de1 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008de1 5 13 (.sib 0 (some 5) 0 (.d8 0x2c)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008de1 5 13 (.sib 0 (some 5) 0 (.d8 0x2c))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008de1 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x2c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 482) (RestInside.out (n := 482) f260 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 483) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 482), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d7e) f260 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 484) (RestInside.exec (n := 484) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 482), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d83) f261 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 485) (RestInside.out (n := 485) f262 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 486) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 485), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d89) f262 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 487) (RestInside.exec (n := 487) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 485), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d8e) f263 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 488) (RestInside.out (n := 488) f264 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 489) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 488), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d94) f264 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 490) (RestInside.exec (n := 490) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 488), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d99) f265 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 491) (RestInside.out (n := 491) f266 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 492) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 491), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d9f) f266 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 493) (RestInside.exec (n := 493) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 491), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008da4) f267 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 494) (RestInside.out (n := 494) f268 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 495) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 494), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008daa) f268 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 496) (RestInside.exec (n := 496) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 494), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008daf) f269 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 497) (RestInside.out (n := 497) f270 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 498) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 497), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008db5) f270 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 499) (RestInside.exec (n := 499) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 497), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008dba) f271 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 500) (RestInside.out (n := 500) f272 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 501) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 500), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008dc0) f272 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 502) (RestInside.exec (n := 502) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 500), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008dc5) f273 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 503) (RestInside.out (n := 503) f274 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 504) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 503), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008dcb) f274 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 505) (RestInside.exec (n := 505) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 503), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008dd0) f275 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 506) (RestInside.out (n := 506) f276 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 507) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 506), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008dd6) f276 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 508) (RestInside.exec (n := 508) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 506), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ddb) f277 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 509) (RestInside.out (n := 509) f278 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 510) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 509), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008de1) f278 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 511) (RestInside.exec (n := 511) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 509), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008de6) f279 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l1087a5_14 code

theorem rest_l1087a5_12 [Bindings] (code : CodeMap) :
    Rest (n := 452) code lifted (codeRange 0x300087a5 bytes_l1087a5) [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 449), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]
      73 0x30008d0a bytes_l1087a5_12 b_l1087a5_12 := by
  have f240 : InstrSpec 0x30008d0a [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x62] (LoadPre 0x30008d0a (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x62)) s (0x30008d0a + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008d0a 6 13 (.sib 4 none 0 (.d8 0x62)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008d0a 6 13 (.sib 4 none 0 (.d8 0x62))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008d0a 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x62)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f241 : InstrSpec 0x30008d10 [0x44, 0x88, 0x6C, 0x28, 0x19] (StorePre 0x30008d10 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x19)) s (0x30008d10 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008d10 5 13 (.sib 0 (some 5) 0 (.d8 0x19)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008d10 5 13 (.sib 0 (some 5) 0 (.d8 0x19))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008d10 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x19)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f242 : InstrSpec 0x30008d15 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x61] (LoadPre 0x30008d15 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x61)) s (0x30008d15 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008d15 6 13 (.sib 4 none 0 (.d8 0x61)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008d15 6 13 (.sib 4 none 0 (.d8 0x61))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008d15 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x61)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f243 : InstrSpec 0x30008d1b [0x44, 0x88, 0x6C, 0x28, 0x1A] (StorePre 0x30008d1b 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1a)) s (0x30008d1b + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008d1b 5 13 (.sib 0 (some 5) 0 (.d8 0x1a)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008d1b 5 13 (.sib 0 (some 5) 0 (.d8 0x1a))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008d1b 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x1a)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f244 : InstrSpec 0x30008d20 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x60] (LoadPre 0x30008d20 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x60)) s (0x30008d20 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008d20 6 13 (.sib 4 none 0 (.d8 0x60)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008d20 6 13 (.sib 4 none 0 (.d8 0x60))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008d20 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x60)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f245 : InstrSpec 0x30008d26 [0x44, 0x88, 0x6C, 0x28, 0x1B] (StorePre 0x30008d26 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1b)) s (0x30008d26 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008d26 5 13 (.sib 0 (some 5) 0 (.d8 0x1b)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008d26 5 13 (.sib 0 (some 5) 0 (.d8 0x1b))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008d26 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x1b)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f246 : InstrSpec 0x30008d2b [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x5F] (LoadPre 0x30008d2b (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5f)) s (0x30008d2b + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008d2b 6 13 (.sib 4 none 0 (.d8 0x5f)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008d2b 6 13 (.sib 4 none 0 (.d8 0x5f))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008d2b 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x5f)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f247 : InstrSpec 0x30008d31 [0x44, 0x88, 0x6C, 0x28, 0x1C] (StorePre 0x30008d31 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1c)) s (0x30008d31 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008d31 5 13 (.sib 0 (some 5) 0 (.d8 0x1c)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008d31 5 13 (.sib 0 (some 5) 0 (.d8 0x1c))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008d31 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x1c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f248 : InstrSpec 0x30008d36 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x5E] (LoadPre 0x30008d36 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5e)) s (0x30008d36 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008d36 6 13 (.sib 4 none 0 (.d8 0x5e)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008d36 6 13 (.sib 4 none 0 (.d8 0x5e))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008d36 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x5e)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f249 : InstrSpec 0x30008d3c [0x44, 0x88, 0x6C, 0x28, 0x1D] (StorePre 0x30008d3c 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1d)) s (0x30008d3c + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008d3c 5 13 (.sib 0 (some 5) 0 (.d8 0x1d)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008d3c 5 13 (.sib 0 (some 5) 0 (.d8 0x1d))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008d3c 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x1d)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f250 : InstrSpec 0x30008d41 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x5D] (LoadPre 0x30008d41 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5d)) s (0x30008d41 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008d41 6 13 (.sib 4 none 0 (.d8 0x5d)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008d41 6 13 (.sib 4 none 0 (.d8 0x5d))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008d41 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x5d)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f251 : InstrSpec 0x30008d47 [0x44, 0x88, 0x6C, 0x28, 0x1E] (StorePre 0x30008d47 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1e)) s (0x30008d47 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008d47 5 13 (.sib 0 (some 5) 0 (.d8 0x1e)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008d47 5 13 (.sib 0 (some 5) 0 (.d8 0x1e))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008d47 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x1e)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f252 : InstrSpec 0x30008d4c [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x5C] (LoadPre 0x30008d4c (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s (0x30008d4c + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008d4c 6 13 (.sib 4 none 0 (.d8 0x5c)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008d4c 6 13 (.sib 4 none 0 (.d8 0x5c))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008d4c 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x5c)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f253 : InstrSpec 0x30008d52 [0x44, 0x88, 0x6C, 0x28, 0x1F] (StorePre 0x30008d52 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1f)) s (0x30008d52 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008d52 5 13 (.sib 0 (some 5) 0 (.d8 0x1f)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008d52 5 13 (.sib 0 (some 5) 0 (.d8 0x1f))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008d52 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x1f)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f254 : InstrSpec 0x30008d57 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x5B] (LoadPre 0x30008d57 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5b)) s (0x30008d57 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008d57 6 13 (.sib 4 none 0 (.d8 0x5b)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008d57 6 13 (.sib 4 none 0 (.d8 0x5b))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008d57 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x5b)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f255 : InstrSpec 0x30008d5d [0x44, 0x88, 0x6C, 0x28, 0x20] (StorePre 0x30008d5d 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x20)) s (0x30008d5d + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008d5d 5 13 (.sib 0 (some 5) 0 (.d8 0x20)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008d5d 5 13 (.sib 0 (some 5) 0 (.d8 0x20))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008d5d 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f256 : InstrSpec 0x30008d62 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x5A] (LoadPre 0x30008d62 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5a)) s (0x30008d62 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008d62 6 13 (.sib 4 none 0 (.d8 0x5a)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008d62 6 13 (.sib 4 none 0 (.d8 0x5a))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008d62 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x5a)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f257 : InstrSpec 0x30008d68 [0x44, 0x88, 0x6C, 0x28, 0x21] (StorePre 0x30008d68 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x21)) s (0x30008d68 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008d68 5 13 (.sib 0 (some 5) 0 (.d8 0x21)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008d68 5 13 (.sib 0 (some 5) 0 (.d8 0x21))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008d68 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x21)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f258 : InstrSpec 0x30008d6d [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x59] (LoadPre 0x30008d6d (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x59)) s (0x30008d6d + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008d6d 6 13 (.sib 4 none 0 (.d8 0x59)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008d6d 6 13 (.sib 4 none 0 (.d8 0x59))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008d6d 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x59)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f259 : InstrSpec 0x30008d73 [0x44, 0x88, 0x6C, 0x28, 0x22] (StorePre 0x30008d73 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x22)) s (0x30008d73 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008d73 5 13 (.sib 0 (some 5) 0 (.d8 0x22)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008d73 5 13 (.sib 0 (some 5) 0 (.d8 0x22))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008d73 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x22)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 452) (RestInside.out (n := 452) f240 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 453) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 452), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d10) f240 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 454) (RestInside.exec (n := 454) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 452), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d15) f241 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 455) (RestInside.out (n := 455) f242 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 456) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 455), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d1b) f242 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 457) (RestInside.exec (n := 457) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 455), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d20) f243 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 458) (RestInside.out (n := 458) f244 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 459) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 458), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d26) f244 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 460) (RestInside.exec (n := 460) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 458), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d2b) f245 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 461) (RestInside.out (n := 461) f246 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 462) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 461), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d31) f246 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 463) (RestInside.exec (n := 463) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 461), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d36) f247 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 464) (RestInside.out (n := 464) f248 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 465) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 464), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d3c) f248 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 466) (RestInside.exec (n := 466) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 464), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d41) f249 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 467) (RestInside.out (n := 467) f250 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 468) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 467), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d47) f250 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 469) (RestInside.exec (n := 469) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 467), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d4c) f251 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 470) (RestInside.out (n := 470) f252 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 471) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 470), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d52) f252 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 472) (RestInside.exec (n := 472) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 470), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d57) f253 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 473) (RestInside.out (n := 473) f254 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 474) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 473), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d5d) f254 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 475) (RestInside.exec (n := 475) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 473), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d62) f255 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 476) (RestInside.out (n := 476) f256 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 477) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 476), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d68) f256 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 478) (RestInside.exec (n := 478) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 476), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d6d) f257 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 479) (RestInside.out (n := 479) f258 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 480) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 479), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d73) f258 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 481) (RestInside.exec (n := 481) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 479), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d78) f259 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l1087a5_13 code

theorem rest_l1087a5_11 [Bindings] (code : CodeMap) :
    Rest (n := 422) code lifted (codeRange 0x300087a5 bytes_l1087a5) [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 419), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]
      93 0x30008c96 bytes_l1087a5_11 b_l1087a5_11 := by
  have f220 : InstrSpec 0x30008c96 [0x44, 0x0F, 0xB6, 0xAC, 0x24, 0x88, 0x00, 0x00, 0x00] (LoadPre 0x30008c96 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x30008c96 + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x30008c96 9 13 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008c96 9 13 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008c96 0x44 (by decide) 5 (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f221 : InstrSpec 0x30008c9f [0x44, 0x88, 0x6C, 0x28, 0x0F] (StorePre 0x30008c9f 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xf)) s (0x30008c9f + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008c9f 5 13 (.sib 0 (some 5) 0 (.d8 0xf)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008c9f 5 13 (.sib 0 (some 5) 0 (.d8 0xf))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008c9f 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0xf)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f222 : InstrSpec 0x30008ca4 [0x44, 0x0F, 0xB6, 0xAC, 0x24, 0x90, 0x00, 0x00, 0x00] (LoadPre 0x30008ca4 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s (0x30008ca4 + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x30008ca4 9 13 (.sib 4 none 0 (.d32 0x90)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008ca4 9 13 (.sib 4 none 0 (.d32 0x90))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008ca4 0x44 (by decide) 5 (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f223 : InstrSpec 0x30008cad [0x44, 0x88, 0x6C, 0x28, 0x10] (StorePre 0x30008cad 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x10)) s (0x30008cad + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008cad 5 13 (.sib 0 (some 5) 0 (.d8 0x10)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008cad 5 13 (.sib 0 (some 5) 0 (.d8 0x10))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008cad 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f224 : InstrSpec 0x30008cb2 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x6A] (LoadPre 0x30008cb2 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6a)) s (0x30008cb2 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008cb2 6 13 (.sib 4 none 0 (.d8 0x6a)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008cb2 6 13 (.sib 4 none 0 (.d8 0x6a))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008cb2 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x6a)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f225 : InstrSpec 0x30008cb8 [0x44, 0x88, 0x6C, 0x28, 0x11] (StorePre 0x30008cb8 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x11)) s (0x30008cb8 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008cb8 5 13 (.sib 0 (some 5) 0 (.d8 0x11)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008cb8 5 13 (.sib 0 (some 5) 0 (.d8 0x11))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008cb8 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x11)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f226 : InstrSpec 0x30008cbd [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x69] (LoadPre 0x30008cbd (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x69)) s (0x30008cbd + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008cbd 6 13 (.sib 4 none 0 (.d8 0x69)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008cbd 6 13 (.sib 4 none 0 (.d8 0x69))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008cbd 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x69)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f227 : InstrSpec 0x30008cc3 [0x44, 0x88, 0x6C, 0x28, 0x12] (StorePre 0x30008cc3 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x12)) s (0x30008cc3 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008cc3 5 13 (.sib 0 (some 5) 0 (.d8 0x12)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008cc3 5 13 (.sib 0 (some 5) 0 (.d8 0x12))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008cc3 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x12)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f228 : InstrSpec 0x30008cc8 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x68] (LoadPre 0x30008cc8 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x68)) s (0x30008cc8 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008cc8 6 13 (.sib 4 none 0 (.d8 0x68)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008cc8 6 13 (.sib 4 none 0 (.d8 0x68))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008cc8 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x68)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f229 : InstrSpec 0x30008cce [0x44, 0x88, 0x6C, 0x28, 0x13] (StorePre 0x30008cce 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x13)) s (0x30008cce + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008cce 5 13 (.sib 0 (some 5) 0 (.d8 0x13)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008cce 5 13 (.sib 0 (some 5) 0 (.d8 0x13))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008cce 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x13)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f230 : InstrSpec 0x30008cd3 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x67] (LoadPre 0x30008cd3 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x67)) s (0x30008cd3 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008cd3 6 13 (.sib 4 none 0 (.d8 0x67)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008cd3 6 13 (.sib 4 none 0 (.d8 0x67))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008cd3 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x67)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f231 : InstrSpec 0x30008cd9 [0x44, 0x88, 0x6C, 0x28, 0x14] (StorePre 0x30008cd9 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x14)) s (0x30008cd9 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008cd9 5 13 (.sib 0 (some 5) 0 (.d8 0x14)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008cd9 5 13 (.sib 0 (some 5) 0 (.d8 0x14))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008cd9 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x14)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f232 : InstrSpec 0x30008cde [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x66] (LoadPre 0x30008cde (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x66)) s (0x30008cde + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008cde 6 13 (.sib 4 none 0 (.d8 0x66)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008cde 6 13 (.sib 4 none 0 (.d8 0x66))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008cde 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x66)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f233 : InstrSpec 0x30008ce4 [0x44, 0x88, 0x6C, 0x28, 0x15] (StorePre 0x30008ce4 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x15)) s (0x30008ce4 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008ce4 5 13 (.sib 0 (some 5) 0 (.d8 0x15)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008ce4 5 13 (.sib 0 (some 5) 0 (.d8 0x15))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008ce4 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x15)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f234 : InstrSpec 0x30008ce9 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x65] (LoadPre 0x30008ce9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x65)) s (0x30008ce9 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008ce9 6 13 (.sib 4 none 0 (.d8 0x65)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008ce9 6 13 (.sib 4 none 0 (.d8 0x65))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008ce9 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x65)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f235 : InstrSpec 0x30008cef [0x44, 0x88, 0x6C, 0x28, 0x16] (StorePre 0x30008cef 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x16)) s (0x30008cef + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008cef 5 13 (.sib 0 (some 5) 0 (.d8 0x16)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008cef 5 13 (.sib 0 (some 5) 0 (.d8 0x16))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008cef 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x16)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f236 : InstrSpec 0x30008cf4 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x64] (LoadPre 0x30008cf4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x64)) s (0x30008cf4 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008cf4 6 13 (.sib 4 none 0 (.d8 0x64)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008cf4 6 13 (.sib 4 none 0 (.d8 0x64))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008cf4 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x64)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f237 : InstrSpec 0x30008cfa [0x44, 0x88, 0x6C, 0x28, 0x17] (StorePre 0x30008cfa 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x17)) s (0x30008cfa + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008cfa 5 13 (.sib 0 (some 5) 0 (.d8 0x17)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008cfa 5 13 (.sib 0 (some 5) 0 (.d8 0x17))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008cfa 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x17)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f238 : InstrSpec 0x30008cff [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x63] (LoadPre 0x30008cff (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x63)) s (0x30008cff + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008cff 6 13 (.sib 4 none 0 (.d8 0x63)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008cff 6 13 (.sib 4 none 0 (.d8 0x63))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008cff 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x63)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f239 : InstrSpec 0x30008d05 [0x44, 0x88, 0x6C, 0x28, 0x18] (StorePre 0x30008d05 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x18)) s (0x30008d05 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008d05 5 13 (.sib 0 (some 5) 0 (.d8 0x18)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008d05 5 13 (.sib 0 (some 5) 0 (.d8 0x18))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008d05 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 422) (RestInside.out (n := 422) f220 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 423) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 422), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c9f) f220 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 424) (RestInside.exec (n := 424) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 422), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ca4) f221 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 425) (RestInside.out (n := 425) f222 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 426) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 425), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008cad) f222 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 427) (RestInside.exec (n := 427) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 425), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008cb2) f223 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 428) (RestInside.out (n := 428) f224 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 429) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 428), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008cb8) f224 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 430) (RestInside.exec (n := 430) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 428), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008cbd) f225 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 431) (RestInside.out (n := 431) f226 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 432) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 431), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008cc3) f226 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 433) (RestInside.exec (n := 433) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 431), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008cc8) f227 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 434) (RestInside.out (n := 434) f228 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 435) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 434), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008cce) f228 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 436) (RestInside.exec (n := 436) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 434), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008cd3) f229 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 437) (RestInside.out (n := 437) f230 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 438) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 437), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008cd9) f230 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 439) (RestInside.exec (n := 439) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 437), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008cde) f231 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 440) (RestInside.out (n := 440) f232 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 441) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 440), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ce4) f232 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 442) (RestInside.exec (n := 442) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 440), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ce9) f233 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 443) (RestInside.out (n := 443) f234 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 444) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 443), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008cef) f234 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 445) (RestInside.exec (n := 445) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 443), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008cf4) f235 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 446) (RestInside.out (n := 446) f236 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 447) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 446), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008cfa) f236 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 448) (RestInside.exec (n := 448) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 446), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008cff) f237 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 449) (RestInside.out (n := 449) f238 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 450) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 449), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d05) f238 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 451) (RestInside.exec (n := 451) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 449), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008d0a) f239 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l1087a5_12 code

theorem rest_l1087a5_10 [Bindings] (code : CodeMap) :
    Rest (n := 392) code lifted (codeRange 0x300087a5 bytes_l1087a5) [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 389), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]
      113 0x30008c25 bytes_l1087a5_10 b_l1087a5_10 := by
  have f200 : InstrSpec 0x30008c25 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x72] (LoadPre 0x30008c25 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x72)) s (0x30008c25 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008c25 6 13 (.sib 4 none 0 (.d8 0x72)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008c25 6 13 (.sib 4 none 0 (.d8 0x72))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008c25 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x72)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f201 : InstrSpec 0x30008c2b [0x44, 0x88, 0x6C, 0x28, 0x05] (StorePre 0x30008c2b 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x5)) s (0x30008c2b + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008c2b 5 13 (.sib 0 (some 5) 0 (.d8 0x5)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008c2b 5 13 (.sib 0 (some 5) 0 (.d8 0x5))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008c2b 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x5)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f202 : InstrSpec 0x30008c30 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x71] (LoadPre 0x30008c30 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x71)) s (0x30008c30 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008c30 6 13 (.sib 4 none 0 (.d8 0x71)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008c30 6 13 (.sib 4 none 0 (.d8 0x71))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008c30 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x71)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f203 : InstrSpec 0x30008c36 [0x44, 0x88, 0x6C, 0x28, 0x06] (StorePre 0x30008c36 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x6)) s (0x30008c36 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008c36 5 13 (.sib 0 (some 5) 0 (.d8 0x6)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008c36 5 13 (.sib 0 (some 5) 0 (.d8 0x6))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008c36 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x6)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f204 : InstrSpec 0x30008c3b [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x70] (LoadPre 0x30008c3b (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s (0x30008c3b + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008c3b 6 13 (.sib 4 none 0 (.d8 0x70)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008c3b 6 13 (.sib 4 none 0 (.d8 0x70))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008c3b 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x70)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f205 : InstrSpec 0x30008c41 [0x44, 0x88, 0x6C, 0x28, 0x07] (StorePre 0x30008c41 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x7)) s (0x30008c41 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008c41 5 13 (.sib 0 (some 5) 0 (.d8 0x7)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008c41 5 13 (.sib 0 (some 5) 0 (.d8 0x7))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008c41 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x7)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f206 : InstrSpec 0x30008c46 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x6F] (LoadPre 0x30008c46 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6f)) s (0x30008c46 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008c46 6 13 (.sib 4 none 0 (.d8 0x6f)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008c46 6 13 (.sib 4 none 0 (.d8 0x6f))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008c46 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x6f)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f207 : InstrSpec 0x30008c4c [0x44, 0x88, 0x6C, 0x28, 0x08] (StorePre 0x30008c4c 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x8)) s (0x30008c4c + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008c4c 5 13 (.sib 0 (some 5) 0 (.d8 0x8)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008c4c 5 13 (.sib 0 (some 5) 0 (.d8 0x8))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008c4c 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f208 : InstrSpec 0x30008c51 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x6E] (LoadPre 0x30008c51 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6e)) s (0x30008c51 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008c51 6 13 (.sib 4 none 0 (.d8 0x6e)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008c51 6 13 (.sib 4 none 0 (.d8 0x6e))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008c51 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x6e)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f209 : InstrSpec 0x30008c57 [0x44, 0x88, 0x6C, 0x28, 0x09] (StorePre 0x30008c57 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x9)) s (0x30008c57 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008c57 5 13 (.sib 0 (some 5) 0 (.d8 0x9)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008c57 5 13 (.sib 0 (some 5) 0 (.d8 0x9))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008c57 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x9)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f210 : InstrSpec 0x30008c5c [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x6D] (LoadPre 0x30008c5c (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6d)) s (0x30008c5c + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008c5c 6 13 (.sib 4 none 0 (.d8 0x6d)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008c5c 6 13 (.sib 4 none 0 (.d8 0x6d))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008c5c 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x6d)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f211 : InstrSpec 0x30008c62 [0x44, 0x88, 0x6C, 0x28, 0x0A] (StorePre 0x30008c62 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xa)) s (0x30008c62 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008c62 5 13 (.sib 0 (some 5) 0 (.d8 0xa)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008c62 5 13 (.sib 0 (some 5) 0 (.d8 0xa))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008c62 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0xa)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f212 : InstrSpec 0x30008c67 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x6C] (LoadPre 0x30008c67 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6c)) s (0x30008c67 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008c67 6 13 (.sib 4 none 0 (.d8 0x6c)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008c67 6 13 (.sib 4 none 0 (.d8 0x6c))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008c67 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x6c)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f213 : InstrSpec 0x30008c6d [0x44, 0x88, 0x6C, 0x28, 0x0B] (StorePre 0x30008c6d 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xb)) s (0x30008c6d + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008c6d 5 13 (.sib 0 (some 5) 0 (.d8 0xb)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008c6d 5 13 (.sib 0 (some 5) 0 (.d8 0xb))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008c6d 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0xb)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f214 : InstrSpec 0x30008c72 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x6B] (LoadPre 0x30008c72 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6b)) s (0x30008c72 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008c72 6 13 (.sib 4 none 0 (.d8 0x6b)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008c72 6 13 (.sib 4 none 0 (.d8 0x6b))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008c72 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x6b)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f215 : InstrSpec 0x30008c78 [0x44, 0x88, 0x6C, 0x28, 0x0C] (StorePre 0x30008c78 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xc)) s (0x30008c78 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008c78 5 13 (.sib 0 (some 5) 0 (.d8 0xc)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008c78 5 13 (.sib 0 (some 5) 0 (.d8 0xc))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008c78 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0xc)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f216 : InstrSpec 0x30008c7d [0x44, 0x0F, 0xB6, 0xAC, 0x24, 0x80, 0x00, 0x00, 0x00] (LoadPre 0x30008c7d (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x30008c7d + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x30008c7d 9 13 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008c7d 9 13 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008c7d 0x44 (by decide) 5 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f217 : InstrSpec 0x30008c86 [0x44, 0x88, 0x6C, 0x28, 0x0D] (StorePre 0x30008c86 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xd)) s (0x30008c86 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008c86 5 13 (.sib 0 (some 5) 0 (.d8 0xd)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008c86 5 13 (.sib 0 (some 5) 0 (.d8 0xd))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008c86 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0xd)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f218 : InstrSpec 0x30008c8b [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x78] (LoadPre 0x30008c8b (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x30008c8b + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008c8b 6 13 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008c8b 6 13 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008c8b 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f219 : InstrSpec 0x30008c91 [0x44, 0x88, 0x6C, 0x28, 0x0E] (StorePre 0x30008c91 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xe)) s (0x30008c91 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008c91 5 13 (.sib 0 (some 5) 0 (.d8 0xe)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008c91 5 13 (.sib 0 (some 5) 0 (.d8 0xe))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008c91 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0xe)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 392) (RestInside.out (n := 392) f200 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 393) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 392), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c2b) f200 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 394) (RestInside.exec (n := 394) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 392), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c30) f201 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 395) (RestInside.out (n := 395) f202 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 396) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 395), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c36) f202 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 397) (RestInside.exec (n := 397) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 395), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c3b) f203 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 398) (RestInside.out (n := 398) f204 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 399) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 398), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c41) f204 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 400) (RestInside.exec (n := 400) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 398), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c46) f205 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 401) (RestInside.out (n := 401) f206 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 402) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 401), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c4c) f206 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 403) (RestInside.exec (n := 403) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 401), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c51) f207 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 404) (RestInside.out (n := 404) f208 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 405) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 404), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c57) f208 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 406) (RestInside.exec (n := 406) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 404), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c5c) f209 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 407) (RestInside.out (n := 407) f210 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 408) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 407), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c62) f210 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 409) (RestInside.exec (n := 409) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 407), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c67) f211 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 410) (RestInside.out (n := 410) f212 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 411) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 410), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c6d) f212 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 412) (RestInside.exec (n := 412) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 410), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c72) f213 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 413) (RestInside.out (n := 413) f214 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 414) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 413), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c78) f214 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 415) (RestInside.exec (n := 415) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 413), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c7d) f215 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 416) (RestInside.out (n := 416) f216 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 417) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 416), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c86) f216 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 418) (RestInside.exec (n := 418) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 416), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c8b) f217 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 419) (RestInside.out (n := 419) f218 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 420) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 419), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c91) f218 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 421) (RestInside.exec (n := 421) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 419), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c96) f219 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l1087a5_11 code

theorem rest_l1087a5_9 [Bindings] (code : CodeMap) :
    Rest (n := 357) code lifted (codeRange 0x300087a5 bytes_l1087a5) [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 102), (8, 355), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]
      133 0x30008bb0 bytes_l1087a5_9 b_l1087a5_9 := by
  have f180 : InstrSpec 0x30008bb0 [0x44, 0x32, 0x44, 0x28, 0x3B] (LoadPre 0x30008bb0 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3b)) s (0x30008bb0 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x30008bb0 5 8 (.sib 0 (some 5) 0 (.d8 0x3b)))
      [.gpr 8, .gpr 0, .gpr 5] [] [.reg 8, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008bb0 5 8 (.sib 0 (some 5) 0 (.d8 0x3b))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008bb0 0x44 (by decide) 0 (.sib 0 (some 5) 0 (.d8 0x3b)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f181 : InstrSpec 0x30008bb5 [0x0F, 0xB6, 0xBC, 0x24, 0xD4, 0x00, 0x00, 0x00] (LoadPre 0x30008bb5 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd4)) s (0x30008bb5 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008bb5 8 7 (.sib 4 none 0 (.d32 0xd4)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (movzxR32M8Effect_footprint 0x30008bb5 8 7 (.sib 4 none 0 (.d32 0xd4))).toInstrSpec (movzx_r32_m8_effect_step 0x30008bb5 7 (.sib 4 none 0 (.d32 0xd4)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f182 : InstrSpec 0x30008bbd [0x40, 0x32, 0x7C, 0x28, 0x3C] (LoadPre 0x30008bbd (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3c)) s (0x30008bbd + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x30008bbd 5 7 (.sib 0 (some 5) 0 (.d8 0x3c)))
      [.gpr 7, .gpr 0, .gpr 5] [] [.reg 7, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008bbd 5 7 (.sib 0 (some 5) 0 (.d8 0x3c))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008bbd 0x40 (by decide) 7 (.sib 0 (some 5) 0 (.d8 0x3c)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f183 : InstrSpec 0x30008bc2 [0x0F, 0xB6, 0xB4, 0x24, 0xD5, 0x00, 0x00, 0x00] (LoadPre 0x30008bc2 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd5)) s (0x30008bc2 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008bc2 8 6 (.sib 4 none 0 (.d32 0xd5)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x30008bc2 8 6 (.sib 4 none 0 (.d32 0xd5))).toInstrSpec (movzx_r32_m8_effect_step 0x30008bc2 6 (.sib 4 none 0 (.d32 0xd5)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f184 : InstrSpec 0x30008bca [0x40, 0x32, 0x74, 0x28, 0x3D] (LoadPre 0x30008bca (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3d)) s (0x30008bca + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x30008bca 5 6 (.sib 0 (some 5) 0 (.d8 0x3d)))
      [.gpr 6, .gpr 0, .gpr 5] [] [.reg 6, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008bca 5 6 (.sib 0 (some 5) 0 (.d8 0x3d))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008bca 0x40 (by decide) 6 (.sib 0 (some 5) 0 (.d8 0x3d)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f185 : InstrSpec 0x30008bcf [0x0F, 0xB6, 0x94, 0x24, 0xD6, 0x00, 0x00, 0x00] (LoadPre 0x30008bcf (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd6)) s (0x30008bcf + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008bcf 8 2 (.sib 4 none 0 (.d32 0xd6)))
      [.gpr 4] [] [.reg 2, .rip] :=
    (movzxR32M8Effect_footprint 0x30008bcf 8 2 (.sib 4 none 0 (.d32 0xd6))).toInstrSpec (movzx_r32_m8_effect_step 0x30008bcf 2 (.sib 4 none 0 (.d32 0xd6)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f186 : InstrSpec 0x30008bd7 [0x32, 0x54, 0x28, 0x3E] (LoadPre 0x30008bd7 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3e)) s (0x30008bd7 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008bd7 4 2 (.sib 0 (some 5) 0 (.d8 0x3e)))
      [.gpr 2, .gpr 0, .gpr 5] [] [.reg 2, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008bd7 4 2 (.sib 0 (some 5) 0 (.d8 0x3e))).toInstrSpec (xor_r8_m8_effect_step 0x30008bd7 2 (by decide) (.sib 0 (some 5) 0 (.d8 0x3e)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f187 : InstrSpec 0x30008bdb [0x0F, 0xB6, 0x8C, 0x24, 0xD7, 0x00, 0x00, 0x00] (LoadPre 0x30008bdb (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd7)) s (0x30008bdb + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008bdb 8 1 (.sib 4 none 0 (.d32 0xd7)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008bdb 8 1 (.sib 4 none 0 (.d32 0xd7))).toInstrSpec (movzx_r32_m8_effect_step 0x30008bdb 1 (.sib 4 none 0 (.d32 0xd7)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f188 : InstrSpec 0x30008be3 [0x32, 0x4C, 0x28, 0x3F] (LoadPre 0x30008be3 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3f)) s (0x30008be3 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008be3 4 1 (.sib 0 (some 5) 0 (.d8 0x3f)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008be3 4 1 (.sib 0 (some 5) 0 (.d8 0x3f))).toInstrSpec (xor_r8_m8_effect_step 0x30008be3 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x3f)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f189 : InstrSpec 0x30008be7 [0x48, 0x8B, 0x84, 0x24, 0xD8, 0x00, 0x00, 0x00] (LoadPre 0x30008be7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd8)) s (0x30008be7 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30008be7 0 (.sib 4 none 0 (.d32 0xd8)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30008be7 0 (.sib 4 none 0 (.d32 0xd8))).toInstrSpec (mov_r64_m64_effect_step 0x30008be7 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0xd8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f190 : InstrSpec 0x30008bef [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x77] (LoadPre 0x30008bef (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x77)) s (0x30008bef + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008bef 6 13 (.sib 4 none 0 (.d8 0x77)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008bef 6 13 (.sib 4 none 0 (.d8 0x77))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008bef 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x77)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f191 : InstrSpec 0x30008bf5 [0x44, 0x88, 0x2C, 0x28] (StorePre 0x30008bf5 4 (fun s => AddrMode.addr (.sib 0 (some 5) 0 .none) s (0x30008bf5 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008bf5 4 13 (.sib 0 (some 5) 0 .none))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008bf5 4 13 (.sib 0 (some 5) 0 .none)).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008bf5 0x44 (by decide) 5 (.sib 0 (some 5) 0 .none) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f192 : InstrSpec 0x30008bf9 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x76] (LoadPre 0x30008bf9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x76)) s (0x30008bf9 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008bf9 6 13 (.sib 4 none 0 (.d8 0x76)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008bf9 6 13 (.sib 4 none 0 (.d8 0x76))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008bf9 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x76)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f193 : InstrSpec 0x30008bff [0x44, 0x88, 0x6C, 0x28, 0x01] (StorePre 0x30008bff 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1)) s (0x30008bff + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008bff 5 13 (.sib 0 (some 5) 0 (.d8 0x1)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008bff 5 13 (.sib 0 (some 5) 0 (.d8 0x1))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008bff 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x1)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f194 : InstrSpec 0x30008c04 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x75] (LoadPre 0x30008c04 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x75)) s (0x30008c04 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008c04 6 13 (.sib 4 none 0 (.d8 0x75)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008c04 6 13 (.sib 4 none 0 (.d8 0x75))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008c04 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x75)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f195 : InstrSpec 0x30008c0a [0x44, 0x88, 0x6C, 0x28, 0x02] (StorePre 0x30008c0a 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2)) s (0x30008c0a + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008c0a 5 13 (.sib 0 (some 5) 0 (.d8 0x2)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008c0a 5 13 (.sib 0 (some 5) 0 (.d8 0x2))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008c0a 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x2)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f196 : InstrSpec 0x30008c0f [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x74] (LoadPre 0x30008c0f (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x74)) s (0x30008c0f + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008c0f 6 13 (.sib 4 none 0 (.d8 0x74)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008c0f 6 13 (.sib 4 none 0 (.d8 0x74))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008c0f 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x74)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f197 : InstrSpec 0x30008c15 [0x44, 0x88, 0x6C, 0x28, 0x03] (StorePre 0x30008c15 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3)) s (0x30008c15 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008c15 5 13 (.sib 0 (some 5) 0 (.d8 0x3)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008c15 5 13 (.sib 0 (some 5) 0 (.d8 0x3))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008c15 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x3)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f198 : InstrSpec 0x30008c1a [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x73] (LoadPre 0x30008c1a (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x73)) s (0x30008c1a + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30008c1a 6 13 (.sib 4 none 0 (.d8 0x73)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x30008c1a 6 13 (.sib 4 none 0 (.d8 0x73))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008c1a 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x73)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f199 : InstrSpec 0x30008c20 [0x44, 0x88, 0x6C, 0x28, 0x04] (StorePre 0x30008c20 5 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x4)) s (0x30008c20 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008c20 5 13 (.sib 0 (some 5) 0 (.d8 0x4)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008c20 5 13 (.sib 0 (some 5) 0 (.d8 0x4))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008c20 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0x4)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 357) (RestInside.out (n := 357) f180 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 358) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 102), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008bb5) f180 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 359) (RestInside.out (n := 359) f181 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 360) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 359), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008bbd) f181 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 361) (RestInside.out (n := 361) f182 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 362) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008bc2) f182 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 363) (RestInside.out (n := 363) f183 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 364) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 363), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008bca) f183 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 365) (RestInside.out (n := 365) f184 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 366) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008bcf) f184 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 367) (RestInside.out (n := 367) f185 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 368) (ρ' := [(0, 91), (1, 324), (2, 367), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008bd7) f185 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 369) (RestInside.out (n := 369) f186 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 370) (ρ' := [(0, 91), (1, 324), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008bdb) f186 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 371) (RestInside.out (n := 371) f187 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 372) (ρ' := [(0, 91), (1, 371), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008be3) f187 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 373) (RestInside.out (n := 373) f188 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 374) (ρ' := [(0, 91), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008be7) f188 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 375) (RestInside.out (n := 375) f189 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 376) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008bef) f189 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 377) (RestInside.out (n := 377) f190 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 378) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 377), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008bf5) f190 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 379) (RestInside.exec (n := 379) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 377), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008bf9) f191 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 380) (RestInside.out (n := 380) f192 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 381) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 380), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008bff) f192 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 382) (RestInside.exec (n := 382) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 380), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c04) f193 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 383) (RestInside.out (n := 383) f194 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 384) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 383), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c0a) f194 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 385) (RestInside.exec (n := 385) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 383), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c0f) f195 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 386) (RestInside.out (n := 386) f196 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 387) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 386), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c15) f196 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 388) (RestInside.exec (n := 388) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 386), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c1a) f197 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 389) (RestInside.out (n := 389) f198 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 390) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 389), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c20) f198 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 391) (RestInside.exec (n := 391) (ρ' := [(0, 375), (1, 373), (2, 369), (3, 341), (4, 4), (5, 5), (6, 365), (7, 361), (8, 357), (9, 353), (10, 349), (11, 345), (12, 329), (13, 389), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008c25) f199 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l1087a5_10 code

theorem rest_l1087a5_8 [Bindings] (code : CodeMap) :
    Rest (n := 319) code lifted (codeRange 0x300087a5 bytes_l1087a5) [(0, 91), (1, 317), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]
      153 0x30008b2f bytes_l1087a5_8 b_l1087a5_8 := by
  have f160 : InstrSpec 0x30008b2f [0x32, 0x4C, 0x28, 0x32] (LoadPre 0x30008b2f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x32)) s (0x30008b2f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008b2f 4 1 (.sib 0 (some 5) 0 (.d8 0x32)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008b2f 4 1 (.sib 0 (some 5) 0 (.d8 0x32))).toInstrSpec (xor_r8_m8_effect_step 0x30008b2f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x32)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f161 : InstrSpec 0x30008b33 [0x88, 0x4C, 0x24, 0x49] (StorePre 0x30008b33 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x49)) s (0x30008b33 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008b33 4 1 (.sib 4 none 0 (.d8 0x49)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008b33 4 1 (.sib 4 none 0 (.d8 0x49))).toInstrSpec (mov_m8_r8_effect_step 0x30008b33 1 (by decide) (.sib 4 none 0 (.d8 0x49)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f162 : InstrSpec 0x30008b37 [0x0F, 0xB6, 0x8C, 0x24, 0xCB, 0x00, 0x00, 0x00] (LoadPre 0x30008b37 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xcb)) s (0x30008b37 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008b37 8 1 (.sib 4 none 0 (.d32 0xcb)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008b37 8 1 (.sib 4 none 0 (.d32 0xcb))).toInstrSpec (movzx_r32_m8_effect_step 0x30008b37 1 (.sib 4 none 0 (.d32 0xcb)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f163 : InstrSpec 0x30008b3f [0x32, 0x4C, 0x28, 0x33] (LoadPre 0x30008b3f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x33)) s (0x30008b3f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008b3f 4 1 (.sib 0 (some 5) 0 (.d8 0x33)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008b3f 4 1 (.sib 0 (some 5) 0 (.d8 0x33))).toInstrSpec (xor_r8_m8_effect_step 0x30008b3f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x33)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f164 : InstrSpec 0x30008b43 [0x88, 0x4C, 0x24, 0x48] (StorePre 0x30008b43 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s (0x30008b43 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008b43 4 1 (.sib 4 none 0 (.d8 0x48)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008b43 4 1 (.sib 4 none 0 (.d8 0x48))).toInstrSpec (mov_m8_r8_effect_step 0x30008b43 1 (by decide) (.sib 4 none 0 (.d8 0x48)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f165 : InstrSpec 0x30008b47 [0x44, 0x0F, 0xB6, 0xA4, 0x24, 0xCC, 0x00, 0x00, 0x00] (LoadPre 0x30008b47 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xcc)) s (0x30008b47 + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x30008b47 9 12 (.sib 4 none 0 (.d32 0xcc)))
      [.gpr 4] [] [.reg 12, .rip] :=
    (movzxR32M8Effect_footprint 0x30008b47 9 12 (.sib 4 none 0 (.d32 0xcc))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008b47 0x44 (by decide) 4 (.sib 4 none 0 (.d32 0xcc)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f166 : InstrSpec 0x30008b50 [0x44, 0x32, 0x64, 0x28, 0x34] (LoadPre 0x30008b50 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x34)) s (0x30008b50 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x30008b50 5 12 (.sib 0 (some 5) 0 (.d8 0x34)))
      [.gpr 12, .gpr 0, .gpr 5] [] [.reg 12, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008b50 5 12 (.sib 0 (some 5) 0 (.d8 0x34))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008b50 0x44 (by decide) 4 (.sib 0 (some 5) 0 (.d8 0x34)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f167 : InstrSpec 0x30008b55 [0x44, 0x0F, 0xB6, 0xBC, 0x24, 0xCD, 0x00, 0x00, 0x00] (LoadPre 0x30008b55 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xcd)) s (0x30008b55 + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x30008b55 9 15 (.sib 4 none 0 (.d32 0xcd)))
      [.gpr 4] [] [.reg 15, .rip] :=
    (movzxR32M8Effect_footprint 0x30008b55 9 15 (.sib 4 none 0 (.d32 0xcd))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008b55 0x44 (by decide) 7 (.sib 4 none 0 (.d32 0xcd)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f168 : InstrSpec 0x30008b5e [0x44, 0x32, 0x7C, 0x28, 0x35] (LoadPre 0x30008b5e (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x35)) s (0x30008b5e + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x30008b5e 5 15 (.sib 0 (some 5) 0 (.d8 0x35)))
      [.gpr 15, .gpr 0, .gpr 5] [] [.reg 15, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008b5e 5 15 (.sib 0 (some 5) 0 (.d8 0x35))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008b5e 0x44 (by decide) 7 (.sib 0 (some 5) 0 (.d8 0x35)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f169 : InstrSpec 0x30008b63 [0x44, 0x0F, 0xB6, 0xB4, 0x24, 0xCE, 0x00, 0x00, 0x00] (LoadPre 0x30008b63 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xce)) s (0x30008b63 + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x30008b63 9 14 (.sib 4 none 0 (.d32 0xce)))
      [.gpr 4] [] [.reg 14, .rip] :=
    (movzxR32M8Effect_footprint 0x30008b63 9 14 (.sib 4 none 0 (.d32 0xce))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008b63 0x44 (by decide) 6 (.sib 4 none 0 (.d32 0xce)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f170 : InstrSpec 0x30008b6c [0x44, 0x32, 0x74, 0x28, 0x36] (LoadPre 0x30008b6c (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x36)) s (0x30008b6c + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x30008b6c 5 14 (.sib 0 (some 5) 0 (.d8 0x36)))
      [.gpr 14, .gpr 0, .gpr 5] [] [.reg 14, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008b6c 5 14 (.sib 0 (some 5) 0 (.d8 0x36))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008b6c 0x44 (by decide) 6 (.sib 0 (some 5) 0 (.d8 0x36)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f171 : InstrSpec 0x30008b71 [0x0F, 0xB6, 0x9C, 0x24, 0xCF, 0x00, 0x00, 0x00] (LoadPre 0x30008b71 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xcf)) s (0x30008b71 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008b71 8 3 (.sib 4 none 0 (.d32 0xcf)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (movzxR32M8Effect_footprint 0x30008b71 8 3 (.sib 4 none 0 (.d32 0xcf))).toInstrSpec (movzx_r32_m8_effect_step 0x30008b71 3 (.sib 4 none 0 (.d32 0xcf)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f172 : InstrSpec 0x30008b79 [0x32, 0x5C, 0x28, 0x37] (LoadPre 0x30008b79 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x37)) s (0x30008b79 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008b79 4 3 (.sib 0 (some 5) 0 (.d8 0x37)))
      [.gpr 3, .gpr 0, .gpr 5] [] [.reg 3, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008b79 4 3 (.sib 0 (some 5) 0 (.d8 0x37))).toInstrSpec (xor_r8_m8_effect_step 0x30008b79 3 (by decide) (.sib 0 (some 5) 0 (.d8 0x37)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f173 : InstrSpec 0x30008b7d [0x44, 0x0F, 0xB6, 0x9C, 0x24, 0xD0, 0x00, 0x00, 0x00] (LoadPre 0x30008b7d (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd0)) s (0x30008b7d + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x30008b7d 9 11 (.sib 4 none 0 (.d32 0xd0)))
      [.gpr 4] [] [.reg 11, .rip] :=
    (movzxR32M8Effect_footprint 0x30008b7d 9 11 (.sib 4 none 0 (.d32 0xd0))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008b7d 0x44 (by decide) 3 (.sib 4 none 0 (.d32 0xd0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f174 : InstrSpec 0x30008b86 [0x44, 0x32, 0x5C, 0x28, 0x38] (LoadPre 0x30008b86 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x38)) s (0x30008b86 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x30008b86 5 11 (.sib 0 (some 5) 0 (.d8 0x38)))
      [.gpr 11, .gpr 0, .gpr 5] [] [.reg 11, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008b86 5 11 (.sib 0 (some 5) 0 (.d8 0x38))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008b86 0x44 (by decide) 3 (.sib 0 (some 5) 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f175 : InstrSpec 0x30008b8b [0x44, 0x0F, 0xB6, 0x94, 0x24, 0xD1, 0x00, 0x00, 0x00] (LoadPre 0x30008b8b (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd1)) s (0x30008b8b + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x30008b8b 9 10 (.sib 4 none 0 (.d32 0xd1)))
      [.gpr 4] [] [.reg 10, .rip] :=
    (movzxR32M8Effect_footprint 0x30008b8b 9 10 (.sib 4 none 0 (.d32 0xd1))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008b8b 0x44 (by decide) 2 (.sib 4 none 0 (.d32 0xd1)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f176 : InstrSpec 0x30008b94 [0x44, 0x32, 0x54, 0x28, 0x39] (LoadPre 0x30008b94 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x39)) s (0x30008b94 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x30008b94 5 10 (.sib 0 (some 5) 0 (.d8 0x39)))
      [.gpr 10, .gpr 0, .gpr 5] [] [.reg 10, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008b94 5 10 (.sib 0 (some 5) 0 (.d8 0x39))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008b94 0x44 (by decide) 2 (.sib 0 (some 5) 0 (.d8 0x39)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f177 : InstrSpec 0x30008b99 [0x44, 0x0F, 0xB6, 0x8C, 0x24, 0xD2, 0x00, 0x00, 0x00] (LoadPre 0x30008b99 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd2)) s (0x30008b99 + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x30008b99 9 9 (.sib 4 none 0 (.d32 0xd2)))
      [.gpr 4] [] [.reg 9, .rip] :=
    (movzxR32M8Effect_footprint 0x30008b99 9 9 (.sib 4 none 0 (.d32 0xd2))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008b99 0x44 (by decide) 1 (.sib 4 none 0 (.d32 0xd2)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f178 : InstrSpec 0x30008ba2 [0x44, 0x32, 0x4C, 0x28, 0x3A] (LoadPre 0x30008ba2 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3a)) s (0x30008ba2 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x30008ba2 5 9 (.sib 0 (some 5) 0 (.d8 0x3a)))
      [.gpr 9, .gpr 0, .gpr 5] [] [.reg 9, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008ba2 5 9 (.sib 0 (some 5) 0 (.d8 0x3a))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008ba2 0x44 (by decide) 1 (.sib 0 (some 5) 0 (.d8 0x3a)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f179 : InstrSpec 0x30008ba7 [0x44, 0x0F, 0xB6, 0x84, 0x24, 0xD3, 0x00, 0x00, 0x00] (LoadPre 0x30008ba7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd3)) s (0x30008ba7 + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x30008ba7 9 8 (.sib 4 none 0 (.d32 0xd3)))
      [.gpr 4] [] [.reg 8, .rip] :=
    (movzxR32M8Effect_footprint 0x30008ba7 9 8 (.sib 4 none 0 (.d32 0xd3))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008ba7 0x44 (by decide) 0 (.sib 4 none 0 (.d32 0xd3)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 319) (RestInside.out (n := 319) f160 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 320) (ρ' := [(0, 91), (1, 319), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b33) f160 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 321) (RestInside.exec (n := 321) (ρ' := [(0, 91), (1, 319), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b37) f161 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 322) (RestInside.out (n := 322) f162 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 323) (ρ' := [(0, 91), (1, 322), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b3f) f162 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 324) (RestInside.out (n := 324) f163 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 325) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b43) f163 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 326) (RestInside.exec (n := 326) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b47) f164 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 327) (RestInside.out (n := 327) f165 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 328) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 327), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b50) f165 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 329) (RestInside.out (n := 329) f166 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 330) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 329), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b55) f166 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 331) (RestInside.out (n := 331) f167 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 332) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 329), (13, 129), (14, 120), (15, 331), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b5e) f167 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 333) (RestInside.out (n := 333) f168 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 334) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 329), (13, 129), (14, 120), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b63) f168 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 335) (RestInside.out (n := 335) f169 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 336) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 329), (13, 129), (14, 335), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b6c) f169 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 337) (RestInside.out (n := 337) f170 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 338) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b71) f170 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 339) (RestInside.out (n := 339) f171 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 340) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 339), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b79) f171 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 341) (RestInside.out (n := 341) f172 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 342) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b7d) f172 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 343) (RestInside.out (n := 343) f173 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 344) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 343), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b86) f173 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 345) (RestInside.out (n := 345) f174 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 346) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b8b) f174 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 347) (RestInside.out (n := 347) f175 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 348) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 347), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b94) f175 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 349) (RestInside.out (n := 349) f176 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 350) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b99) f176 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 351) (RestInside.out (n := 351) f177 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 352) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 351), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ba2) f177 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 353) (RestInside.out (n := 353) f178 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 354) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ba7) f178 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 355) (RestInside.out (n := 355) f179 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 356) (ρ' := [(0, 91), (1, 324), (2, 96), (3, 341), (4, 4), (5, 5), (6, 99), (7, 102), (8, 355), (9, 353), (10, 349), (11, 345), (12, 329), (13, 129), (14, 337), (15, 333), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008bb0) f179 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l1087a5_9 code

theorem rest_l1087a5_7 [Bindings] (code : CodeMap) :
    Rest (n := 286) code lifted (codeRange 0x300087a5 bytes_l1087a5) [(0, 91), (1, 284), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]
      173 0x30008ac3 bytes_l1087a5_7 b_l1087a5_7 := by
  have f140 : InstrSpec 0x30008ac3 [0x88, 0x4C, 0x24, 0x50] (StorePre 0x30008ac3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x50)) s (0x30008ac3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008ac3 4 1 (.sib 4 none 0 (.d8 0x50)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008ac3 4 1 (.sib 4 none 0 (.d8 0x50))).toInstrSpec (mov_m8_r8_effect_step 0x30008ac3 1 (by decide) (.sib 4 none 0 (.d8 0x50)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f141 : InstrSpec 0x30008ac7 [0x0F, 0xB6, 0x8C, 0x24, 0xC4, 0x00, 0x00, 0x00] (LoadPre 0x30008ac7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc4)) s (0x30008ac7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008ac7 8 1 (.sib 4 none 0 (.d32 0xc4)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008ac7 8 1 (.sib 4 none 0 (.d32 0xc4))).toInstrSpec (movzx_r32_m8_effect_step 0x30008ac7 1 (.sib 4 none 0 (.d32 0xc4)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f142 : InstrSpec 0x30008acf [0x32, 0x4C, 0x28, 0x2C] (LoadPre 0x30008acf (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2c)) s (0x30008acf + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008acf 4 1 (.sib 0 (some 5) 0 (.d8 0x2c)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008acf 4 1 (.sib 0 (some 5) 0 (.d8 0x2c))).toInstrSpec (xor_r8_m8_effect_step 0x30008acf 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x2c)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f143 : InstrSpec 0x30008ad3 [0x88, 0x4C, 0x24, 0x4F] (StorePre 0x30008ad3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4f)) s (0x30008ad3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008ad3 4 1 (.sib 4 none 0 (.d8 0x4f)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008ad3 4 1 (.sib 4 none 0 (.d8 0x4f))).toInstrSpec (mov_m8_r8_effect_step 0x30008ad3 1 (by decide) (.sib 4 none 0 (.d8 0x4f)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f144 : InstrSpec 0x30008ad7 [0x0F, 0xB6, 0x8C, 0x24, 0xC5, 0x00, 0x00, 0x00] (LoadPre 0x30008ad7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc5)) s (0x30008ad7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008ad7 8 1 (.sib 4 none 0 (.d32 0xc5)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008ad7 8 1 (.sib 4 none 0 (.d32 0xc5))).toInstrSpec (movzx_r32_m8_effect_step 0x30008ad7 1 (.sib 4 none 0 (.d32 0xc5)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f145 : InstrSpec 0x30008adf [0x32, 0x4C, 0x28, 0x2D] (LoadPre 0x30008adf (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2d)) s (0x30008adf + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008adf 4 1 (.sib 0 (some 5) 0 (.d8 0x2d)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008adf 4 1 (.sib 0 (some 5) 0 (.d8 0x2d))).toInstrSpec (xor_r8_m8_effect_step 0x30008adf 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x2d)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f146 : InstrSpec 0x30008ae3 [0x88, 0x4C, 0x24, 0x4E] (StorePre 0x30008ae3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4e)) s (0x30008ae3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008ae3 4 1 (.sib 4 none 0 (.d8 0x4e)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008ae3 4 1 (.sib 4 none 0 (.d8 0x4e))).toInstrSpec (mov_m8_r8_effect_step 0x30008ae3 1 (by decide) (.sib 4 none 0 (.d8 0x4e)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f147 : InstrSpec 0x30008ae7 [0x0F, 0xB6, 0x8C, 0x24, 0xC6, 0x00, 0x00, 0x00] (LoadPre 0x30008ae7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc6)) s (0x30008ae7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008ae7 8 1 (.sib 4 none 0 (.d32 0xc6)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008ae7 8 1 (.sib 4 none 0 (.d32 0xc6))).toInstrSpec (movzx_r32_m8_effect_step 0x30008ae7 1 (.sib 4 none 0 (.d32 0xc6)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f148 : InstrSpec 0x30008aef [0x32, 0x4C, 0x28, 0x2E] (LoadPre 0x30008aef (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2e)) s (0x30008aef + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008aef 4 1 (.sib 0 (some 5) 0 (.d8 0x2e)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008aef 4 1 (.sib 0 (some 5) 0 (.d8 0x2e))).toInstrSpec (xor_r8_m8_effect_step 0x30008aef 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x2e)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f149 : InstrSpec 0x30008af3 [0x88, 0x4C, 0x24, 0x4D] (StorePre 0x30008af3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4d)) s (0x30008af3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008af3 4 1 (.sib 4 none 0 (.d8 0x4d)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008af3 4 1 (.sib 4 none 0 (.d8 0x4d))).toInstrSpec (mov_m8_r8_effect_step 0x30008af3 1 (by decide) (.sib 4 none 0 (.d8 0x4d)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f150 : InstrSpec 0x30008af7 [0x0F, 0xB6, 0x8C, 0x24, 0xC7, 0x00, 0x00, 0x00] (LoadPre 0x30008af7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc7)) s (0x30008af7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008af7 8 1 (.sib 4 none 0 (.d32 0xc7)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008af7 8 1 (.sib 4 none 0 (.d32 0xc7))).toInstrSpec (movzx_r32_m8_effect_step 0x30008af7 1 (.sib 4 none 0 (.d32 0xc7)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f151 : InstrSpec 0x30008aff [0x32, 0x4C, 0x28, 0x2F] (LoadPre 0x30008aff (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2f)) s (0x30008aff + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008aff 4 1 (.sib 0 (some 5) 0 (.d8 0x2f)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008aff 4 1 (.sib 0 (some 5) 0 (.d8 0x2f))).toInstrSpec (xor_r8_m8_effect_step 0x30008aff 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x2f)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f152 : InstrSpec 0x30008b03 [0x88, 0x4C, 0x24, 0x4C] (StorePre 0x30008b03 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4c)) s (0x30008b03 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008b03 4 1 (.sib 4 none 0 (.d8 0x4c)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008b03 4 1 (.sib 4 none 0 (.d8 0x4c))).toInstrSpec (mov_m8_r8_effect_step 0x30008b03 1 (by decide) (.sib 4 none 0 (.d8 0x4c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f153 : InstrSpec 0x30008b07 [0x0F, 0xB6, 0x8C, 0x24, 0xC8, 0x00, 0x00, 0x00] (LoadPre 0x30008b07 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc8)) s (0x30008b07 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008b07 8 1 (.sib 4 none 0 (.d32 0xc8)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008b07 8 1 (.sib 4 none 0 (.d32 0xc8))).toInstrSpec (movzx_r32_m8_effect_step 0x30008b07 1 (.sib 4 none 0 (.d32 0xc8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f154 : InstrSpec 0x30008b0f [0x32, 0x4C, 0x28, 0x30] (LoadPre 0x30008b0f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x30)) s (0x30008b0f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008b0f 4 1 (.sib 0 (some 5) 0 (.d8 0x30)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008b0f 4 1 (.sib 0 (some 5) 0 (.d8 0x30))).toInstrSpec (xor_r8_m8_effect_step 0x30008b0f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f155 : InstrSpec 0x30008b13 [0x88, 0x4C, 0x24, 0x4B] (StorePre 0x30008b13 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4b)) s (0x30008b13 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008b13 4 1 (.sib 4 none 0 (.d8 0x4b)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008b13 4 1 (.sib 4 none 0 (.d8 0x4b))).toInstrSpec (mov_m8_r8_effect_step 0x30008b13 1 (by decide) (.sib 4 none 0 (.d8 0x4b)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f156 : InstrSpec 0x30008b17 [0x0F, 0xB6, 0x8C, 0x24, 0xC9, 0x00, 0x00, 0x00] (LoadPre 0x30008b17 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc9)) s (0x30008b17 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008b17 8 1 (.sib 4 none 0 (.d32 0xc9)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008b17 8 1 (.sib 4 none 0 (.d32 0xc9))).toInstrSpec (movzx_r32_m8_effect_step 0x30008b17 1 (.sib 4 none 0 (.d32 0xc9)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f157 : InstrSpec 0x30008b1f [0x32, 0x4C, 0x28, 0x31] (LoadPre 0x30008b1f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x31)) s (0x30008b1f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008b1f 4 1 (.sib 0 (some 5) 0 (.d8 0x31)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008b1f 4 1 (.sib 0 (some 5) 0 (.d8 0x31))).toInstrSpec (xor_r8_m8_effect_step 0x30008b1f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x31)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f158 : InstrSpec 0x30008b23 [0x88, 0x4C, 0x24, 0x4A] (StorePre 0x30008b23 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4a)) s (0x30008b23 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008b23 4 1 (.sib 4 none 0 (.d8 0x4a)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008b23 4 1 (.sib 4 none 0 (.d8 0x4a))).toInstrSpec (mov_m8_r8_effect_step 0x30008b23 1 (by decide) (.sib 4 none 0 (.d8 0x4a)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f159 : InstrSpec 0x30008b27 [0x0F, 0xB6, 0x8C, 0x24, 0xCA, 0x00, 0x00, 0x00] (LoadPre 0x30008b27 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xca)) s (0x30008b27 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008b27 8 1 (.sib 4 none 0 (.d32 0xca)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008b27 8 1 (.sib 4 none 0 (.d32 0xca))).toInstrSpec (movzx_r32_m8_effect_step 0x30008b27 1 (.sib 4 none 0 (.d32 0xca)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 286) (RestInside.exec (n := 286) (ρ' := [(0, 91), (1, 284), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ac7) f140 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 287) (RestInside.out (n := 287) f141 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 288) (ρ' := [(0, 91), (1, 287), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008acf) f141 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 289) (RestInside.out (n := 289) f142 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 290) (ρ' := [(0, 91), (1, 289), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ad3) f142 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 291) (RestInside.exec (n := 291) (ρ' := [(0, 91), (1, 289), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ad7) f143 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 292) (RestInside.out (n := 292) f144 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 293) (ρ' := [(0, 91), (1, 292), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008adf) f144 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 294) (RestInside.out (n := 294) f145 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 295) (ρ' := [(0, 91), (1, 294), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ae3) f145 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 296) (RestInside.exec (n := 296) (ρ' := [(0, 91), (1, 294), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ae7) f146 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 297) (RestInside.out (n := 297) f147 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 298) (ρ' := [(0, 91), (1, 297), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008aef) f147 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 299) (RestInside.out (n := 299) f148 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 300) (ρ' := [(0, 91), (1, 299), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008af3) f148 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 301) (RestInside.exec (n := 301) (ρ' := [(0, 91), (1, 299), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008af7) f149 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 302) (RestInside.out (n := 302) f150 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 303) (ρ' := [(0, 91), (1, 302), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008aff) f150 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 304) (RestInside.out (n := 304) f151 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 305) (ρ' := [(0, 91), (1, 304), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b03) f151 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 306) (RestInside.exec (n := 306) (ρ' := [(0, 91), (1, 304), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b07) f152 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 307) (RestInside.out (n := 307) f153 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 308) (ρ' := [(0, 91), (1, 307), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b0f) f153 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 309) (RestInside.out (n := 309) f154 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 310) (ρ' := [(0, 91), (1, 309), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b13) f154 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 311) (RestInside.exec (n := 311) (ρ' := [(0, 91), (1, 309), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b17) f155 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 312) (RestInside.out (n := 312) f156 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 313) (ρ' := [(0, 91), (1, 312), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b1f) f156 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 314) (RestInside.out (n := 314) f157 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 315) (ρ' := [(0, 91), (1, 314), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b23) f157 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 316) (RestInside.exec (n := 316) (ρ' := [(0, 91), (1, 314), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b27) f158 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 317) (RestInside.out (n := 317) f159 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 318) (ρ' := [(0, 91), (1, 317), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008b2f) f159 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l1087a5_8 code

theorem rest_l1087a5_6 [Bindings] (code : CodeMap) :
    Rest (n := 252) code lifted (codeRange 0x300087a5 bytes_l1087a5) [(0, 91), (1, 249), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]
      193 0x30008a57 bytes_l1087a5_6 b_l1087a5_6 := by
  have f120 : InstrSpec 0x30008a57 [0x0F, 0xB6, 0x8C, 0x24, 0xBD, 0x00, 0x00, 0x00] (LoadPre 0x30008a57 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xbd)) s (0x30008a57 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008a57 8 1 (.sib 4 none 0 (.d32 0xbd)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008a57 8 1 (.sib 4 none 0 (.d32 0xbd))).toInstrSpec (movzx_r32_m8_effect_step 0x30008a57 1 (.sib 4 none 0 (.d32 0xbd)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f121 : InstrSpec 0x30008a5f [0x32, 0x4C, 0x28, 0x25] (LoadPre 0x30008a5f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x25)) s (0x30008a5f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008a5f 4 1 (.sib 0 (some 5) 0 (.d8 0x25)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008a5f 4 1 (.sib 0 (some 5) 0 (.d8 0x25))).toInstrSpec (xor_r8_m8_effect_step 0x30008a5f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x25)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f122 : InstrSpec 0x30008a63 [0x88, 0x4C, 0x24, 0x56] (StorePre 0x30008a63 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x56)) s (0x30008a63 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008a63 4 1 (.sib 4 none 0 (.d8 0x56)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008a63 4 1 (.sib 4 none 0 (.d8 0x56))).toInstrSpec (mov_m8_r8_effect_step 0x30008a63 1 (by decide) (.sib 4 none 0 (.d8 0x56)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f123 : InstrSpec 0x30008a67 [0x0F, 0xB6, 0x8C, 0x24, 0xBE, 0x00, 0x00, 0x00] (LoadPre 0x30008a67 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xbe)) s (0x30008a67 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008a67 8 1 (.sib 4 none 0 (.d32 0xbe)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008a67 8 1 (.sib 4 none 0 (.d32 0xbe))).toInstrSpec (movzx_r32_m8_effect_step 0x30008a67 1 (.sib 4 none 0 (.d32 0xbe)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f124 : InstrSpec 0x30008a6f [0x32, 0x4C, 0x28, 0x26] (LoadPre 0x30008a6f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x26)) s (0x30008a6f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008a6f 4 1 (.sib 0 (some 5) 0 (.d8 0x26)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008a6f 4 1 (.sib 0 (some 5) 0 (.d8 0x26))).toInstrSpec (xor_r8_m8_effect_step 0x30008a6f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x26)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f125 : InstrSpec 0x30008a73 [0x88, 0x4C, 0x24, 0x55] (StorePre 0x30008a73 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x55)) s (0x30008a73 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008a73 4 1 (.sib 4 none 0 (.d8 0x55)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008a73 4 1 (.sib 4 none 0 (.d8 0x55))).toInstrSpec (mov_m8_r8_effect_step 0x30008a73 1 (by decide) (.sib 4 none 0 (.d8 0x55)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f126 : InstrSpec 0x30008a77 [0x0F, 0xB6, 0x8C, 0x24, 0xBF, 0x00, 0x00, 0x00] (LoadPre 0x30008a77 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xbf)) s (0x30008a77 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008a77 8 1 (.sib 4 none 0 (.d32 0xbf)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008a77 8 1 (.sib 4 none 0 (.d32 0xbf))).toInstrSpec (movzx_r32_m8_effect_step 0x30008a77 1 (.sib 4 none 0 (.d32 0xbf)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f127 : InstrSpec 0x30008a7f [0x32, 0x4C, 0x28, 0x27] (LoadPre 0x30008a7f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x27)) s (0x30008a7f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008a7f 4 1 (.sib 0 (some 5) 0 (.d8 0x27)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008a7f 4 1 (.sib 0 (some 5) 0 (.d8 0x27))).toInstrSpec (xor_r8_m8_effect_step 0x30008a7f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x27)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f128 : InstrSpec 0x30008a83 [0x88, 0x4C, 0x24, 0x54] (StorePre 0x30008a83 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x54)) s (0x30008a83 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008a83 4 1 (.sib 4 none 0 (.d8 0x54)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008a83 4 1 (.sib 4 none 0 (.d8 0x54))).toInstrSpec (mov_m8_r8_effect_step 0x30008a83 1 (by decide) (.sib 4 none 0 (.d8 0x54)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f129 : InstrSpec 0x30008a87 [0x0F, 0xB6, 0x8C, 0x24, 0xC0, 0x00, 0x00, 0x00] (LoadPre 0x30008a87 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc0)) s (0x30008a87 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008a87 8 1 (.sib 4 none 0 (.d32 0xc0)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008a87 8 1 (.sib 4 none 0 (.d32 0xc0))).toInstrSpec (movzx_r32_m8_effect_step 0x30008a87 1 (.sib 4 none 0 (.d32 0xc0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f130 : InstrSpec 0x30008a8f [0x32, 0x4C, 0x28, 0x28] (LoadPre 0x30008a8f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x28)) s (0x30008a8f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008a8f 4 1 (.sib 0 (some 5) 0 (.d8 0x28)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008a8f 4 1 (.sib 0 (some 5) 0 (.d8 0x28))).toInstrSpec (xor_r8_m8_effect_step 0x30008a8f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f131 : InstrSpec 0x30008a93 [0x88, 0x4C, 0x24, 0x53] (StorePre 0x30008a93 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x53)) s (0x30008a93 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008a93 4 1 (.sib 4 none 0 (.d8 0x53)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008a93 4 1 (.sib 4 none 0 (.d8 0x53))).toInstrSpec (mov_m8_r8_effect_step 0x30008a93 1 (by decide) (.sib 4 none 0 (.d8 0x53)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f132 : InstrSpec 0x30008a97 [0x0F, 0xB6, 0x8C, 0x24, 0xC1, 0x00, 0x00, 0x00] (LoadPre 0x30008a97 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc1)) s (0x30008a97 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008a97 8 1 (.sib 4 none 0 (.d32 0xc1)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008a97 8 1 (.sib 4 none 0 (.d32 0xc1))).toInstrSpec (movzx_r32_m8_effect_step 0x30008a97 1 (.sib 4 none 0 (.d32 0xc1)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f133 : InstrSpec 0x30008a9f [0x32, 0x4C, 0x28, 0x29] (LoadPre 0x30008a9f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x29)) s (0x30008a9f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008a9f 4 1 (.sib 0 (some 5) 0 (.d8 0x29)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008a9f 4 1 (.sib 0 (some 5) 0 (.d8 0x29))).toInstrSpec (xor_r8_m8_effect_step 0x30008a9f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x29)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f134 : InstrSpec 0x30008aa3 [0x88, 0x4C, 0x24, 0x52] (StorePre 0x30008aa3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x52)) s (0x30008aa3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008aa3 4 1 (.sib 4 none 0 (.d8 0x52)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008aa3 4 1 (.sib 4 none 0 (.d8 0x52))).toInstrSpec (mov_m8_r8_effect_step 0x30008aa3 1 (by decide) (.sib 4 none 0 (.d8 0x52)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f135 : InstrSpec 0x30008aa7 [0x0F, 0xB6, 0x8C, 0x24, 0xC2, 0x00, 0x00, 0x00] (LoadPre 0x30008aa7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc2)) s (0x30008aa7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008aa7 8 1 (.sib 4 none 0 (.d32 0xc2)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008aa7 8 1 (.sib 4 none 0 (.d32 0xc2))).toInstrSpec (movzx_r32_m8_effect_step 0x30008aa7 1 (.sib 4 none 0 (.d32 0xc2)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f136 : InstrSpec 0x30008aaf [0x32, 0x4C, 0x28, 0x2A] (LoadPre 0x30008aaf (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2a)) s (0x30008aaf + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008aaf 4 1 (.sib 0 (some 5) 0 (.d8 0x2a)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008aaf 4 1 (.sib 0 (some 5) 0 (.d8 0x2a))).toInstrSpec (xor_r8_m8_effect_step 0x30008aaf 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x2a)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f137 : InstrSpec 0x30008ab3 [0x88, 0x4C, 0x24, 0x51] (StorePre 0x30008ab3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x51)) s (0x30008ab3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008ab3 4 1 (.sib 4 none 0 (.d8 0x51)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008ab3 4 1 (.sib 4 none 0 (.d8 0x51))).toInstrSpec (mov_m8_r8_effect_step 0x30008ab3 1 (by decide) (.sib 4 none 0 (.d8 0x51)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f138 : InstrSpec 0x30008ab7 [0x0F, 0xB6, 0x8C, 0x24, 0xC3, 0x00, 0x00, 0x00] (LoadPre 0x30008ab7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc3)) s (0x30008ab7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008ab7 8 1 (.sib 4 none 0 (.d32 0xc3)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008ab7 8 1 (.sib 4 none 0 (.d32 0xc3))).toInstrSpec (movzx_r32_m8_effect_step 0x30008ab7 1 (.sib 4 none 0 (.d32 0xc3)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f139 : InstrSpec 0x30008abf [0x32, 0x4C, 0x28, 0x2B] (LoadPre 0x30008abf (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2b)) s (0x30008abf + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008abf 4 1 (.sib 0 (some 5) 0 (.d8 0x2b)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008abf 4 1 (.sib 0 (some 5) 0 (.d8 0x2b))).toInstrSpec (xor_r8_m8_effect_step 0x30008abf 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x2b)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 252) (RestInside.out (n := 252) f120 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 253) (ρ' := [(0, 91), (1, 252), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a5f) f120 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 254) (RestInside.out (n := 254) f121 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 255) (ρ' := [(0, 91), (1, 254), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a63) f121 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 256) (RestInside.exec (n := 256) (ρ' := [(0, 91), (1, 254), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a67) f122 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 257) (RestInside.out (n := 257) f123 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 258) (ρ' := [(0, 91), (1, 257), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a6f) f123 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 259) (RestInside.out (n := 259) f124 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 260) (ρ' := [(0, 91), (1, 259), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a73) f124 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 261) (RestInside.exec (n := 261) (ρ' := [(0, 91), (1, 259), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a77) f125 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 262) (RestInside.out (n := 262) f126 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 263) (ρ' := [(0, 91), (1, 262), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a7f) f126 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 264) (RestInside.out (n := 264) f127 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 265) (ρ' := [(0, 91), (1, 264), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a83) f127 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 266) (RestInside.exec (n := 266) (ρ' := [(0, 91), (1, 264), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a87) f128 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 267) (RestInside.out (n := 267) f129 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 268) (ρ' := [(0, 91), (1, 267), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a8f) f129 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 269) (RestInside.out (n := 269) f130 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 270) (ρ' := [(0, 91), (1, 269), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a93) f130 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 271) (RestInside.exec (n := 271) (ρ' := [(0, 91), (1, 269), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a97) f131 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 272) (RestInside.out (n := 272) f132 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 273) (ρ' := [(0, 91), (1, 272), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a9f) f132 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 274) (RestInside.out (n := 274) f133 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 275) (ρ' := [(0, 91), (1, 274), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008aa3) f133 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 276) (RestInside.exec (n := 276) (ρ' := [(0, 91), (1, 274), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008aa7) f134 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 277) (RestInside.out (n := 277) f135 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 278) (ρ' := [(0, 91), (1, 277), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008aaf) f135 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 279) (RestInside.out (n := 279) f136 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 280) (ρ' := [(0, 91), (1, 279), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ab3) f136 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 281) (RestInside.exec (n := 281) (ρ' := [(0, 91), (1, 279), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ab7) f137 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 282) (RestInside.out (n := 282) f138 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 283) (ρ' := [(0, 91), (1, 282), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008abf) f138 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 284) (RestInside.out (n := 284) f139 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 285) (ρ' := [(0, 91), (1, 284), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ac3) f139 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l1087a5_7 code

theorem rest_l1087a5_5 [Bindings] (code : CodeMap) :
    Rest (n := 219) code lifted (codeRange 0x300087a5 bytes_l1087a5) [(0, 91), (1, 217), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]
      213 0x300089ef bytes_l1087a5_5 b_l1087a5_5 := by
  have f100 : InstrSpec 0x300089ef [0x32, 0x4C, 0x28, 0x1E] (LoadPre 0x300089ef (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1e)) s (0x300089ef + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300089ef 4 1 (.sib 0 (some 5) 0 (.d8 0x1e)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300089ef 4 1 (.sib 0 (some 5) 0 (.d8 0x1e))).toInstrSpec (xor_r8_m8_effect_step 0x300089ef 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x1e)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f101 : InstrSpec 0x300089f3 [0x88, 0x4C, 0x24, 0x5D] (StorePre 0x300089f3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5d)) s (0x300089f3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300089f3 4 1 (.sib 4 none 0 (.d8 0x5d)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300089f3 4 1 (.sib 4 none 0 (.d8 0x5d))).toInstrSpec (mov_m8_r8_effect_step 0x300089f3 1 (by decide) (.sib 4 none 0 (.d8 0x5d)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f102 : InstrSpec 0x300089f7 [0x0F, 0xB6, 0x8C, 0x24, 0xB7, 0x00, 0x00, 0x00] (LoadPre 0x300089f7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb7)) s (0x300089f7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300089f7 8 1 (.sib 4 none 0 (.d32 0xb7)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300089f7 8 1 (.sib 4 none 0 (.d32 0xb7))).toInstrSpec (movzx_r32_m8_effect_step 0x300089f7 1 (.sib 4 none 0 (.d32 0xb7)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f103 : InstrSpec 0x300089ff [0x32, 0x4C, 0x28, 0x1F] (LoadPre 0x300089ff (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1f)) s (0x300089ff + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300089ff 4 1 (.sib 0 (some 5) 0 (.d8 0x1f)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300089ff 4 1 (.sib 0 (some 5) 0 (.d8 0x1f))).toInstrSpec (xor_r8_m8_effect_step 0x300089ff 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x1f)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f104 : InstrSpec 0x30008a03 [0x88, 0x4C, 0x24, 0x5C] (StorePre 0x30008a03 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s (0x30008a03 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008a03 4 1 (.sib 4 none 0 (.d8 0x5c)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008a03 4 1 (.sib 4 none 0 (.d8 0x5c))).toInstrSpec (mov_m8_r8_effect_step 0x30008a03 1 (by decide) (.sib 4 none 0 (.d8 0x5c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f105 : InstrSpec 0x30008a07 [0x0F, 0xB6, 0x8C, 0x24, 0xB8, 0x00, 0x00, 0x00] (LoadPre 0x30008a07 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb8)) s (0x30008a07 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008a07 8 1 (.sib 4 none 0 (.d32 0xb8)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008a07 8 1 (.sib 4 none 0 (.d32 0xb8))).toInstrSpec (movzx_r32_m8_effect_step 0x30008a07 1 (.sib 4 none 0 (.d32 0xb8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f106 : InstrSpec 0x30008a0f [0x32, 0x4C, 0x28, 0x20] (LoadPre 0x30008a0f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x20)) s (0x30008a0f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008a0f 4 1 (.sib 0 (some 5) 0 (.d8 0x20)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008a0f 4 1 (.sib 0 (some 5) 0 (.d8 0x20))).toInstrSpec (xor_r8_m8_effect_step 0x30008a0f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f107 : InstrSpec 0x30008a13 [0x88, 0x4C, 0x24, 0x5B] (StorePre 0x30008a13 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5b)) s (0x30008a13 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008a13 4 1 (.sib 4 none 0 (.d8 0x5b)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008a13 4 1 (.sib 4 none 0 (.d8 0x5b))).toInstrSpec (mov_m8_r8_effect_step 0x30008a13 1 (by decide) (.sib 4 none 0 (.d8 0x5b)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f108 : InstrSpec 0x30008a17 [0x0F, 0xB6, 0x8C, 0x24, 0xB9, 0x00, 0x00, 0x00] (LoadPre 0x30008a17 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb9)) s (0x30008a17 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008a17 8 1 (.sib 4 none 0 (.d32 0xb9)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008a17 8 1 (.sib 4 none 0 (.d32 0xb9))).toInstrSpec (movzx_r32_m8_effect_step 0x30008a17 1 (.sib 4 none 0 (.d32 0xb9)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f109 : InstrSpec 0x30008a1f [0x32, 0x4C, 0x28, 0x21] (LoadPre 0x30008a1f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x21)) s (0x30008a1f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008a1f 4 1 (.sib 0 (some 5) 0 (.d8 0x21)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008a1f 4 1 (.sib 0 (some 5) 0 (.d8 0x21))).toInstrSpec (xor_r8_m8_effect_step 0x30008a1f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x21)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f110 : InstrSpec 0x30008a23 [0x88, 0x4C, 0x24, 0x5A] (StorePre 0x30008a23 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5a)) s (0x30008a23 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008a23 4 1 (.sib 4 none 0 (.d8 0x5a)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008a23 4 1 (.sib 4 none 0 (.d8 0x5a))).toInstrSpec (mov_m8_r8_effect_step 0x30008a23 1 (by decide) (.sib 4 none 0 (.d8 0x5a)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f111 : InstrSpec 0x30008a27 [0x0F, 0xB6, 0x8C, 0x24, 0xBA, 0x00, 0x00, 0x00] (LoadPre 0x30008a27 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xba)) s (0x30008a27 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008a27 8 1 (.sib 4 none 0 (.d32 0xba)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008a27 8 1 (.sib 4 none 0 (.d32 0xba))).toInstrSpec (movzx_r32_m8_effect_step 0x30008a27 1 (.sib 4 none 0 (.d32 0xba)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f112 : InstrSpec 0x30008a2f [0x32, 0x4C, 0x28, 0x22] (LoadPre 0x30008a2f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x22)) s (0x30008a2f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008a2f 4 1 (.sib 0 (some 5) 0 (.d8 0x22)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008a2f 4 1 (.sib 0 (some 5) 0 (.d8 0x22))).toInstrSpec (xor_r8_m8_effect_step 0x30008a2f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x22)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f113 : InstrSpec 0x30008a33 [0x88, 0x4C, 0x24, 0x59] (StorePre 0x30008a33 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x59)) s (0x30008a33 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008a33 4 1 (.sib 4 none 0 (.d8 0x59)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008a33 4 1 (.sib 4 none 0 (.d8 0x59))).toInstrSpec (mov_m8_r8_effect_step 0x30008a33 1 (by decide) (.sib 4 none 0 (.d8 0x59)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f114 : InstrSpec 0x30008a37 [0x0F, 0xB6, 0x8C, 0x24, 0xBB, 0x00, 0x00, 0x00] (LoadPre 0x30008a37 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xbb)) s (0x30008a37 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008a37 8 1 (.sib 4 none 0 (.d32 0xbb)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008a37 8 1 (.sib 4 none 0 (.d32 0xbb))).toInstrSpec (movzx_r32_m8_effect_step 0x30008a37 1 (.sib 4 none 0 (.d32 0xbb)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f115 : InstrSpec 0x30008a3f [0x32, 0x4C, 0x28, 0x23] (LoadPre 0x30008a3f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x23)) s (0x30008a3f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008a3f 4 1 (.sib 0 (some 5) 0 (.d8 0x23)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008a3f 4 1 (.sib 0 (some 5) 0 (.d8 0x23))).toInstrSpec (xor_r8_m8_effect_step 0x30008a3f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x23)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f116 : InstrSpec 0x30008a43 [0x88, 0x4C, 0x24, 0x58] (StorePre 0x30008a43 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x58)) s (0x30008a43 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008a43 4 1 (.sib 4 none 0 (.d8 0x58)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008a43 4 1 (.sib 4 none 0 (.d8 0x58))).toInstrSpec (mov_m8_r8_effect_step 0x30008a43 1 (by decide) (.sib 4 none 0 (.d8 0x58)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f117 : InstrSpec 0x30008a47 [0x0F, 0xB6, 0x8C, 0x24, 0xBC, 0x00, 0x00, 0x00] (LoadPre 0x30008a47 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xbc)) s (0x30008a47 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008a47 8 1 (.sib 4 none 0 (.d32 0xbc)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008a47 8 1 (.sib 4 none 0 (.d32 0xbc))).toInstrSpec (movzx_r32_m8_effect_step 0x30008a47 1 (.sib 4 none 0 (.d32 0xbc)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f118 : InstrSpec 0x30008a4f [0x32, 0x4C, 0x28, 0x24] (LoadPre 0x30008a4f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x24)) s (0x30008a4f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30008a4f 4 1 (.sib 0 (some 5) 0 (.d8 0x24)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008a4f 4 1 (.sib 0 (some 5) 0 (.d8 0x24))).toInstrSpec (xor_r8_m8_effect_step 0x30008a4f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x24)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f119 : InstrSpec 0x30008a53 [0x88, 0x4C, 0x24, 0x57] (StorePre 0x30008a53 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x57)) s (0x30008a53 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008a53 4 1 (.sib 4 none 0 (.d8 0x57)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008a53 4 1 (.sib 4 none 0 (.d8 0x57))).toInstrSpec (mov_m8_r8_effect_step 0x30008a53 1 (by decide) (.sib 4 none 0 (.d8 0x57)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 219) (RestInside.out (n := 219) f100 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 220) (ρ' := [(0, 91), (1, 219), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300089f3) f100 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 221) (RestInside.exec (n := 221) (ρ' := [(0, 91), (1, 219), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300089f7) f101 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 222) (RestInside.out (n := 222) f102 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 223) (ρ' := [(0, 91), (1, 222), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300089ff) f102 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 224) (RestInside.out (n := 224) f103 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 225) (ρ' := [(0, 91), (1, 224), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a03) f103 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 226) (RestInside.exec (n := 226) (ρ' := [(0, 91), (1, 224), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a07) f104 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 227) (RestInside.out (n := 227) f105 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 228) (ρ' := [(0, 91), (1, 227), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a0f) f105 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 229) (RestInside.out (n := 229) f106 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 230) (ρ' := [(0, 91), (1, 229), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a13) f106 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 231) (RestInside.exec (n := 231) (ρ' := [(0, 91), (1, 229), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a17) f107 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 232) (RestInside.out (n := 232) f108 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 233) (ρ' := [(0, 91), (1, 232), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a1f) f108 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 234) (RestInside.out (n := 234) f109 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 235) (ρ' := [(0, 91), (1, 234), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a23) f109 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 236) (RestInside.exec (n := 236) (ρ' := [(0, 91), (1, 234), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a27) f110 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 237) (RestInside.out (n := 237) f111 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 238) (ρ' := [(0, 91), (1, 237), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a2f) f111 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 239) (RestInside.out (n := 239) f112 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 240) (ρ' := [(0, 91), (1, 239), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a33) f112 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 241) (RestInside.exec (n := 241) (ρ' := [(0, 91), (1, 239), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a37) f113 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 242) (RestInside.out (n := 242) f114 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 243) (ρ' := [(0, 91), (1, 242), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a3f) f114 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 244) (RestInside.out (n := 244) f115 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 245) (ρ' := [(0, 91), (1, 244), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a43) f115 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 246) (RestInside.exec (n := 246) (ρ' := [(0, 91), (1, 244), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a47) f116 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 247) (RestInside.out (n := 247) f117 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 248) (ρ' := [(0, 91), (1, 247), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a4f) f117 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 249) (RestInside.out (n := 249) f118 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 250) (ρ' := [(0, 91), (1, 249), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a53) f118 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 251) (RestInside.exec (n := 251) (ρ' := [(0, 91), (1, 249), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008a57) f119 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l1087a5_6 code

theorem rest_l1087a5_4 [Bindings] (code : CodeMap) :
    Rest (n := 186) code lifted (codeRange 0x300087a5 bytes_l1087a5) [(0, 91), (1, 184), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]
      233 0x30008983 bytes_l1087a5_4 b_l1087a5_4 := by
  have f80 : InstrSpec 0x30008983 [0x88, 0x4C, 0x24, 0x64] (StorePre 0x30008983 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x64)) s (0x30008983 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008983 4 1 (.sib 4 none 0 (.d8 0x64)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008983 4 1 (.sib 4 none 0 (.d8 0x64))).toInstrSpec (mov_m8_r8_effect_step 0x30008983 1 (by decide) (.sib 4 none 0 (.d8 0x64)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f81 : InstrSpec 0x30008987 [0x0F, 0xB6, 0x8C, 0x24, 0xB0, 0x00, 0x00, 0x00] (LoadPre 0x30008987 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb0)) s (0x30008987 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008987 8 1 (.sib 4 none 0 (.d32 0xb0)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008987 8 1 (.sib 4 none 0 (.d32 0xb0))).toInstrSpec (movzx_r32_m8_effect_step 0x30008987 1 (.sib 4 none 0 (.d32 0xb0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f82 : InstrSpec 0x3000898f [0x32, 0x4C, 0x28, 0x18] (LoadPre 0x3000898f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x18)) s (0x3000898f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000898f 4 1 (.sib 0 (some 5) 0 (.d8 0x18)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000898f 4 1 (.sib 0 (some 5) 0 (.d8 0x18))).toInstrSpec (xor_r8_m8_effect_step 0x3000898f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f83 : InstrSpec 0x30008993 [0x88, 0x4C, 0x24, 0x63] (StorePre 0x30008993 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x63)) s (0x30008993 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008993 4 1 (.sib 4 none 0 (.d8 0x63)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008993 4 1 (.sib 4 none 0 (.d8 0x63))).toInstrSpec (mov_m8_r8_effect_step 0x30008993 1 (by decide) (.sib 4 none 0 (.d8 0x63)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f84 : InstrSpec 0x30008997 [0x0F, 0xB6, 0x8C, 0x24, 0xB1, 0x00, 0x00, 0x00] (LoadPre 0x30008997 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb1)) s (0x30008997 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008997 8 1 (.sib 4 none 0 (.d32 0xb1)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008997 8 1 (.sib 4 none 0 (.d32 0xb1))).toInstrSpec (movzx_r32_m8_effect_step 0x30008997 1 (.sib 4 none 0 (.d32 0xb1)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f85 : InstrSpec 0x3000899f [0x32, 0x4C, 0x28, 0x19] (LoadPre 0x3000899f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x19)) s (0x3000899f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000899f 4 1 (.sib 0 (some 5) 0 (.d8 0x19)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000899f 4 1 (.sib 0 (some 5) 0 (.d8 0x19))).toInstrSpec (xor_r8_m8_effect_step 0x3000899f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x19)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f86 : InstrSpec 0x300089a3 [0x88, 0x4C, 0x24, 0x62] (StorePre 0x300089a3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x62)) s (0x300089a3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300089a3 4 1 (.sib 4 none 0 (.d8 0x62)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300089a3 4 1 (.sib 4 none 0 (.d8 0x62))).toInstrSpec (mov_m8_r8_effect_step 0x300089a3 1 (by decide) (.sib 4 none 0 (.d8 0x62)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f87 : InstrSpec 0x300089a7 [0x0F, 0xB6, 0x8C, 0x24, 0xB2, 0x00, 0x00, 0x00] (LoadPre 0x300089a7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb2)) s (0x300089a7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300089a7 8 1 (.sib 4 none 0 (.d32 0xb2)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300089a7 8 1 (.sib 4 none 0 (.d32 0xb2))).toInstrSpec (movzx_r32_m8_effect_step 0x300089a7 1 (.sib 4 none 0 (.d32 0xb2)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f88 : InstrSpec 0x300089af [0x32, 0x4C, 0x28, 0x1A] (LoadPre 0x300089af (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1a)) s (0x300089af + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300089af 4 1 (.sib 0 (some 5) 0 (.d8 0x1a)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300089af 4 1 (.sib 0 (some 5) 0 (.d8 0x1a))).toInstrSpec (xor_r8_m8_effect_step 0x300089af 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x1a)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f89 : InstrSpec 0x300089b3 [0x88, 0x4C, 0x24, 0x61] (StorePre 0x300089b3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x61)) s (0x300089b3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300089b3 4 1 (.sib 4 none 0 (.d8 0x61)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300089b3 4 1 (.sib 4 none 0 (.d8 0x61))).toInstrSpec (mov_m8_r8_effect_step 0x300089b3 1 (by decide) (.sib 4 none 0 (.d8 0x61)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f90 : InstrSpec 0x300089b7 [0x0F, 0xB6, 0x8C, 0x24, 0xB3, 0x00, 0x00, 0x00] (LoadPre 0x300089b7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb3)) s (0x300089b7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300089b7 8 1 (.sib 4 none 0 (.d32 0xb3)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300089b7 8 1 (.sib 4 none 0 (.d32 0xb3))).toInstrSpec (movzx_r32_m8_effect_step 0x300089b7 1 (.sib 4 none 0 (.d32 0xb3)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f91 : InstrSpec 0x300089bf [0x32, 0x4C, 0x28, 0x1B] (LoadPre 0x300089bf (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1b)) s (0x300089bf + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300089bf 4 1 (.sib 0 (some 5) 0 (.d8 0x1b)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300089bf 4 1 (.sib 0 (some 5) 0 (.d8 0x1b))).toInstrSpec (xor_r8_m8_effect_step 0x300089bf 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x1b)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f92 : InstrSpec 0x300089c3 [0x88, 0x4C, 0x24, 0x60] (StorePre 0x300089c3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x60)) s (0x300089c3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300089c3 4 1 (.sib 4 none 0 (.d8 0x60)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300089c3 4 1 (.sib 4 none 0 (.d8 0x60))).toInstrSpec (mov_m8_r8_effect_step 0x300089c3 1 (by decide) (.sib 4 none 0 (.d8 0x60)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f93 : InstrSpec 0x300089c7 [0x0F, 0xB6, 0x8C, 0x24, 0xB4, 0x00, 0x00, 0x00] (LoadPre 0x300089c7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb4)) s (0x300089c7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300089c7 8 1 (.sib 4 none 0 (.d32 0xb4)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300089c7 8 1 (.sib 4 none 0 (.d32 0xb4))).toInstrSpec (movzx_r32_m8_effect_step 0x300089c7 1 (.sib 4 none 0 (.d32 0xb4)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f94 : InstrSpec 0x300089cf [0x32, 0x4C, 0x28, 0x1C] (LoadPre 0x300089cf (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1c)) s (0x300089cf + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300089cf 4 1 (.sib 0 (some 5) 0 (.d8 0x1c)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300089cf 4 1 (.sib 0 (some 5) 0 (.d8 0x1c))).toInstrSpec (xor_r8_m8_effect_step 0x300089cf 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x1c)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f95 : InstrSpec 0x300089d3 [0x88, 0x4C, 0x24, 0x5F] (StorePre 0x300089d3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5f)) s (0x300089d3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300089d3 4 1 (.sib 4 none 0 (.d8 0x5f)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300089d3 4 1 (.sib 4 none 0 (.d8 0x5f))).toInstrSpec (mov_m8_r8_effect_step 0x300089d3 1 (by decide) (.sib 4 none 0 (.d8 0x5f)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f96 : InstrSpec 0x300089d7 [0x0F, 0xB6, 0x8C, 0x24, 0xB5, 0x00, 0x00, 0x00] (LoadPre 0x300089d7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb5)) s (0x300089d7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300089d7 8 1 (.sib 4 none 0 (.d32 0xb5)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300089d7 8 1 (.sib 4 none 0 (.d32 0xb5))).toInstrSpec (movzx_r32_m8_effect_step 0x300089d7 1 (.sib 4 none 0 (.d32 0xb5)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f97 : InstrSpec 0x300089df [0x32, 0x4C, 0x28, 0x1D] (LoadPre 0x300089df (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1d)) s (0x300089df + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300089df 4 1 (.sib 0 (some 5) 0 (.d8 0x1d)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300089df 4 1 (.sib 0 (some 5) 0 (.d8 0x1d))).toInstrSpec (xor_r8_m8_effect_step 0x300089df 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x1d)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f98 : InstrSpec 0x300089e3 [0x88, 0x4C, 0x24, 0x5E] (StorePre 0x300089e3 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5e)) s (0x300089e3 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300089e3 4 1 (.sib 4 none 0 (.d8 0x5e)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300089e3 4 1 (.sib 4 none 0 (.d8 0x5e))).toInstrSpec (mov_m8_r8_effect_step 0x300089e3 1 (by decide) (.sib 4 none 0 (.d8 0x5e)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f99 : InstrSpec 0x300089e7 [0x0F, 0xB6, 0x8C, 0x24, 0xB6, 0x00, 0x00, 0x00] (LoadPre 0x300089e7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb6)) s (0x300089e7 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300089e7 8 1 (.sib 4 none 0 (.d32 0xb6)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300089e7 8 1 (.sib 4 none 0 (.d32 0xb6))).toInstrSpec (movzx_r32_m8_effect_step 0x300089e7 1 (.sib 4 none 0 (.d32 0xb6)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 186) (RestInside.exec (n := 186) (ρ' := [(0, 91), (1, 184), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008987) f80 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 187) (RestInside.out (n := 187) f81 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 188) (ρ' := [(0, 91), (1, 187), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000898f) f81 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 189) (RestInside.out (n := 189) f82 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 190) (ρ' := [(0, 91), (1, 189), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008993) f82 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 191) (RestInside.exec (n := 191) (ρ' := [(0, 91), (1, 189), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008997) f83 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 192) (RestInside.out (n := 192) f84 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 193) (ρ' := [(0, 91), (1, 192), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000899f) f84 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 194) (RestInside.out (n := 194) f85 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 195) (ρ' := [(0, 91), (1, 194), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300089a3) f85 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 196) (RestInside.exec (n := 196) (ρ' := [(0, 91), (1, 194), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300089a7) f86 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 197) (RestInside.out (n := 197) f87 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 198) (ρ' := [(0, 91), (1, 197), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300089af) f87 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 199) (RestInside.out (n := 199) f88 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 200) (ρ' := [(0, 91), (1, 199), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300089b3) f88 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 201) (RestInside.exec (n := 201) (ρ' := [(0, 91), (1, 199), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300089b7) f89 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 202) (RestInside.out (n := 202) f90 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 203) (ρ' := [(0, 91), (1, 202), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300089bf) f90 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 204) (RestInside.out (n := 204) f91 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 205) (ρ' := [(0, 91), (1, 204), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300089c3) f91 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 206) (RestInside.exec (n := 206) (ρ' := [(0, 91), (1, 204), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300089c7) f92 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 207) (RestInside.out (n := 207) f93 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 208) (ρ' := [(0, 91), (1, 207), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300089cf) f93 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 209) (RestInside.out (n := 209) f94 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 210) (ρ' := [(0, 91), (1, 209), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300089d3) f94 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 211) (RestInside.exec (n := 211) (ρ' := [(0, 91), (1, 209), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300089d7) f95 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 212) (RestInside.out (n := 212) f96 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 213) (ρ' := [(0, 91), (1, 212), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300089df) f96 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 214) (RestInside.out (n := 214) f97 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 215) (ρ' := [(0, 91), (1, 214), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300089e3) f97 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 216) (RestInside.exec (n := 216) (ρ' := [(0, 91), (1, 214), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300089e7) f98 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 217) (RestInside.out (n := 217) f99 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 218) (ρ' := [(0, 91), (1, 217), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300089ef) f99 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l1087a5_5 code

theorem rest_l1087a5_3 [Bindings] (code : CodeMap) :
    Rest (n := 152) code lifted (codeRange 0x300087a5 bytes_l1087a5) [(0, 91), (1, 149), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]
      253 0x30008917 bytes_l1087a5_3 b_l1087a5_3 := by
  have f60 : InstrSpec 0x30008917 [0x0F, 0xB6, 0x8C, 0x24, 0xA9, 0x00, 0x00, 0x00] (LoadPre 0x30008917 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa9)) s (0x30008917 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008917 8 1 (.sib 4 none 0 (.d32 0xa9)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008917 8 1 (.sib 4 none 0 (.d32 0xa9))).toInstrSpec (movzx_r32_m8_effect_step 0x30008917 1 (.sib 4 none 0 (.d32 0xa9)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f61 : InstrSpec 0x3000891f [0x32, 0x4C, 0x28, 0x11] (LoadPre 0x3000891f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x11)) s (0x3000891f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000891f 4 1 (.sib 0 (some 5) 0 (.d8 0x11)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000891f 4 1 (.sib 0 (some 5) 0 (.d8 0x11))).toInstrSpec (xor_r8_m8_effect_step 0x3000891f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x11)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f62 : InstrSpec 0x30008923 [0x88, 0x4C, 0x24, 0x6A] (StorePre 0x30008923 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6a)) s (0x30008923 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008923 4 1 (.sib 4 none 0 (.d8 0x6a)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008923 4 1 (.sib 4 none 0 (.d8 0x6a))).toInstrSpec (mov_m8_r8_effect_step 0x30008923 1 (by decide) (.sib 4 none 0 (.d8 0x6a)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f63 : InstrSpec 0x30008927 [0x0F, 0xB6, 0x8C, 0x24, 0xAA, 0x00, 0x00, 0x00] (LoadPre 0x30008927 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xaa)) s (0x30008927 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008927 8 1 (.sib 4 none 0 (.d32 0xaa)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008927 8 1 (.sib 4 none 0 (.d32 0xaa))).toInstrSpec (movzx_r32_m8_effect_step 0x30008927 1 (.sib 4 none 0 (.d32 0xaa)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f64 : InstrSpec 0x3000892f [0x32, 0x4C, 0x28, 0x12] (LoadPre 0x3000892f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x12)) s (0x3000892f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000892f 4 1 (.sib 0 (some 5) 0 (.d8 0x12)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000892f 4 1 (.sib 0 (some 5) 0 (.d8 0x12))).toInstrSpec (xor_r8_m8_effect_step 0x3000892f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x12)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f65 : InstrSpec 0x30008933 [0x88, 0x4C, 0x24, 0x69] (StorePre 0x30008933 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x69)) s (0x30008933 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008933 4 1 (.sib 4 none 0 (.d8 0x69)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008933 4 1 (.sib 4 none 0 (.d8 0x69))).toInstrSpec (mov_m8_r8_effect_step 0x30008933 1 (by decide) (.sib 4 none 0 (.d8 0x69)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f66 : InstrSpec 0x30008937 [0x0F, 0xB6, 0x8C, 0x24, 0xAB, 0x00, 0x00, 0x00] (LoadPre 0x30008937 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xab)) s (0x30008937 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008937 8 1 (.sib 4 none 0 (.d32 0xab)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008937 8 1 (.sib 4 none 0 (.d32 0xab))).toInstrSpec (movzx_r32_m8_effect_step 0x30008937 1 (.sib 4 none 0 (.d32 0xab)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f67 : InstrSpec 0x3000893f [0x32, 0x4C, 0x28, 0x13] (LoadPre 0x3000893f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x13)) s (0x3000893f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000893f 4 1 (.sib 0 (some 5) 0 (.d8 0x13)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000893f 4 1 (.sib 0 (some 5) 0 (.d8 0x13))).toInstrSpec (xor_r8_m8_effect_step 0x3000893f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x13)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f68 : InstrSpec 0x30008943 [0x88, 0x4C, 0x24, 0x68] (StorePre 0x30008943 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x68)) s (0x30008943 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008943 4 1 (.sib 4 none 0 (.d8 0x68)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008943 4 1 (.sib 4 none 0 (.d8 0x68))).toInstrSpec (mov_m8_r8_effect_step 0x30008943 1 (by decide) (.sib 4 none 0 (.d8 0x68)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f69 : InstrSpec 0x30008947 [0x0F, 0xB6, 0x8C, 0x24, 0xAC, 0x00, 0x00, 0x00] (LoadPre 0x30008947 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xac)) s (0x30008947 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008947 8 1 (.sib 4 none 0 (.d32 0xac)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008947 8 1 (.sib 4 none 0 (.d32 0xac))).toInstrSpec (movzx_r32_m8_effect_step 0x30008947 1 (.sib 4 none 0 (.d32 0xac)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f70 : InstrSpec 0x3000894f [0x32, 0x4C, 0x28, 0x14] (LoadPre 0x3000894f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x14)) s (0x3000894f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000894f 4 1 (.sib 0 (some 5) 0 (.d8 0x14)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000894f 4 1 (.sib 0 (some 5) 0 (.d8 0x14))).toInstrSpec (xor_r8_m8_effect_step 0x3000894f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x14)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f71 : InstrSpec 0x30008953 [0x88, 0x4C, 0x24, 0x67] (StorePre 0x30008953 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x67)) s (0x30008953 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008953 4 1 (.sib 4 none 0 (.d8 0x67)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008953 4 1 (.sib 4 none 0 (.d8 0x67))).toInstrSpec (mov_m8_r8_effect_step 0x30008953 1 (by decide) (.sib 4 none 0 (.d8 0x67)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f72 : InstrSpec 0x30008957 [0x0F, 0xB6, 0x8C, 0x24, 0xAD, 0x00, 0x00, 0x00] (LoadPre 0x30008957 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xad)) s (0x30008957 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008957 8 1 (.sib 4 none 0 (.d32 0xad)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008957 8 1 (.sib 4 none 0 (.d32 0xad))).toInstrSpec (movzx_r32_m8_effect_step 0x30008957 1 (.sib 4 none 0 (.d32 0xad)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f73 : InstrSpec 0x3000895f [0x32, 0x4C, 0x28, 0x15] (LoadPre 0x3000895f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x15)) s (0x3000895f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000895f 4 1 (.sib 0 (some 5) 0 (.d8 0x15)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000895f 4 1 (.sib 0 (some 5) 0 (.d8 0x15))).toInstrSpec (xor_r8_m8_effect_step 0x3000895f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x15)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f74 : InstrSpec 0x30008963 [0x88, 0x4C, 0x24, 0x66] (StorePre 0x30008963 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x66)) s (0x30008963 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008963 4 1 (.sib 4 none 0 (.d8 0x66)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008963 4 1 (.sib 4 none 0 (.d8 0x66))).toInstrSpec (mov_m8_r8_effect_step 0x30008963 1 (by decide) (.sib 4 none 0 (.d8 0x66)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f75 : InstrSpec 0x30008967 [0x0F, 0xB6, 0x8C, 0x24, 0xAE, 0x00, 0x00, 0x00] (LoadPre 0x30008967 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xae)) s (0x30008967 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008967 8 1 (.sib 4 none 0 (.d32 0xae)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008967 8 1 (.sib 4 none 0 (.d32 0xae))).toInstrSpec (movzx_r32_m8_effect_step 0x30008967 1 (.sib 4 none 0 (.d32 0xae)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f76 : InstrSpec 0x3000896f [0x32, 0x4C, 0x28, 0x16] (LoadPre 0x3000896f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x16)) s (0x3000896f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000896f 4 1 (.sib 0 (some 5) 0 (.d8 0x16)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000896f 4 1 (.sib 0 (some 5) 0 (.d8 0x16))).toInstrSpec (xor_r8_m8_effect_step 0x3000896f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x16)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f77 : InstrSpec 0x30008973 [0x88, 0x4C, 0x24, 0x65] (StorePre 0x30008973 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x65)) s (0x30008973 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008973 4 1 (.sib 4 none 0 (.d8 0x65)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008973 4 1 (.sib 4 none 0 (.d8 0x65))).toInstrSpec (mov_m8_r8_effect_step 0x30008973 1 (by decide) (.sib 4 none 0 (.d8 0x65)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f78 : InstrSpec 0x30008977 [0x0F, 0xB6, 0x8C, 0x24, 0xAF, 0x00, 0x00, 0x00] (LoadPre 0x30008977 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xaf)) s (0x30008977 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008977 8 1 (.sib 4 none 0 (.d32 0xaf)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008977 8 1 (.sib 4 none 0 (.d32 0xaf))).toInstrSpec (movzx_r32_m8_effect_step 0x30008977 1 (.sib 4 none 0 (.d32 0xaf)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f79 : InstrSpec 0x3000897f [0x32, 0x4C, 0x28, 0x17] (LoadPre 0x3000897f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x17)) s (0x3000897f + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000897f 4 1 (.sib 0 (some 5) 0 (.d8 0x17)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000897f 4 1 (.sib 0 (some 5) 0 (.d8 0x17))).toInstrSpec (xor_r8_m8_effect_step 0x3000897f 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x17)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 152) (RestInside.out (n := 152) f60 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 153) (ρ' := [(0, 91), (1, 152), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000891f) f60 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 154) (RestInside.out (n := 154) f61 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 155) (ρ' := [(0, 91), (1, 154), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008923) f61 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 156) (RestInside.exec (n := 156) (ρ' := [(0, 91), (1, 154), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008927) f62 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 157) (RestInside.out (n := 157) f63 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 158) (ρ' := [(0, 91), (1, 157), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000892f) f63 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 159) (RestInside.out (n := 159) f64 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 160) (ρ' := [(0, 91), (1, 159), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008933) f64 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 161) (RestInside.exec (n := 161) (ρ' := [(0, 91), (1, 159), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008937) f65 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 162) (RestInside.out (n := 162) f66 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 163) (ρ' := [(0, 91), (1, 162), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000893f) f66 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 164) (RestInside.out (n := 164) f67 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 165) (ρ' := [(0, 91), (1, 164), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008943) f67 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 166) (RestInside.exec (n := 166) (ρ' := [(0, 91), (1, 164), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008947) f68 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 167) (RestInside.out (n := 167) f69 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 168) (ρ' := [(0, 91), (1, 167), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000894f) f69 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 169) (RestInside.out (n := 169) f70 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 170) (ρ' := [(0, 91), (1, 169), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008953) f70 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 171) (RestInside.exec (n := 171) (ρ' := [(0, 91), (1, 169), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008957) f71 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 172) (RestInside.out (n := 172) f72 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 173) (ρ' := [(0, 91), (1, 172), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000895f) f72 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 174) (RestInside.out (n := 174) f73 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 175) (ρ' := [(0, 91), (1, 174), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008963) f73 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 176) (RestInside.exec (n := 176) (ρ' := [(0, 91), (1, 174), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008967) f74 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 177) (RestInside.out (n := 177) f75 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 178) (ρ' := [(0, 91), (1, 177), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000896f) f75 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 179) (RestInside.out (n := 179) f76 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 180) (ρ' := [(0, 91), (1, 179), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008973) f76 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 181) (RestInside.exec (n := 181) (ρ' := [(0, 91), (1, 179), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008977) f77 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 182) (RestInside.out (n := 182) f78 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 183) (ρ' := [(0, 91), (1, 182), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000897f) f78 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 184) (RestInside.out (n := 184) f79 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 185) (ρ' := [(0, 91), (1, 184), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008983) f79 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l1087a5_4 code

theorem rest_l1087a5_2 [Bindings] (code : CodeMap) :
    Rest (n := 120) code lifted (codeRange 0x300087a5 bytes_l1087a5) [(0, 91), (1, 93), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]
      273 0x300088a9 bytes_l1087a5_2 b_l1087a5_2 := by
  have f40 : InstrSpec 0x300088a9 [0x44, 0x32, 0x74, 0x28, 0x09] (LoadPre 0x300088a9 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x9)) s (0x300088a9 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x300088a9 5 14 (.sib 0 (some 5) 0 (.d8 0x9)))
      [.gpr 14, .gpr 0, .gpr 5] [] [.reg 14, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300088a9 5 14 (.sib 0 (some 5) 0 (.d8 0x9))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300088a9 0x44 (by decide) 6 (.sib 0 (some 5) 0 (.d8 0x9)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f41 : InstrSpec 0x300088ae [0x44, 0x88, 0x74, 0x24, 0x6E] (StorePre 0x300088ae 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6e)) s (0x300088ae + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300088ae 5 14 (.sib 4 none 0 (.d8 0x6e)))
      [.gpr 14, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300088ae 5 14 (.sib 4 none 0 (.d8 0x6e))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300088ae 0x44 (by decide) 6 (.sib 4 none 0 (.d8 0x6e)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f42 : InstrSpec 0x300088b3 [0x44, 0x32, 0x7C, 0x28, 0x0A] (LoadPre 0x300088b3 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xa)) s (0x300088b3 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x300088b3 5 15 (.sib 0 (some 5) 0 (.d8 0xa)))
      [.gpr 15, .gpr 0, .gpr 5] [] [.reg 15, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300088b3 5 15 (.sib 0 (some 5) 0 (.d8 0xa))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300088b3 0x44 (by decide) 7 (.sib 0 (some 5) 0 (.d8 0xa)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f43 : InstrSpec 0x300088b8 [0x44, 0x88, 0x7C, 0x24, 0x6D] (StorePre 0x300088b8 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6d)) s (0x300088b8 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300088b8 5 15 (.sib 4 none 0 (.d8 0x6d)))
      [.gpr 15, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300088b8 5 15 (.sib 4 none 0 (.d8 0x6d))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300088b8 0x44 (by decide) 7 (.sib 4 none 0 (.d8 0x6d)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f44 : InstrSpec 0x300088bd [0x44, 0x32, 0x64, 0x28, 0x0B] (LoadPre 0x300088bd (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xb)) s (0x300088bd + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x300088bd 5 12 (.sib 0 (some 5) 0 (.d8 0xb)))
      [.gpr 12, .gpr 0, .gpr 5] [] [.reg 12, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300088bd 5 12 (.sib 0 (some 5) 0 (.d8 0xb))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300088bd 0x44 (by decide) 4 (.sib 0 (some 5) 0 (.d8 0xb)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f45 : InstrSpec 0x300088c2 [0x44, 0x88, 0x64, 0x24, 0x6C] (StorePre 0x300088c2 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6c)) s (0x300088c2 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300088c2 5 12 (.sib 4 none 0 (.d8 0x6c)))
      [.gpr 12, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300088c2 5 12 (.sib 4 none 0 (.d8 0x6c))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300088c2 0x44 (by decide) 4 (.sib 4 none 0 (.d8 0x6c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f46 : InstrSpec 0x300088c7 [0x44, 0x32, 0x6C, 0x28, 0x0C] (LoadPre 0x300088c7 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xc)) s (0x300088c7 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x300088c7 5 13 (.sib 0 (some 5) 0 (.d8 0xc)))
      [.gpr 13, .gpr 0, .gpr 5] [] [.reg 13, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300088c7 5 13 (.sib 0 (some 5) 0 (.d8 0xc))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300088c7 0x44 (by decide) 5 (.sib 0 (some 5) 0 (.d8 0xc)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f47 : InstrSpec 0x300088cc [0x44, 0x88, 0x6C, 0x24, 0x6B] (StorePre 0x300088cc 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6b)) s (0x300088cc + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x300088cc 5 13 (.sib 4 none 0 (.d8 0x6b)))
      [.gpr 13, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300088cc 5 13 (.sib 4 none 0 (.d8 0x6b))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300088cc 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x6b)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f48 : InstrSpec 0x300088d1 [0x0F, 0xB6, 0x8C, 0x24, 0x80, 0x00, 0x00, 0x00] (LoadPre 0x300088d1 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x300088d1 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300088d1 8 1 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300088d1 8 1 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (movzx_r32_m8_effect_step 0x300088d1 1 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f49 : InstrSpec 0x300088d9 [0x32, 0x4C, 0x28, 0x0D] (LoadPre 0x300088d9 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xd)) s (0x300088d9 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300088d9 4 1 (.sib 0 (some 5) 0 (.d8 0xd)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300088d9 4 1 (.sib 0 (some 5) 0 (.d8 0xd))).toInstrSpec (xor_r8_m8_effect_step 0x300088d9 1 (by decide) (.sib 0 (some 5) 0 (.d8 0xd)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f50 : InstrSpec 0x300088dd [0x88, 0x8C, 0x24, 0x80, 0x00, 0x00, 0x00] (StorePre 0x300088dd 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x300088dd + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x300088dd 7 1 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300088dd 7 1 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (mov_m8_r8_effect_step 0x300088dd 1 (by decide) (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f51 : InstrSpec 0x300088e4 [0x0F, 0xB6, 0x4C, 0x24, 0x78] (LoadPre 0x300088e4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x300088e4 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x300088e4 5 1 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300088e4 5 1 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (movzx_r32_m8_effect_step 0x300088e4 1 (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f52 : InstrSpec 0x300088e9 [0x32, 0x4C, 0x28, 0x0E] (LoadPre 0x300088e9 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xe)) s (0x300088e9 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300088e9 4 1 (.sib 0 (some 5) 0 (.d8 0xe)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300088e9 4 1 (.sib 0 (some 5) 0 (.d8 0xe))).toInstrSpec (xor_r8_m8_effect_step 0x300088e9 1 (by decide) (.sib 0 (some 5) 0 (.d8 0xe)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f53 : InstrSpec 0x300088ed [0x88, 0x4C, 0x24, 0x78] (StorePre 0x300088ed 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x300088ed + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300088ed 4 1 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300088ed 4 1 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (mov_m8_r8_effect_step 0x300088ed 1 (by decide) (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f54 : InstrSpec 0x300088f1 [0x0F, 0xB6, 0x8C, 0x24, 0x88, 0x00, 0x00, 0x00] (LoadPre 0x300088f1 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x300088f1 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300088f1 8 1 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300088f1 8 1 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (movzx_r32_m8_effect_step 0x300088f1 1 (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f55 : InstrSpec 0x300088f9 [0x32, 0x4C, 0x28, 0x0F] (LoadPre 0x300088f9 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0xf)) s (0x300088f9 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300088f9 4 1 (.sib 0 (some 5) 0 (.d8 0xf)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300088f9 4 1 (.sib 0 (some 5) 0 (.d8 0xf))).toInstrSpec (xor_r8_m8_effect_step 0x300088f9 1 (by decide) (.sib 0 (some 5) 0 (.d8 0xf)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f56 : InstrSpec 0x300088fd [0x88, 0x8C, 0x24, 0x88, 0x00, 0x00, 0x00] (StorePre 0x300088fd 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x300088fd + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x300088fd 7 1 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300088fd 7 1 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (mov_m8_r8_effect_step 0x300088fd 1 (by decide) (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f57 : InstrSpec 0x30008904 [0x0F, 0xB6, 0x8C, 0x24, 0x90, 0x00, 0x00, 0x00] (LoadPre 0x30008904 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s (0x30008904 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008904 8 1 (.sib 4 none 0 (.d32 0x90)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30008904 8 1 (.sib 4 none 0 (.d32 0x90))).toInstrSpec (movzx_r32_m8_effect_step 0x30008904 1 (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f58 : InstrSpec 0x3000890c [0x32, 0x4C, 0x28, 0x10] (LoadPre 0x3000890c (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x10)) s (0x3000890c + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000890c 4 1 (.sib 0 (some 5) 0 (.d8 0x10)))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000890c 4 1 (.sib 0 (some 5) 0 (.d8 0x10))).toInstrSpec (xor_r8_m8_effect_step 0x3000890c 1 (by decide) (.sib 0 (some 5) 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f59 : InstrSpec 0x30008910 [0x88, 0x8C, 0x24, 0x90, 0x00, 0x00, 0x00] (StorePre 0x30008910 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s (0x30008910 + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x30008910 7 1 (.sib 4 none 0 (.d32 0x90)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008910 7 1 (.sib 4 none 0 (.d32 0x90))).toInstrSpec (mov_m8_r8_effect_step 0x30008910 1 (by decide) (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 120) (RestInside.out (n := 120) f40 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 121) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 75), (13, 77), (14, 120), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300088ae) f40 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 122) (RestInside.exec (n := 122) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 75), (13, 77), (14, 120), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300088b3) f41 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 123) (RestInside.out (n := 123) f42 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 124) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 75), (13, 77), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300088b8) f42 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 125) (RestInside.exec (n := 125) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 75), (13, 77), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300088bd) f43 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 126) (RestInside.out (n := 126) f44 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 127) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 77), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300088c2) f44 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 128) (RestInside.exec (n := 128) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 77), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300088c7) f45 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 129) (RestInside.out (n := 129) f46 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 130) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300088cc) f46 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 131) (RestInside.exec (n := 131) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300088d1) f47 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 132) (RestInside.out (n := 132) f48 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 133) (ρ' := [(0, 91), (1, 132), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300088d9) f48 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 134) (RestInside.out (n := 134) f49 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 135) (ρ' := [(0, 91), (1, 134), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300088dd) f49 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 136) (RestInside.exec (n := 136) (ρ' := [(0, 91), (1, 134), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300088e4) f50 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 137) (RestInside.out (n := 137) f51 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 138) (ρ' := [(0, 91), (1, 137), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300088e9) f51 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 139) (RestInside.out (n := 139) f52 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 140) (ρ' := [(0, 91), (1, 139), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300088ed) f52 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 141) (RestInside.exec (n := 141) (ρ' := [(0, 91), (1, 139), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300088f1) f53 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 142) (RestInside.out (n := 142) f54 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 143) (ρ' := [(0, 91), (1, 142), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300088f9) f54 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 144) (RestInside.out (n := 144) f55 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 145) (ρ' := [(0, 91), (1, 144), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300088fd) f55 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 146) (RestInside.exec (n := 146) (ρ' := [(0, 91), (1, 144), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008904) f56 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 147) (RestInside.out (n := 147) f57 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 148) (ρ' := [(0, 91), (1, 147), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000890c) f57 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 149) (RestInside.out (n := 149) f58 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 150) (ρ' := [(0, 91), (1, 149), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008910) f58 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 151) (RestInside.exec (n := 151) (ρ' := [(0, 91), (1, 149), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 126), (13, 129), (14, 120), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008917) f59 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l1087a5_3 code

theorem rest_l1087a5_1 [Bindings] (code : CodeMap) :
    Rest (n := 90) code lifted (codeRange 0x300087a5 bytes_l1087a5) [(0, 88), (1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]
      293 0x30008847 bytes_l1087a5_1 b_l1087a5_1 := by
  have f20 : InstrSpec 0x30008847 [0x88, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00] (StorePre 0x30008847 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s (0x30008847 + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x30008847 7 0 (.sib 4 none 0 (.d32 0x90)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008847 7 0 (.sib 4 none 0 (.d32 0x90))).toInstrSpec (mov_m8_r8_effect_step 0x30008847 0 (by decide) (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f21 : InstrSpec 0x3000884e [0x48, 0x8B, 0x84, 0x24, 0xF0, 0x00, 0x00, 0x00] (LoadPre 0x3000884e (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xf0)) s (0x3000884e + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x3000884e 0 (.sib 4 none 0 (.d32 0xf0)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x3000884e 0 (.sib 4 none 0 (.d32 0xf0))).toInstrSpec (mov_r64_m64_effect_step 0x3000884e 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0xf0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f22 : InstrSpec 0x30008856 [0x32, 0x0C, 0x28] (LoadPre 0x30008856 (fun s => AddrMode.addr (.sib 0 (some 5) 0 .none) s (0x30008856 + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x30008856 3 1 (.sib 0 (some 5) 0 .none))
      [.gpr 1, .gpr 0, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008856 3 1 (.sib 0 (some 5) 0 .none)).toInstrSpec (xor_r8_m8_effect_step 0x30008856 1 (by decide) (.sib 0 (some 5) 0 .none) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f23 : InstrSpec 0x30008859 [0x88, 0x4C, 0x24, 0x77] (StorePre 0x30008859 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x77)) s (0x30008859 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008859 4 1 (.sib 4 none 0 (.d8 0x77)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008859 4 1 (.sib 4 none 0 (.d8 0x77))).toInstrSpec (mov_m8_r8_effect_step 0x30008859 1 (by decide) (.sib 4 none 0 (.d8 0x77)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f24 : InstrSpec 0x3000885d [0x32, 0x54, 0x28, 0x01] (LoadPre 0x3000885d (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x1)) s (0x3000885d + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000885d 4 2 (.sib 0 (some 5) 0 (.d8 0x1)))
      [.gpr 2, .gpr 0, .gpr 5] [] [.reg 2, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000885d 4 2 (.sib 0 (some 5) 0 (.d8 0x1))).toInstrSpec (xor_r8_m8_effect_step 0x3000885d 2 (by decide) (.sib 0 (some 5) 0 (.d8 0x1)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f25 : InstrSpec 0x30008861 [0x88, 0x54, 0x24, 0x76] (StorePre 0x30008861 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x76)) s (0x30008861 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30008861 4 2 (.sib 4 none 0 (.d8 0x76)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008861 4 2 (.sib 4 none 0 (.d8 0x76))).toInstrSpec (mov_m8_r8_effect_step 0x30008861 2 (by decide) (.sib 4 none 0 (.d8 0x76)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f26 : InstrSpec 0x30008865 [0x40, 0x32, 0x74, 0x28, 0x02] (LoadPre 0x30008865 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x2)) s (0x30008865 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x30008865 5 6 (.sib 0 (some 5) 0 (.d8 0x2)))
      [.gpr 6, .gpr 0, .gpr 5] [] [.reg 6, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008865 5 6 (.sib 0 (some 5) 0 (.d8 0x2))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008865 0x40 (by decide) 6 (.sib 0 (some 5) 0 (.d8 0x2)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f27 : InstrSpec 0x3000886a [0x40, 0x88, 0x74, 0x24, 0x75] (StorePre 0x3000886a 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x75)) s (0x3000886a + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x3000886a 5 6 (.sib 4 none 0 (.d8 0x75)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000886a 5 6 (.sib 4 none 0 (.d8 0x75))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000886a 0x40 (by decide) 6 (.sib 4 none 0 (.d8 0x75)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f28 : InstrSpec 0x3000886f [0x40, 0x32, 0x7C, 0x28, 0x03] (LoadPre 0x3000886f (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x3)) s (0x3000886f + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x3000886f 5 7 (.sib 0 (some 5) 0 (.d8 0x3)))
      [.gpr 7, .gpr 0, .gpr 5] [] [.reg 7, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000886f 5 7 (.sib 0 (some 5) 0 (.d8 0x3))).toInstrSpec (xor_r8_m8_rex_effect_step 0x3000886f 0x40 (by decide) 7 (.sib 0 (some 5) 0 (.d8 0x3)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f29 : InstrSpec 0x30008874 [0x40, 0x88, 0x7C, 0x24, 0x74] (StorePre 0x30008874 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x74)) s (0x30008874 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008874 5 7 (.sib 4 none 0 (.d8 0x74)))
      [.gpr 7, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008874 5 7 (.sib 4 none 0 (.d8 0x74))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008874 0x40 (by decide) 7 (.sib 4 none 0 (.d8 0x74)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f30 : InstrSpec 0x30008879 [0x44, 0x32, 0x44, 0x28, 0x04] (LoadPre 0x30008879 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x4)) s (0x30008879 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x30008879 5 8 (.sib 0 (some 5) 0 (.d8 0x4)))
      [.gpr 8, .gpr 0, .gpr 5] [] [.reg 8, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008879 5 8 (.sib 0 (some 5) 0 (.d8 0x4))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008879 0x44 (by decide) 0 (.sib 0 (some 5) 0 (.d8 0x4)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f31 : InstrSpec 0x3000887e [0x44, 0x88, 0x44, 0x24, 0x73] (StorePre 0x3000887e 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x73)) s (0x3000887e + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x3000887e 5 8 (.sib 4 none 0 (.d8 0x73)))
      [.gpr 8, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000887e 5 8 (.sib 4 none 0 (.d8 0x73))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000887e 0x44 (by decide) 0 (.sib 4 none 0 (.d8 0x73)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f32 : InstrSpec 0x30008883 [0x44, 0x32, 0x4C, 0x28, 0x05] (LoadPre 0x30008883 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x5)) s (0x30008883 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x30008883 5 9 (.sib 0 (some 5) 0 (.d8 0x5)))
      [.gpr 9, .gpr 0, .gpr 5] [] [.reg 9, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008883 5 9 (.sib 0 (some 5) 0 (.d8 0x5))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008883 0x44 (by decide) 1 (.sib 0 (some 5) 0 (.d8 0x5)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f33 : InstrSpec 0x30008888 [0x44, 0x88, 0x4C, 0x24, 0x72] (StorePre 0x30008888 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x72)) s (0x30008888 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008888 5 9 (.sib 4 none 0 (.d8 0x72)))
      [.gpr 9, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008888 5 9 (.sib 4 none 0 (.d8 0x72))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008888 0x44 (by decide) 1 (.sib 4 none 0 (.d8 0x72)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f34 : InstrSpec 0x3000888d [0x44, 0x32, 0x54, 0x28, 0x06] (LoadPre 0x3000888d (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x6)) s (0x3000888d + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x3000888d 5 10 (.sib 0 (some 5) 0 (.d8 0x6)))
      [.gpr 10, .gpr 0, .gpr 5] [] [.reg 10, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000888d 5 10 (.sib 0 (some 5) 0 (.d8 0x6))).toInstrSpec (xor_r8_m8_rex_effect_step 0x3000888d 0x44 (by decide) 2 (.sib 0 (some 5) 0 (.d8 0x6)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f35 : InstrSpec 0x30008892 [0x44, 0x88, 0x54, 0x24, 0x71] (StorePre 0x30008892 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x71)) s (0x30008892 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30008892 5 10 (.sib 4 none 0 (.d8 0x71)))
      [.gpr 10, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008892 5 10 (.sib 4 none 0 (.d8 0x71))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30008892 0x44 (by decide) 2 (.sib 4 none 0 (.d8 0x71)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f36 : InstrSpec 0x30008897 [0x44, 0x32, 0x5C, 0x28, 0x07] (LoadPre 0x30008897 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x7)) s (0x30008897 + BitVec.ofNat 64 5)) 1) (xorR8M8Effect 0x30008897 5 11 (.sib 0 (some 5) 0 (.d8 0x7)))
      [.gpr 11, .gpr 0, .gpr 5] [] [.reg 11, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30008897 5 11 (.sib 0 (some 5) 0 (.d8 0x7))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30008897 0x44 (by decide) 3 (.sib 0 (some 5) 0 (.d8 0x7)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f37 : InstrSpec 0x3000889c [0x44, 0x88, 0x5C, 0x24, 0x70] (StorePre 0x3000889c 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s (0x3000889c + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x3000889c 5 11 (.sib 4 none 0 (.d8 0x70)))
      [.gpr 11, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000889c 5 11 (.sib 4 none 0 (.d8 0x70))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000889c 0x44 (by decide) 3 (.sib 4 none 0 (.d8 0x70)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f38 : InstrSpec 0x300088a1 [0x32, 0x5C, 0x28, 0x08] (LoadPre 0x300088a1 (fun s => AddrMode.addr (.sib 0 (some 5) 0 (.d8 0x8)) s (0x300088a1 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300088a1 4 3 (.sib 0 (some 5) 0 (.d8 0x8)))
      [.gpr 3, .gpr 0, .gpr 5] [] [.reg 3, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300088a1 4 3 (.sib 0 (some 5) 0 (.d8 0x8))).toInstrSpec (xor_r8_m8_effect_step 0x300088a1 3 (by decide) (.sib 0 (some 5) 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f39 : InstrSpec 0x300088a5 [0x88, 0x5C, 0x24, 0x6F] (StorePre 0x300088a5 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x6f)) s (0x300088a5 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300088a5 4 3 (.sib 4 none 0 (.d8 0x6f)))
      [.gpr 3, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x300088a5 4 3 (.sib 4 none 0 (.d8 0x6f))).toInstrSpec (mov_m8_r8_effect_step 0x300088a5 3 (by decide) (.sib 4 none 0 (.d8 0x6f)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 90) (RestInside.exec (n := 90) (ρ' := [(0, 88), (1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000884e) f20 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 91) (RestInside.out (n := 91) f21 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 92) (ρ' := [(0, 91), (1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008856) f21 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 93) (RestInside.out (n := 93) f22 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 94) (ρ' := [(0, 91), (1, 93), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008859) f22 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 95) (RestInside.exec (n := 95) (ρ' := [(0, 91), (1, 93), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000885d) f23 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 96) (RestInside.out (n := 96) f24 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 97) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008861) f24 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 98) (RestInside.exec (n := 98) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008865) f25 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 99) (RestInside.out (n := 99) f26 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 100) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000886a) f26 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 101) (RestInside.exec (n := 101) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000886f) f27 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 102) (RestInside.out (n := 102) f28 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 103) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 102), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008874) f28 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 104) (RestInside.exec (n := 104) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 102), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008879) f29 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 105) (RestInside.out (n := 105) f30 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 106) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000887e) f30 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 107) (RestInside.exec (n := 107) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008883) f31 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 108) (RestInside.out (n := 108) f32 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 109) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008888) f32 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 110) (RestInside.exec (n := 110) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000888d) f33 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 111) (RestInside.out (n := 111) f34 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 112) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008892) f34 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 113) (RestInside.exec (n := 113) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008897) f35 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 114) (RestInside.out (n := 114) f36 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 115) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000889c) f36 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 116) (RestInside.exec (n := 116) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 69), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300088a1) f37 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 117) (RestInside.out (n := 117) f38 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 118) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300088a5) f38 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 119) (RestInside.exec (n := 119) (ρ' := [(0, 91), (1, 93), (2, 96), (3, 117), (4, 4), (5, 5), (6, 99), (7, 102), (8, 105), (9, 108), (10, 111), (11, 114), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300088a9) f39 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l1087a5_2 code

theorem rest_l1087a5 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x300087a5 bytes_l1087a5) (entryMap (live .l1087a5))
      313 0x300087a5 bytes_l1087a5 b_l1087a5 := by
  have f0 : InstrSpec 0x300087a5 [0x0F, 0xB6, 0x8C, 0x24, 0x98, 0x00, 0x00, 0x00] (LoadPre 0x300087a5 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x98)) s (0x300087a5 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300087a5 8 1 (.sib 4 none 0 (.d32 0x98)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300087a5 8 1 (.sib 4 none 0 (.d32 0x98))).toInstrSpec (movzx_r32_m8_effect_step 0x300087a5 1 (.sib 4 none 0 (.d32 0x98)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x300087ad [0x0F, 0xB6, 0x94, 0x24, 0x99, 0x00, 0x00, 0x00] (LoadPre 0x300087ad (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x99)) s (0x300087ad + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300087ad 8 2 (.sib 4 none 0 (.d32 0x99)))
      [.gpr 4] [] [.reg 2, .rip] :=
    (movzxR32M8Effect_footprint 0x300087ad 8 2 (.sib 4 none 0 (.d32 0x99))).toInstrSpec (movzx_r32_m8_effect_step 0x300087ad 2 (.sib 4 none 0 (.d32 0x99)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f2 : InstrSpec 0x300087b5 [0x0F, 0xB6, 0xB4, 0x24, 0x9A, 0x00, 0x00, 0x00] (LoadPre 0x300087b5 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x9a)) s (0x300087b5 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300087b5 8 6 (.sib 4 none 0 (.d32 0x9a)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x300087b5 8 6 (.sib 4 none 0 (.d32 0x9a))).toInstrSpec (movzx_r32_m8_effect_step 0x300087b5 6 (.sib 4 none 0 (.d32 0x9a)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x300087bd [0x0F, 0xB6, 0xBC, 0x24, 0x9B, 0x00, 0x00, 0x00] (LoadPre 0x300087bd (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x9b)) s (0x300087bd + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300087bd 8 7 (.sib 4 none 0 (.d32 0x9b)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (movzxR32M8Effect_footprint 0x300087bd 8 7 (.sib 4 none 0 (.d32 0x9b))).toInstrSpec (movzx_r32_m8_effect_step 0x300087bd 7 (.sib 4 none 0 (.d32 0x9b)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f4 : InstrSpec 0x300087c5 [0x44, 0x0F, 0xB6, 0x84, 0x24, 0x9C, 0x00, 0x00, 0x00] (LoadPre 0x300087c5 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x9c)) s (0x300087c5 + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x300087c5 9 8 (.sib 4 none 0 (.d32 0x9c)))
      [.gpr 4] [] [.reg 8, .rip] :=
    (movzxR32M8Effect_footprint 0x300087c5 9 8 (.sib 4 none 0 (.d32 0x9c))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300087c5 0x44 (by decide) 0 (.sib 4 none 0 (.d32 0x9c)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x300087ce [0x44, 0x0F, 0xB6, 0x8C, 0x24, 0x9D, 0x00, 0x00, 0x00] (LoadPre 0x300087ce (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x9d)) s (0x300087ce + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x300087ce 9 9 (.sib 4 none 0 (.d32 0x9d)))
      [.gpr 4] [] [.reg 9, .rip] :=
    (movzxR32M8Effect_footprint 0x300087ce 9 9 (.sib 4 none 0 (.d32 0x9d))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300087ce 0x44 (by decide) 1 (.sib 4 none 0 (.d32 0x9d)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f6 : InstrSpec 0x300087d7 [0x44, 0x0F, 0xB6, 0x94, 0x24, 0x9E, 0x00, 0x00, 0x00] (LoadPre 0x300087d7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x9e)) s (0x300087d7 + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x300087d7 9 10 (.sib 4 none 0 (.d32 0x9e)))
      [.gpr 4] [] [.reg 10, .rip] :=
    (movzxR32M8Effect_footprint 0x300087d7 9 10 (.sib 4 none 0 (.d32 0x9e))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300087d7 0x44 (by decide) 2 (.sib 4 none 0 (.d32 0x9e)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f7 : InstrSpec 0x300087e0 [0x44, 0x0F, 0xB6, 0x9C, 0x24, 0x9F, 0x00, 0x00, 0x00] (LoadPre 0x300087e0 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x9f)) s (0x300087e0 + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x300087e0 9 11 (.sib 4 none 0 (.d32 0x9f)))
      [.gpr 4] [] [.reg 11, .rip] :=
    (movzxR32M8Effect_footprint 0x300087e0 9 11 (.sib 4 none 0 (.d32 0x9f))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300087e0 0x44 (by decide) 3 (.sib 4 none 0 (.d32 0x9f)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f8 : InstrSpec 0x300087e9 [0x0F, 0xB6, 0x9C, 0x24, 0xA0, 0x00, 0x00, 0x00] (LoadPre 0x300087e9 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa0)) s (0x300087e9 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300087e9 8 3 (.sib 4 none 0 (.d32 0xa0)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (movzxR32M8Effect_footprint 0x300087e9 8 3 (.sib 4 none 0 (.d32 0xa0))).toInstrSpec (movzx_r32_m8_effect_step 0x300087e9 3 (.sib 4 none 0 (.d32 0xa0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f9 : InstrSpec 0x300087f1 [0x44, 0x0F, 0xB6, 0xB4, 0x24, 0xA1, 0x00, 0x00, 0x00] (LoadPre 0x300087f1 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa1)) s (0x300087f1 + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x300087f1 9 14 (.sib 4 none 0 (.d32 0xa1)))
      [.gpr 4] [] [.reg 14, .rip] :=
    (movzxR32M8Effect_footprint 0x300087f1 9 14 (.sib 4 none 0 (.d32 0xa1))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300087f1 0x44 (by decide) 6 (.sib 4 none 0 (.d32 0xa1)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f10 : InstrSpec 0x300087fa [0x44, 0x0F, 0xB6, 0xBC, 0x24, 0xA2, 0x00, 0x00, 0x00] (LoadPre 0x300087fa (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa2)) s (0x300087fa + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x300087fa 9 15 (.sib 4 none 0 (.d32 0xa2)))
      [.gpr 4] [] [.reg 15, .rip] :=
    (movzxR32M8Effect_footprint 0x300087fa 9 15 (.sib 4 none 0 (.d32 0xa2))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300087fa 0x44 (by decide) 7 (.sib 4 none 0 (.d32 0xa2)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f11 : InstrSpec 0x30008803 [0x44, 0x0F, 0xB6, 0xA4, 0x24, 0xA3, 0x00, 0x00, 0x00] (LoadPre 0x30008803 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa3)) s (0x30008803 + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x30008803 9 12 (.sib 4 none 0 (.d32 0xa3)))
      [.gpr 4] [] [.reg 12, .rip] :=
    (movzxR32M8Effect_footprint 0x30008803 9 12 (.sib 4 none 0 (.d32 0xa3))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30008803 0x44 (by decide) 4 (.sib 4 none 0 (.d32 0xa3)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f12 : InstrSpec 0x3000880c [0x44, 0x0F, 0xB6, 0xAC, 0x24, 0xA4, 0x00, 0x00, 0x00] (LoadPre 0x3000880c (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa4)) s (0x3000880c + BitVec.ofNat 64 9)) 1) (movzxR32M8Effect 0x3000880c 9 13 (.sib 4 none 0 (.d32 0xa4)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x3000880c 9 13 (.sib 4 none 0 (.d32 0xa4))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000880c 0x44 (by decide) 5 (.sib 4 none 0 (.d32 0xa4)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f13 : InstrSpec 0x30008815 [0x0F, 0xB6, 0x84, 0x24, 0xA5, 0x00, 0x00, 0x00] (LoadPre 0x30008815 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa5)) s (0x30008815 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008815 8 0 (.sib 4 none 0 (.d32 0xa5)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movzxR32M8Effect_footprint 0x30008815 8 0 (.sib 4 none 0 (.d32 0xa5))).toInstrSpec (movzx_r32_m8_effect_step 0x30008815 0 (.sib 4 none 0 (.d32 0xa5)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f14 : InstrSpec 0x3000881d [0x88, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00] (StorePre 0x3000881d 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x3000881d + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x3000881d 7 0 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000881d 7 0 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (mov_m8_r8_effect_step 0x3000881d 0 (by decide) (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f15 : InstrSpec 0x30008824 [0x0F, 0xB6, 0x84, 0x24, 0xA6, 0x00, 0x00, 0x00] (LoadPre 0x30008824 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa6)) s (0x30008824 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008824 8 0 (.sib 4 none 0 (.d32 0xa6)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movzxR32M8Effect_footprint 0x30008824 8 0 (.sib 4 none 0 (.d32 0xa6))).toInstrSpec (movzx_r32_m8_effect_step 0x30008824 0 (.sib 4 none 0 (.d32 0xa6)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f16 : InstrSpec 0x3000882c [0x88, 0x44, 0x24, 0x78] (StorePre 0x3000882c 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x3000882c + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000882c 4 0 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000882c 4 0 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (mov_m8_r8_effect_step 0x3000882c 0 (by decide) (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f17 : InstrSpec 0x30008830 [0x0F, 0xB6, 0x84, 0x24, 0xA7, 0x00, 0x00, 0x00] (LoadPre 0x30008830 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa7)) s (0x30008830 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30008830 8 0 (.sib 4 none 0 (.d32 0xa7)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movzxR32M8Effect_footprint 0x30008830 8 0 (.sib 4 none 0 (.d32 0xa7))).toInstrSpec (movzx_r32_m8_effect_step 0x30008830 0 (.sib 4 none 0 (.d32 0xa7)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f18 : InstrSpec 0x30008838 [0x88, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00] (StorePre 0x30008838 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x30008838 + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x30008838 7 0 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30008838 7 0 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (mov_m8_r8_effect_step 0x30008838 0 (by decide) (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f19 : InstrSpec 0x3000883f [0x0F, 0xB6, 0x84, 0x24, 0xA8, 0x00, 0x00, 0x00] (LoadPre 0x3000883f (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa8)) s (0x3000883f + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x3000883f 8 0 (.sib 4 none 0 (.d32 0xa8)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movzxR32M8Effect_footprint 0x3000883f 8 0 (.sib 4 none 0 (.d32 0xa8))).toInstrSpec (movzx_r32_m8_effect_step 0x3000883f 0 (.sib 4 none 0 (.d32 0xa8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(1, 53), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300087ad) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(1, 53), (2, 55), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300087b5) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(1, 53), (2, 55), (4, 4), (5, 5), (6, 57), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300087bd) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(1, 53), (2, 55), (4, 4), (5, 5), (6, 57), (7, 59), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300087c5) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(1, 53), (2, 55), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300087ce) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(1, 53), (2, 55), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300087d7) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f6 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(1, 53), (2, 55), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300087e0) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f7 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 68) (ρ' := [(1, 53), (2, 55), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300087e9) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 69) (RestInside.out (n := 69) f8 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 70) (ρ' := [(1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300087f1) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f9 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (14, 71), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300087fa) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f10 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008803) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f11 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000880c) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f12 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008815) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f13 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 79), (1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000881d) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.exec (n := 81) (ρ' := [(0, 79), (1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008824) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 82) (RestInside.out (n := 82) f15 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 83) (ρ' := [(0, 82), (1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000882c) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 84) (RestInside.exec (n := 84) (ρ' := [(0, 82), (1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008830) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 85) (RestInside.out (n := 85) f17 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 86) (ρ' := [(0, 85), (1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008838) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 87) (RestInside.exec (n := 87) (ρ' := [(0, 85), (1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000883f) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 88) (RestInside.out (n := 88) f19 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 89) (ρ' := [(0, 88), (1, 53), (2, 55), (3, 69), (4, 4), (5, 5), (6, 57), (7, 59), (8, 61), (9, 63), (10, 65), (11, 67), (12, 75), (13, 77), (14, 71), (15, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008847) f19 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l1087a5_1 code

theorem block_l1087a5 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l1087a5 :=
  Rest.liftedBlock (rest_l1087a5 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l1087a5 x hx)

theorem rest_l108e98_2 [Bindings] (code : CodeMap) :
    Rest (n := 108) code lifted (codeRange 0x30008e98 bytes_l108e98) [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]
      4 0x30008f8b bytes_l108e98_2 b_l108e98_2 := by
  have f40 : InstrSpec 0x30008f8b [0xBE, 0x08, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30008f8b) (movR32Imm32Effect 0x30008f8b 5 6 0x8)
      [] [] [.reg 6, .rip] :=
    (movR32Imm32Effect_footprint 0x30008f8b 5 6 0x8).toInstrSpec (mov_r32_imm32_effect_step 0x30008f8b 0xbe (by decide) 0x8) pre_rip
  have f41 : InstrSpec 0x30008f90 [0x48, 0x8D, 0x7C, 0x24, 0x08] (fun s => s.RIP = 0x30008f90) (leaR64Effect 0x30008f90 7 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (leaR64Effect_footprint 0x30008f90 7 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (lea_r64_effect_step 0x30008f90 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) pre_rip
  have f42 : InstrSpec 0x30008f95 [0x48, 0x8D, 0x94, 0x24, 0x00, 0x01, 0x00, 0x00] (fun s => s.RIP = 0x30008f95) (leaR64Effect 0x30008f95 2 (.sib 4 none 0 (.d32 0x100)))
      [.gpr 4] [] [.reg 2, .rip] :=
    (leaR64Effect_footprint 0x30008f95 2 (.sib 4 none 0 (.d32 0x100))).toInstrSpec (lea_r64_effect_step 0x30008f95 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x100)) (by decide) (by decide) (by decide)) pre_rip
  have f43 : InstrSpec 0x30008f9d [0xE8, 0xEE, 0x16, 0x00, 0x00] (PushPre 0x30008f9d 5) (callEffect (fun _ => 0x3000a690) 0x30008fa2)
      [.gpr 4] [] [.reg 4, .rip] :=
    (callEffect_footprint 0x30008f9d 0x3000a690 0x30008fa2).toInstrSpec (call_rel32_effect_step 0x30008f9d 0x16ee (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 108) (RestInside.out (n := 108) f40 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 109) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 108), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f90) f40 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 110) (RestInside.out (n := 110) f41 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 111) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 108), (7, 110), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f95) f41 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 112) (RestInside.out (n := 112) f42 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 113) (ρ' := [(0, 93), (1, 57), (2, 112), (3, 3), (4, 4), (5, 5), (6, 108), (7, 110), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f9d) f42 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 114) (RestInside.out (n := 114) f43 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 115) (ρ' := [(0, 93), (1, 57), (2, 112), (3, 3), (4, 114), (5, 5), (6, 108), (7, 110), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000a690) f43 (fun _ _ => rfl) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 116) (by decide) (by decide) rfl rfl

theorem rest_l108e98_1 [Bindings] (code : CodeMap) :
    Rest (n := 84) code lifted (codeRange 0x30008e98 bytes_l108e98) [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]
      24 0x30008f03 bytes_l108e98_1 b_l108e98_1 := by
  have f20 : InstrSpec 0x30008f03 [0x89, 0x94, 0x24, 0x24, 0x01, 0x00, 0x00] (StorePre 0x30008f03 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x124)) s (0x30008f03 + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30008f03 2 (.sib 4 none 0 (.d32 0x124)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30008f03 2 (.sib 4 none 0 (.d32 0x124))).toInstrSpec (mov_m32_r32_low_effect_step 0x30008f03 2 (.sib 4 none 0 (.d32 0x124)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f21 : InstrSpec 0x30008f0a [0x89, 0xB4, 0x24, 0x28, 0x01, 0x00, 0x00] (StorePre 0x30008f0a 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x128)) s (0x30008f0a + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30008f0a 6 (.sib 4 none 0 (.d32 0x128)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30008f0a 6 (.sib 4 none 0 (.d32 0x128))).toInstrSpec (mov_m32_r32_low_effect_step 0x30008f0a 6 (.sib 4 none 0 (.d32 0x128)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f22 : InstrSpec 0x30008f11 [0x44, 0x89, 0x84, 0x24, 0x2C, 0x01, 0x00, 0x00] (StorePre 0x30008f11 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x12c)) s (0x30008f11 + BitVec.ofNat 64 8)) 4) (movM32R32Effect 0x30008f11 8 (.sib 4 none 0 (.d32 0x12c)))
      [.gpr 8, .gpr 4] [] [.rip] :=
    (movM32R32Effect_footprint 0x30008f11 8 (.sib 4 none 0 (.d32 0x12c))).toInstrSpec (mov_m32_r32_effect_step 0x30008f11 0x44 (by decide) 0 (.sib 4 none 0 (.d32 0x12c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f23 : InstrSpec 0x30008f19 [0x01, 0xC7] (fun s => s.RIP = 0x30008f19) (addR32R32Effect 0x30008f19 2 7 0)
      [.gpr 7, .gpr 0] [] [.reg 7, .flags, .rip] :=
    (addR32R32Effect_footprint 0x30008f19 2 7 0).toInstrSpec (add_r32_r32_effect_step 0x30008f19 0xc7 (by decide)) pre_rip
  have f24 : InstrSpec 0x30008f1b [0x83, 0xC7, 0x03] (fun s => s.RIP = 0x30008f1b) (addR32Imm8Effect 0x30008f1b 3 7 0x3)
      [.gpr 7] [] [.reg 7, .flags, .rip] :=
    (addR32Imm8Effect_footprint 0x30008f1b 3 7 0x3).toInstrSpec (add_r32_imm8_effect_step 0x30008f1b 0xc7 0x3 (by decide) (by decide)) pre_rip
  have f25 : InstrSpec 0x30008f1e [0x0F, 0xCF] (fun s => s.RIP = 0x30008f1e) (bswapR32Effect 0x30008f1e 2 7)
      [.gpr 7] [] [.reg 7, .rip] :=
    (bswapR32Effect_footprint 0x30008f1e 2 7).toInstrSpec (bswap_r32_effect_step 0x30008f1e 0xcf (by decide)) pre_rip
  have f26 : InstrSpec 0x30008f20 [0x83, 0xC0, 0x04] (fun s => s.RIP = 0x30008f20) (addR32Imm8Effect 0x30008f20 3 0 0x4)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    (addR32Imm8Effect_footprint 0x30008f20 3 0 0x4).toInstrSpec (add_r32_imm8_effect_step 0x30008f20 0xc0 0x4 (by decide) (by decide)) pre_rip
  have f27 : InstrSpec 0x30008f23 [0x41, 0x89, 0x41, 0x10] (StorePre 0x30008f23 4 (fun s => AddrMode.addr (.base 9 (.d8 0x10)) s (0x30008f23 + BitVec.ofNat 64 4)) 4) (movM32R32Effect 0x30008f23 0 (.base 9 (.d8 0x10)))
      [.gpr 0, .gpr 9] [] [.rip] :=
    (movM32R32Effect_footprint 0x30008f23 0 (.base 9 (.d8 0x10))).toInstrSpec (mov_m32_r32_effect_step 0x30008f23 0x41 (by decide) 0 (.base 9 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f28 : InstrSpec 0x30008f27 [0x89, 0x8C, 0x24, 0x30, 0x01, 0x00, 0x00] (StorePre 0x30008f27 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x130)) s (0x30008f27 + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30008f27 1 (.sib 4 none 0 (.d32 0x130)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30008f27 1 (.sib 4 none 0 (.d32 0x130))).toInstrSpec (mov_m32_r32_low_effect_step 0x30008f27 1 (.sib 4 none 0 (.d32 0x130)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f29 : InstrSpec 0x30008f2e [0x89, 0x94, 0x24, 0x34, 0x01, 0x00, 0x00] (StorePre 0x30008f2e 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x134)) s (0x30008f2e + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30008f2e 2 (.sib 4 none 0 (.d32 0x134)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30008f2e 2 (.sib 4 none 0 (.d32 0x134))).toInstrSpec (mov_m32_r32_low_effect_step 0x30008f2e 2 (.sib 4 none 0 (.d32 0x134)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f30 : InstrSpec 0x30008f35 [0x89, 0xB4, 0x24, 0x38, 0x01, 0x00, 0x00] (StorePre 0x30008f35 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x138)) s (0x30008f35 + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30008f35 6 (.sib 4 none 0 (.d32 0x138)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30008f35 6 (.sib 4 none 0 (.d32 0x138))).toInstrSpec (mov_m32_r32_low_effect_step 0x30008f35 6 (.sib 4 none 0 (.d32 0x138)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f31 : InstrSpec 0x30008f3c [0x89, 0xBC, 0x24, 0x3C, 0x01, 0x00, 0x00] (StorePre 0x30008f3c 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x13c)) s (0x30008f3c + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30008f3c 7 (.sib 4 none 0 (.d32 0x13c)))
      [.gpr 7, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30008f3c 7 (.sib 4 none 0 (.d32 0x13c))).toInstrSpec (mov_m32_r32_low_effect_step 0x30008f3c 7 (.sib 4 none 0 (.d32 0x13c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f32 : InstrSpec 0x30008f43 [0x48, 0xC7, 0x44, 0x24, 0x40, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30008f43 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x30008f43 + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30008f43 (.sib 4 none 0 (.d8 0x40)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30008f43 (.sib 4 none 0 (.d8 0x40)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30008f43 0x48 (by decide) (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f33 : InstrSpec 0x30008f4c [0x48, 0xC7, 0x44, 0x24, 0x38, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30008f4c 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x30008f4c + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30008f4c (.sib 4 none 0 (.d8 0x38)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30008f4c (.sib 4 none 0 (.d8 0x38)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30008f4c 0x48 (by decide) (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f34 : InstrSpec 0x30008f55 [0x48, 0xC7, 0x44, 0x24, 0x30, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30008f55 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x30008f55 + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30008f55 (.sib 4 none 0 (.d8 0x30)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30008f55 (.sib 4 none 0 (.d8 0x30)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30008f55 0x48 (by decide) (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f35 : InstrSpec 0x30008f5e [0x48, 0xC7, 0x44, 0x24, 0x28, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30008f5e 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x30008f5e + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30008f5e (.sib 4 none 0 (.d8 0x28)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30008f5e (.sib 4 none 0 (.d8 0x28)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30008f5e 0x48 (by decide) (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f36 : InstrSpec 0x30008f67 [0x48, 0xC7, 0x44, 0x24, 0x20, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30008f67 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x30008f67 + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30008f67 (.sib 4 none 0 (.d8 0x20)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30008f67 (.sib 4 none 0 (.d8 0x20)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30008f67 0x48 (by decide) (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f37 : InstrSpec 0x30008f70 [0x48, 0xC7, 0x44, 0x24, 0x18, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30008f70 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x30008f70 + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30008f70 (.sib 4 none 0 (.d8 0x18)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30008f70 (.sib 4 none 0 (.d8 0x18)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30008f70 0x48 (by decide) (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f38 : InstrSpec 0x30008f79 [0x48, 0xC7, 0x44, 0x24, 0x10, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30008f79 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x30008f79 + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30008f79 (.sib 4 none 0 (.d8 0x10)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30008f79 (.sib 4 none 0 (.d8 0x10)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30008f79 0x48 (by decide) (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f39 : InstrSpec 0x30008f82 [0x48, 0xC7, 0x44, 0x24, 0x08, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30008f82 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x30008f82 + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30008f82 (.sib 4 none 0 (.d8 0x8)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30008f82 (.sib 4 none 0 (.d8 0x8)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30008f82 0x48 (by decide) (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 84) (RestInside.exec (n := 84) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f0a) f20 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 85) (RestInside.exec (n := 85) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f11) f21 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 86) (RestInside.exec (n := 86) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f19) f22 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 87) (RestInside.out (n := 87) f23 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 88) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 87), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f1b) f23 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 89) (RestInside.out (n := 89) f24 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 90) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 89), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f1e) f24 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 91) (RestInside.out (n := 91) f25 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 92) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f20) f25 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 93) (RestInside.out (n := 93) f26 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 94) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f23) f26 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 95) (RestInside.exec (n := 95) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f27) f27 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 96) (RestInside.exec (n := 96) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f2e) f28 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 97) (RestInside.exec (n := 97) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f35) f29 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 98) (RestInside.exec (n := 98) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f3c) f30 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 99) (RestInside.exec (n := 99) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f43) f31 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 100) (RestInside.exec (n := 100) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f4c) f32 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 101) (RestInside.exec (n := 101) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f55) f33 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 102) (RestInside.exec (n := 102) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f5e) f34 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 103) (RestInside.exec (n := 103) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f67) f35 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 104) (RestInside.exec (n := 104) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f70) f36 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 105) (RestInside.exec (n := 105) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f79) f37 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 106) (RestInside.exec (n := 106) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f82) f38 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 107) (RestInside.exec (n := 107) (ρ' := [(0, 93), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 91), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f8b) f39 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l108e98_2 code

theorem rest_l108e98 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30008e98 bytes_l108e98) (entryMap (live .l108e98))
      44 0x30008e98 bytes_l108e98 b_l108e98 := by
  have f0 : InstrSpec 0x30008e98 [0x41, 0x8B, 0x41, 0x10] (LoadPre 0x30008e98 (fun s => AddrMode.addr (.base 9 (.d8 0x10)) s (0x30008e98 + BitVec.ofNat 64 4)) 4) (movR32M32Effect 0x30008e98 0 (.base 9 (.d8 0x10)))
      [.gpr 9] [] [.reg 0, .rip] :=
    (movR32M32Effect_footprint 0x30008e98 0 (.base 9 (.d8 0x10))).toInstrSpec (mov_r32_m32_effect_step 0x30008e98 0x41 (by decide) 0 (.base 9 (.d8 0x10)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x30008e9c [0x41, 0x8B, 0x79, 0x0C] (LoadPre 0x30008e9c (fun s => AddrMode.addr (.base 9 (.d8 0xc)) s (0x30008e9c + BitVec.ofNat 64 4)) 4) (movR32M32Effect 0x30008e9c 7 (.base 9 (.d8 0xc)))
      [.gpr 9] [] [.reg 7, .rip] :=
    (movR32M32Effect_footprint 0x30008e9c 7 (.base 9 (.d8 0xc))).toInstrSpec (mov_r32_m32_effect_step 0x30008e9c 0x41 (by decide) 7 (.base 9 (.d8 0xc)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f2 : InstrSpec 0x30008ea0 [0x41, 0x8B, 0x09] (LoadPre 0x30008ea0 (fun s => AddrMode.addr (.base 9 .none) s (0x30008ea0 + BitVec.ofNat 64 3)) 4) (movR32M32Effect 0x30008ea0 1 (.base 9 .none))
      [.gpr 9] [] [.reg 1, .rip] :=
    (movR32M32Effect_footprint 0x30008ea0 1 (.base 9 .none)).toInstrSpec (mov_r32_m32_effect_step 0x30008ea0 0x41 (by decide) 1 (.base 9 .none) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x30008ea3 [0x41, 0x8B, 0x51, 0x04] (LoadPre 0x30008ea3 (fun s => AddrMode.addr (.base 9 (.d8 0x4)) s (0x30008ea3 + BitVec.ofNat 64 4)) 4) (movR32M32Effect 0x30008ea3 2 (.base 9 (.d8 0x4)))
      [.gpr 9] [] [.reg 2, .rip] :=
    (movR32M32Effect_footprint 0x30008ea3 2 (.base 9 (.d8 0x4))).toInstrSpec (mov_r32_m32_effect_step 0x30008ea3 0x41 (by decide) 2 (.base 9 (.d8 0x4)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f4 : InstrSpec 0x30008ea7 [0x41, 0x8B, 0x71, 0x08] (LoadPre 0x30008ea7 (fun s => AddrMode.addr (.base 9 (.d8 0x8)) s (0x30008ea7 + BitVec.ofNat 64 4)) 4) (movR32M32Effect 0x30008ea7 6 (.base 9 (.d8 0x8)))
      [.gpr 9] [] [.reg 6, .rip] :=
    (movR32M32Effect_footprint 0x30008ea7 6 (.base 9 (.d8 0x8))).toInstrSpec (mov_r32_m32_effect_step 0x30008ea7 0x41 (by decide) 6 (.base 9 (.d8 0x8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x30008eab [0x44, 0x8D, 0x04, 0x07] (fun s => s.RIP = 0x30008eab) (leaR32Effect 0x30008eab 4 8 (.sib 7 (some 0) 0 .none))
      [.gpr 7, .gpr 0] [] [.reg 8, .rip] :=
    (leaR32Effect_footprint 0x30008eab 4 8 (.sib 7 (some 0) 0 .none)).toInstrSpec (lea_r32_rex_effect_step 0x30008eab 0x44 (by decide) 0 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide)) pre_rip
  have f6 : InstrSpec 0x30008eaf [0x41, 0x0F, 0xC8] (fun s => s.RIP = 0x30008eaf) (bswapR32Effect 0x30008eaf 3 8)
      [.gpr 8] [] [.reg 8, .rip] :=
    (bswapR32Effect_footprint 0x30008eaf 3 8).toInstrSpec (bswap_r32_rex_effect_step 0x30008eaf 0x41 (by decide) 0xc8 (by decide)) pre_rip
  have f7 : InstrSpec 0x30008eb2 [0x89, 0x8C, 0x24, 0x00, 0x01, 0x00, 0x00] (StorePre 0x30008eb2 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x100)) s (0x30008eb2 + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30008eb2 1 (.sib 4 none 0 (.d32 0x100)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30008eb2 1 (.sib 4 none 0 (.d32 0x100))).toInstrSpec (mov_m32_r32_low_effect_step 0x30008eb2 1 (.sib 4 none 0 (.d32 0x100)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f8 : InstrSpec 0x30008eb9 [0x89, 0x94, 0x24, 0x04, 0x01, 0x00, 0x00] (StorePre 0x30008eb9 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x104)) s (0x30008eb9 + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30008eb9 2 (.sib 4 none 0 (.d32 0x104)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30008eb9 2 (.sib 4 none 0 (.d32 0x104))).toInstrSpec (mov_m32_r32_low_effect_step 0x30008eb9 2 (.sib 4 none 0 (.d32 0x104)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f9 : InstrSpec 0x30008ec0 [0x89, 0xB4, 0x24, 0x08, 0x01, 0x00, 0x00] (StorePre 0x30008ec0 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x108)) s (0x30008ec0 + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30008ec0 6 (.sib 4 none 0 (.d32 0x108)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30008ec0 6 (.sib 4 none 0 (.d32 0x108))).toInstrSpec (mov_m32_r32_low_effect_step 0x30008ec0 6 (.sib 4 none 0 (.d32 0x108)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f10 : InstrSpec 0x30008ec7 [0x44, 0x89, 0x84, 0x24, 0x0C, 0x01, 0x00, 0x00] (StorePre 0x30008ec7 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x10c)) s (0x30008ec7 + BitVec.ofNat 64 8)) 4) (movM32R32Effect 0x30008ec7 8 (.sib 4 none 0 (.d32 0x10c)))
      [.gpr 8, .gpr 4] [] [.rip] :=
    (movM32R32Effect_footprint 0x30008ec7 8 (.sib 4 none 0 (.d32 0x10c))).toInstrSpec (mov_m32_r32_effect_step 0x30008ec7 0x44 (by decide) 0 (.sib 4 none 0 (.d32 0x10c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f11 : InstrSpec 0x30008ecf [0x44, 0x8D, 0x44, 0x07, 0x01] (fun s => s.RIP = 0x30008ecf) (leaR32Effect 0x30008ecf 5 8 (.sib 7 (some 0) 0 (.d8 0x1)))
      [.gpr 7, .gpr 0] [] [.reg 8, .rip] :=
    (leaR32Effect_footprint 0x30008ecf 5 8 (.sib 7 (some 0) 0 (.d8 0x1))).toInstrSpec (lea_r32_rex_effect_step 0x30008ecf 0x44 (by decide) 0 (.sib 7 (some 0) 0 (.d8 0x1)) (by decide) (by decide) (by decide)) pre_rip
  have f12 : InstrSpec 0x30008ed4 [0x41, 0x0F, 0xC8] (fun s => s.RIP = 0x30008ed4) (bswapR32Effect 0x30008ed4 3 8)
      [.gpr 8] [] [.reg 8, .rip] :=
    (bswapR32Effect_footprint 0x30008ed4 3 8).toInstrSpec (bswap_r32_rex_effect_step 0x30008ed4 0x41 (by decide) 0xc8 (by decide)) pre_rip
  have f13 : InstrSpec 0x30008ed7 [0x89, 0x8C, 0x24, 0x10, 0x01, 0x00, 0x00] (StorePre 0x30008ed7 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x110)) s (0x30008ed7 + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30008ed7 1 (.sib 4 none 0 (.d32 0x110)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30008ed7 1 (.sib 4 none 0 (.d32 0x110))).toInstrSpec (mov_m32_r32_low_effect_step 0x30008ed7 1 (.sib 4 none 0 (.d32 0x110)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f14 : InstrSpec 0x30008ede [0x89, 0x94, 0x24, 0x14, 0x01, 0x00, 0x00] (StorePre 0x30008ede 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x114)) s (0x30008ede + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30008ede 2 (.sib 4 none 0 (.d32 0x114)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30008ede 2 (.sib 4 none 0 (.d32 0x114))).toInstrSpec (mov_m32_r32_low_effect_step 0x30008ede 2 (.sib 4 none 0 (.d32 0x114)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f15 : InstrSpec 0x30008ee5 [0x89, 0xB4, 0x24, 0x18, 0x01, 0x00, 0x00] (StorePre 0x30008ee5 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x118)) s (0x30008ee5 + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30008ee5 6 (.sib 4 none 0 (.d32 0x118)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30008ee5 6 (.sib 4 none 0 (.d32 0x118))).toInstrSpec (mov_m32_r32_low_effect_step 0x30008ee5 6 (.sib 4 none 0 (.d32 0x118)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f16 : InstrSpec 0x30008eec [0x44, 0x89, 0x84, 0x24, 0x1C, 0x01, 0x00, 0x00] (StorePre 0x30008eec 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x11c)) s (0x30008eec + BitVec.ofNat 64 8)) 4) (movM32R32Effect 0x30008eec 8 (.sib 4 none 0 (.d32 0x11c)))
      [.gpr 8, .gpr 4] [] [.rip] :=
    (movM32R32Effect_footprint 0x30008eec 8 (.sib 4 none 0 (.d32 0x11c))).toInstrSpec (mov_m32_r32_effect_step 0x30008eec 0x44 (by decide) 0 (.sib 4 none 0 (.d32 0x11c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f17 : InstrSpec 0x30008ef4 [0x44, 0x8D, 0x44, 0x07, 0x02] (fun s => s.RIP = 0x30008ef4) (leaR32Effect 0x30008ef4 5 8 (.sib 7 (some 0) 0 (.d8 0x2)))
      [.gpr 7, .gpr 0] [] [.reg 8, .rip] :=
    (leaR32Effect_footprint 0x30008ef4 5 8 (.sib 7 (some 0) 0 (.d8 0x2))).toInstrSpec (lea_r32_rex_effect_step 0x30008ef4 0x44 (by decide) 0 (.sib 7 (some 0) 0 (.d8 0x2)) (by decide) (by decide) (by decide)) pre_rip
  have f18 : InstrSpec 0x30008ef9 [0x41, 0x0F, 0xC8] (fun s => s.RIP = 0x30008ef9) (bswapR32Effect 0x30008ef9 3 8)
      [.gpr 8] [] [.reg 8, .rip] :=
    (bswapR32Effect_footprint 0x30008ef9 3 8).toInstrSpec (bswap_r32_rex_effect_step 0x30008ef9 0x41 (by decide) 0xc8 (by decide)) pre_rip
  have f19 : InstrSpec 0x30008efc [0x89, 0x8C, 0x24, 0x20, 0x01, 0x00, 0x00] (StorePre 0x30008efc 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x120)) s (0x30008efc + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x30008efc 1 (.sib 4 none 0 (.d32 0x120)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x30008efc 1 (.sib 4 none 0 (.d32 0x120))).toInstrSpec (mov_m32_r32_low_effect_step 0x30008efc 1 (.sib 4 none 0 (.d32 0x120)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 53), (3, 3), (4, 4), (5, 5), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008e9c) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 53), (3, 3), (4, 4), (5, 5), (7, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ea0) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(0, 53), (1, 57), (3, 3), (4, 4), (5, 5), (7, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ea3) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (7, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ea7) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008eab) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 63), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008eaf) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f6 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008eb2) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.exec (n := 67) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008eb9) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 68) (RestInside.exec (n := 68) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ec0) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 69) (RestInside.exec (n := 69) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ec7) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 70) (RestInside.exec (n := 70) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 65), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ecf) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f11 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 71), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ed4) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f12 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 73), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ed7) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.exec (n := 75) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 73), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ede) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 76) (RestInside.exec (n := 76) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 73), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ee5) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 77) (RestInside.exec (n := 77) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 73), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008eec) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 78) (RestInside.exec (n := 78) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 73), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ef4) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f17 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 79), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ef9) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.out (n := 81) f18 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 82) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008efc) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 83) (RestInside.exec (n := 83) (ρ' := [(0, 53), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 81), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008f03) f19 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l108e98_1 code

theorem block_l108e98 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l108e98 :=
  Rest.liftedBlock (rest_l108e98 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l108e98 x hx)

theorem rest_l108fa2 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30008fa2 bytes_l108fa2) (entryMap (live .l108fa2))
      17 0x30008fa2 bytes_l108fa2 b_l108fa2 := by
  have f0 : InstrSpec 0x30008fa2 [0x48, 0x8B, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00] (LoadPre 0x30008fa2 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x158)) s (0x30008fa2 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30008fa2 0 (.sib 4 none 0 (.d32 0x158)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30008fa2 0 (.sib 4 none 0 (.d32 0x158))).toInstrSpec (mov_r64_m64_effect_step 0x30008fa2 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x158)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x30008faa [0x48, 0x31, 0x44, 0x24, 0x08] (StorePre 0x30008faa 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x30008faa + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30008faa 5 64 0 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30008faa 5 0 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (xor_m64_r64_effect_step 0x30008faa 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f2 : InstrSpec 0x30008faf [0x48, 0x8B, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00] (LoadPre 0x30008faf (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x160)) s (0x30008faf + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30008faf 0 (.sib 4 none 0 (.d32 0x160)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30008faf 0 (.sib 4 none 0 (.d32 0x160))).toInstrSpec (mov_r64_m64_effect_step 0x30008faf 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x160)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x30008fb7 [0x48, 0x31, 0x44, 0x24, 0x10] (StorePre 0x30008fb7 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x30008fb7 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30008fb7 5 64 0 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30008fb7 5 0 (.sib 4 none 0 (.d8 0x10))).toInstrSpec (xor_m64_r64_effect_step 0x30008fb7 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f4 : InstrSpec 0x30008fbc [0x48, 0x8B, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00] (LoadPre 0x30008fbc (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x168)) s (0x30008fbc + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30008fbc 0 (.sib 4 none 0 (.d32 0x168)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30008fbc 0 (.sib 4 none 0 (.d32 0x168))).toInstrSpec (mov_r64_m64_effect_step 0x30008fbc 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x168)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x30008fc4 [0x48, 0x31, 0x44, 0x24, 0x18] (StorePre 0x30008fc4 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x30008fc4 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30008fc4 5 64 0 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30008fc4 5 0 (.sib 4 none 0 (.d8 0x18))).toInstrSpec (xor_m64_r64_effect_step 0x30008fc4 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f6 : InstrSpec 0x30008fc9 [0x48, 0x8B, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00] (LoadPre 0x30008fc9 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x170)) s (0x30008fc9 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30008fc9 0 (.sib 4 none 0 (.d32 0x170)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30008fc9 0 (.sib 4 none 0 (.d32 0x170))).toInstrSpec (mov_r64_m64_effect_step 0x30008fc9 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x170)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f7 : InstrSpec 0x30008fd1 [0x48, 0x31, 0x44, 0x24, 0x20] (StorePre 0x30008fd1 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x30008fd1 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30008fd1 5 64 0 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30008fd1 5 0 (.sib 4 none 0 (.d8 0x20))).toInstrSpec (xor_m64_r64_effect_step 0x30008fd1 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f8 : InstrSpec 0x30008fd6 [0x48, 0x8B, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00] (LoadPre 0x30008fd6 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x178)) s (0x30008fd6 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30008fd6 0 (.sib 4 none 0 (.d32 0x178)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30008fd6 0 (.sib 4 none 0 (.d32 0x178))).toInstrSpec (mov_r64_m64_effect_step 0x30008fd6 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x178)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f9 : InstrSpec 0x30008fde [0x48, 0x31, 0x44, 0x24, 0x28] (StorePre 0x30008fde 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x30008fde + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30008fde 5 64 0 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30008fde 5 0 (.sib 4 none 0 (.d8 0x28))).toInstrSpec (xor_m64_r64_effect_step 0x30008fde 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f10 : InstrSpec 0x30008fe3 [0x48, 0x8B, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00] (LoadPre 0x30008fe3 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x180)) s (0x30008fe3 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30008fe3 0 (.sib 4 none 0 (.d32 0x180)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30008fe3 0 (.sib 4 none 0 (.d32 0x180))).toInstrSpec (mov_r64_m64_effect_step 0x30008fe3 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x180)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f11 : InstrSpec 0x30008feb [0x48, 0x31, 0x44, 0x24, 0x30] (StorePre 0x30008feb 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x30008feb + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30008feb 5 64 0 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30008feb 5 0 (.sib 4 none 0 (.d8 0x30))).toInstrSpec (xor_m64_r64_effect_step 0x30008feb 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f12 : InstrSpec 0x30008ff0 [0x48, 0x8B, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00] (LoadPre 0x30008ff0 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x188)) s (0x30008ff0 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30008ff0 0 (.sib 4 none 0 (.d32 0x188)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30008ff0 0 (.sib 4 none 0 (.d32 0x188))).toInstrSpec (mov_r64_m64_effect_step 0x30008ff0 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x188)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f13 : InstrSpec 0x30008ff8 [0x48, 0x31, 0x44, 0x24, 0x38] (StorePre 0x30008ff8 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x30008ff8 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30008ff8 5 64 0 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30008ff8 5 0 (.sib 4 none 0 (.d8 0x38))).toInstrSpec (xor_m64_r64_effect_step 0x30008ff8 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f14 : InstrSpec 0x30008ffd [0x4C, 0x8B, 0x7C, 0x24, 0x40] (LoadPre 0x30008ffd (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x30008ffd + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30008ffd 15 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 4] [] [.reg 15, .rip] :=
    (movR64M64Effect_footprint 0x30008ffd 15 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (mov_r64_m64_effect_step 0x30008ffd 0x4c (by decide) 7 (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f15 : InstrSpec 0x30009002 [0xBD, 0x08, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30009002) (movR32Imm32Effect 0x30009002 5 5 0x8)
      [] [] [.reg 5, .rip] :=
    (movR32Imm32Effect_footprint 0x30009002 5 5 0x8).toInstrSpec (mov_r32_imm32_effect_step 0x30009002 0xbd (by decide) 0x8) pre_rip
  have f16 : InstrSpec 0x30009007 [0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30009007) (fun _ => nopEffect 0x30009007 9)
      [] [] [.rip] :=
    (nopEffect_footprint 0x30009007 9).toInstrSpec (nop_m_effect_step 0x30009007 [0x66] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 53), (4, 4), (12, 12), (13, 13), (14, 14), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008faa) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.exec (n := 55) (ρ' := [(0, 53), (4, 4), (12, 12), (13, 13), (14, 14), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008faf) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 56) (RestInside.out (n := 56) f2 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 57) (ρ' := [(0, 56), (4, 4), (12, 12), (13, 13), (14, 14), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008fb7) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 58) (RestInside.exec (n := 58) (ρ' := [(0, 56), (4, 4), (12, 12), (13, 13), (14, 14), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008fbc) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f4 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 59), (4, 4), (12, 12), (13, 13), (14, 14), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008fc4) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.exec (n := 61) (ρ' := [(0, 59), (4, 4), (12, 12), (13, 13), (14, 14), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008fc9) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 62) (RestInside.out (n := 62) f6 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 63) (ρ' := [(0, 62), (4, 4), (12, 12), (13, 13), (14, 14), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008fd1) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 64) (RestInside.exec (n := 64) (ρ' := [(0, 62), (4, 4), (12, 12), (13, 13), (14, 14), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008fd6) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f8 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 65), (4, 4), (12, 12), (13, 13), (14, 14), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008fde) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.exec (n := 67) (ρ' := [(0, 65), (4, 4), (12, 12), (13, 13), (14, 14), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008fe3) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 68) (RestInside.out (n := 68) f10 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 69) (ρ' := [(0, 68), (4, 4), (12, 12), (13, 13), (14, 14), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008feb) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 70) (RestInside.exec (n := 70) (ρ' := [(0, 68), (4, 4), (12, 12), (13, 13), (14, 14), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ff0) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f12 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 71), (4, 4), (12, 12), (13, 13), (14, 14), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ff8) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.exec (n := 73) (ρ' := [(0, 71), (4, 4), (12, 12), (13, 13), (14, 14), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30008ffd) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 74) (RestInside.out (n := 74) f14 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 75) (ρ' := [(0, 71), (4, 4), (12, 12), (13, 13), (14, 14), (15, 74), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009002) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 76) (RestInside.out (n := 76) f15 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 77) (ρ' := [(0, 71), (4, 4), (5, 76), (12, 12), (13, 13), (14, 14), (15, 74), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009007) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 78) (RestInside.exec (n := 78) (ρ' := [(0, 71), (4, 4), (5, 76), (12, 12), (13, 13), (14, 14), (15, 74), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009010) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact Rest.br (n := 79) (by decide) rfl

theorem block_l108fa2 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l108fa2 :=
  Rest.liftedBlock (rest_l108fa2 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l108fa2 x hx)

theorem rest_l109010 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30009010 bytes_l109010) (entryMap (live .l109010))
      6 0x30009010 bytes_l109010 b_l109010 := by
  have f0 : InstrSpec 0x30009010 [0x4C, 0x33, 0xBC, 0xEC, 0x50, 0x01, 0x00, 0x00] (LoadPre 0x30009010 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x150)) s (0x30009010 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30009010 15 (.sib 4 (some 5) 3 (.d32 0x150)))
      [.gpr 15, .gpr 4, .gpr 5] [] [.reg 15, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30009010 15 (.sib 4 (some 5) 3 (.d32 0x150))).toInstrSpec (xor_r64_m64_effect_step 0x30009010 0x4c (by decide) 7 (.sib 4 (some 5) 3 (.d32 0x150)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x30009018 [0x4C, 0x89, 0x7C, 0x24, 0x40] (StorePre 0x30009018 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x30009018 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30009018 15 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 15, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30009018 15 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (mov_m64_r64_effect_step 0x30009018 0x4c (by decide) 7 (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f2 : InstrSpec 0x3000901d [0xBE, 0x08, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x3000901d) (movR32Imm32Effect 0x3000901d 5 6 0x8)
      [] [] [.reg 6, .rip] :=
    (movR32Imm32Effect_footprint 0x3000901d 5 6 0x8).toInstrSpec (mov_r32_imm32_effect_step 0x3000901d 0xbe (by decide) 0x8) pre_rip
  have f3 : InstrSpec 0x30009022 [0x48, 0x8D, 0x5C, 0x24, 0x08] (fun s => s.RIP = 0x30009022) (leaR64Effect 0x30009022 3 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (leaR64Effect_footprint 0x30009022 3 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (lea_r64_effect_step 0x30009022 0x48 (by decide) 3 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) pre_rip
  have f4 : InstrSpec 0x30009027 [0x48, 0x89, 0xDF] (fun s => s.RIP = 0x30009027) (movR64R64Effect 0x30009027 7 3)
      [.gpr 3] [] [.reg 7, .rip] :=
    (movR64R64Effect_footprint 0x30009027 7 3).toInstrSpec (mov_r64_r64_effect_step 0x30009027 0x48 0xdf (by decide) (by decide)) pre_rip
  have f5 : InstrSpec 0x3000902a [0xE8, 0x61, 0x7E, 0xFF, 0xFF] (PushPre 0x3000902a 5) (callEffect (fun _ => 0x30000e90) 0x3000902f)
      [.gpr 4] [] [.reg 4, .rip] :=
    (callEffect_footprint 0x3000902a 0x30000e90 0x3000902f).toInstrSpec (call_rel32_effect_step 0x3000902a 0xffff7e61 (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009018) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.exec (n := 55) (ρ' := [(4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000901d) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 56) (RestInside.out (n := 56) f2 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 57) (ρ' := [(4, 4), (5, 5), (6, 56), (12, 12), (13, 13), (14, 14), (15, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009022) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 58) (RestInside.out (n := 58) f3 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 59) (ρ' := [(3, 58), (4, 4), (5, 5), (6, 56), (12, 12), (13, 13), (14, 14), (15, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009027) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 60) (RestInside.out (n := 60) f4 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 61) (ρ' := [(3, 58), (4, 4), (5, 5), (6, 56), (7, 60), (12, 12), (13, 13), (14, 14), (15, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000902a) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 62) (RestInside.out (n := 62) f5 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 63) (ρ' := [(3, 58), (4, 62), (5, 5), (6, 56), (7, 60), (12, 12), (13, 13), (14, 14), (15, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30000e90) f5 (fun _ _ => rfl) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 64) (by decide) (by decide) rfl rfl

theorem block_l109010 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l109010 :=
  Rest.liftedBlock (rest_l109010 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l109010 x hx)

theorem rest_l10902f [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x3000902f bytes_l10902f) (entryMap (live .l10902f))
      2 0x3000902f bytes_l10902f b_l10902f := by
  have f0 : InstrSpec 0x3000902f [0x48, 0x89, 0xDF] (fun s => s.RIP = 0x3000902f) (movR64R64Effect 0x3000902f 7 3)
      [.gpr 3] [] [.reg 7, .rip] :=
    (movR64R64Effect_footprint 0x3000902f 7 3).toInstrSpec (mov_r64_r64_effect_step 0x3000902f 0x48 0xdf (by decide) (by decide)) pre_rip
  have f1 : InstrSpec 0x30009032 [0xE8, 0x69, 0x72, 0xFF, 0xFF] (PushPre 0x30009032 5) (callEffect (fun _ => 0x300002a0) 0x30009037)
      [.gpr 4] [] [.reg 4, .rip] :=
    (callEffect_footprint 0x30009032 0x300002a0 0x30009037).toInstrSpec (call_rel32_effect_step 0x30009032 0xffff7269 (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(3, 3), (4, 4), (5, 5), (7, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009032) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(3, 3), (4, 55), (5, 5), (7, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300002a0) f1 (fun _ _ => rfl) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 57) (by decide) (by decide) rfl rfl

theorem block_l10902f [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l10902f :=
  Rest.liftedBlock (rest_l10902f code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l10902f x hx)

theorem rest_l109037_1 [Bindings] (code : CodeMap) :
    Rest (n := 87) code lifted (codeRange 0x30009037 bytes_l109037) [(1, 85), (2, 80), (3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]
      6 0x300090b0 bytes_l109037_1 b_l109037_1 := by
  have f20 : InstrSpec 0x300090b0 [0x48, 0x89, 0x4C, 0x24, 0x38] (StorePre 0x300090b0 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x300090b0 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x300090b0 1 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300090b0 1 (.sib 4 none 0 (.d8 0x38))).toInstrSpec (mov_m64_r64_effect_step 0x300090b0 0x48 (by decide) 1 (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f21 : InstrSpec 0x300090b5 [0x48, 0x8B, 0x44, 0x24, 0x40] (LoadPre 0x300090b5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x300090b5 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x300090b5 0 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x300090b5 0 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (mov_r64_m64_effect_step 0x300090b5 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f22 : InstrSpec 0x300090ba [0x48, 0x33, 0x84, 0xEC, 0x90, 0x01, 0x00, 0x00] (LoadPre 0x300090ba (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x190)) s (0x300090ba + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x300090ba 0 (.sib 4 (some 5) 3 (.d32 0x190)))
      [.gpr 0, .gpr 4, .gpr 5] [] [.reg 0, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x300090ba 0 (.sib 4 (some 5) 3 (.d32 0x190))).toInstrSpec (xor_r64_m64_effect_step 0x300090ba 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x190)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f23 : InstrSpec 0x300090c2 [0x48, 0x89, 0x44, 0x24, 0x40] (StorePre 0x300090c2 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x300090c2 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x300090c2 0 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300090c2 0 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (mov_m64_r64_effect_step 0x300090c2 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f24 : InstrSpec 0x300090c7 [0x48, 0x83, 0xFD, 0x68] (fun s => s.RIP = 0x300090c7) (cmpR64Imm8Effect 0x300090c7 5 0x68)
      [.gpr 5] [] [.flags, .rip] :=
    (cmpR64Imm8Effect_footprint 0x300090c7 5 0x68).toInstrSpec (cmp_r64_imm8_effect_step 0x300090c7 0x48 0xfd 0x68 (by decide) (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 87) (RestInside.exec (n := 87) (ρ' := [(1, 85), (2, 80), (3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300090b5) f20 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 88) (RestInside.out (n := 88) f21 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 89) (ρ' := [(0, 88), (1, 85), (2, 80), (3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300090ba) f21 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 90) (RestInside.out (n := 90) f22 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 91) (ρ' := [(0, 90), (1, 85), (2, 80), (3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300090c2) f22 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 92) (RestInside.exec (n := 92) (ρ' := [(0, 90), (1, 85), (2, 80), (3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300090c7) f23 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 93) (RestInside.out (n := 93) f24 (.flag .ZF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 94) (ρ' := [(0, 90), (1, 85), (2, 80), (3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (19, 93), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300090cb) f24 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jcc (n := 95) (jcc_rel32_effect_step 0x300090cb 4 0xfffff52f) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem rest_l109037 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30009037 bytes_l109037) (entryMap (live .l109037))
      26 0x30009037 bytes_l109037 b_l109037 := by
  have f0 : InstrSpec 0x30009037 [0x4C, 0x8B, 0x54, 0x24, 0x08] (LoadPre 0x30009037 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x30009037 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30009037 10 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 10, .rip] :=
    (movR64M64Effect_footprint 0x30009037 10 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (mov_r64_m64_effect_step 0x30009037 0x4c (by decide) 2 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x3000903c [0x4C, 0x8B, 0x4C, 0x24, 0x10] (LoadPre 0x3000903c (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x3000903c + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x3000903c 9 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 4] [] [.reg 9, .rip] :=
    (movR64M64Effect_footprint 0x3000903c 9 (.sib 4 none 0 (.d8 0x10))).toInstrSpec (mov_r64_m64_effect_step 0x3000903c 0x4c (by decide) 1 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f2 : InstrSpec 0x30009041 [0x4C, 0x33, 0x94, 0xEC, 0x58, 0x01, 0x00, 0x00] (LoadPre 0x30009041 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x158)) s (0x30009041 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30009041 10 (.sib 4 (some 5) 3 (.d32 0x158)))
      [.gpr 10, .gpr 4, .gpr 5] [] [.reg 10, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30009041 10 (.sib 4 (some 5) 3 (.d32 0x158))).toInstrSpec (xor_r64_m64_effect_step 0x30009041 0x4c (by decide) 2 (.sib 4 (some 5) 3 (.d32 0x158)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x30009049 [0x4C, 0x89, 0x54, 0x24, 0x08] (StorePre 0x30009049 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x30009049 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30009049 10 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 10, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30009049 10 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (mov_m64_r64_effect_step 0x30009049 0x4c (by decide) 2 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f4 : InstrSpec 0x3000904e [0x4C, 0x33, 0x8C, 0xEC, 0x60, 0x01, 0x00, 0x00] (LoadPre 0x3000904e (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x160)) s (0x3000904e + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x3000904e 9 (.sib 4 (some 5) 3 (.d32 0x160)))
      [.gpr 9, .gpr 4, .gpr 5] [] [.reg 9, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x3000904e 9 (.sib 4 (some 5) 3 (.d32 0x160))).toInstrSpec (xor_r64_m64_effect_step 0x3000904e 0x4c (by decide) 1 (.sib 4 (some 5) 3 (.d32 0x160)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x30009056 [0x4C, 0x89, 0x4C, 0x24, 0x10] (StorePre 0x30009056 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x30009056 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30009056 9 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 9, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30009056 9 (.sib 4 none 0 (.d8 0x10))).toInstrSpec (mov_m64_r64_effect_step 0x30009056 0x4c (by decide) 1 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f6 : InstrSpec 0x3000905b [0x4C, 0x8B, 0x44, 0x24, 0x18] (LoadPre 0x3000905b (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x3000905b + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x3000905b 8 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 4] [] [.reg 8, .rip] :=
    (movR64M64Effect_footprint 0x3000905b 8 (.sib 4 none 0 (.d8 0x18))).toInstrSpec (mov_r64_m64_effect_step 0x3000905b 0x4c (by decide) 0 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f7 : InstrSpec 0x30009060 [0x4C, 0x33, 0x84, 0xEC, 0x68, 0x01, 0x00, 0x00] (LoadPre 0x30009060 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x168)) s (0x30009060 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30009060 8 (.sib 4 (some 5) 3 (.d32 0x168)))
      [.gpr 8, .gpr 4, .gpr 5] [] [.reg 8, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30009060 8 (.sib 4 (some 5) 3 (.d32 0x168))).toInstrSpec (xor_r64_m64_effect_step 0x30009060 0x4c (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x168)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f8 : InstrSpec 0x30009068 [0x4C, 0x89, 0x44, 0x24, 0x18] (StorePre 0x30009068 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x30009068 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30009068 8 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 8, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30009068 8 (.sib 4 none 0 (.d8 0x18))).toInstrSpec (mov_m64_r64_effect_step 0x30009068 0x4c (by decide) 0 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f9 : InstrSpec 0x3000906d [0x48, 0x8B, 0x7C, 0x24, 0x20] (LoadPre 0x3000906d (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x3000906d + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x3000906d 7 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (movR64M64Effect_footprint 0x3000906d 7 (.sib 4 none 0 (.d8 0x20))).toInstrSpec (mov_r64_m64_effect_step 0x3000906d 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f10 : InstrSpec 0x30009072 [0x48, 0x33, 0xBC, 0xEC, 0x70, 0x01, 0x00, 0x00] (LoadPre 0x30009072 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x170)) s (0x30009072 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30009072 7 (.sib 4 (some 5) 3 (.d32 0x170)))
      [.gpr 7, .gpr 4, .gpr 5] [] [.reg 7, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30009072 7 (.sib 4 (some 5) 3 (.d32 0x170))).toInstrSpec (xor_r64_m64_effect_step 0x30009072 0x48 (by decide) 7 (.sib 4 (some 5) 3 (.d32 0x170)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f11 : InstrSpec 0x3000907a [0x48, 0x89, 0x7C, 0x24, 0x20] (StorePre 0x3000907a 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x3000907a + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x3000907a 7 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 7, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x3000907a 7 (.sib 4 none 0 (.d8 0x20))).toInstrSpec (mov_m64_r64_effect_step 0x3000907a 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f12 : InstrSpec 0x3000907f [0x48, 0x8B, 0x74, 0x24, 0x28] (LoadPre 0x3000907f (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x3000907f + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x3000907f 6 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movR64M64Effect_footprint 0x3000907f 6 (.sib 4 none 0 (.d8 0x28))).toInstrSpec (mov_r64_m64_effect_step 0x3000907f 0x48 (by decide) 6 (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f13 : InstrSpec 0x30009084 [0x48, 0x33, 0xB4, 0xEC, 0x78, 0x01, 0x00, 0x00] (LoadPre 0x30009084 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x178)) s (0x30009084 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30009084 6 (.sib 4 (some 5) 3 (.d32 0x178)))
      [.gpr 6, .gpr 4, .gpr 5] [] [.reg 6, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30009084 6 (.sib 4 (some 5) 3 (.d32 0x178))).toInstrSpec (xor_r64_m64_effect_step 0x30009084 0x48 (by decide) 6 (.sib 4 (some 5) 3 (.d32 0x178)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f14 : InstrSpec 0x3000908c [0x48, 0x89, 0x74, 0x24, 0x28] (StorePre 0x3000908c 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x3000908c + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x3000908c 6 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x3000908c 6 (.sib 4 none 0 (.d8 0x28))).toInstrSpec (mov_m64_r64_effect_step 0x3000908c 0x48 (by decide) 6 (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f15 : InstrSpec 0x30009091 [0x48, 0x8B, 0x54, 0x24, 0x30] (LoadPre 0x30009091 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x30009091 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30009091 2 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 4] [] [.reg 2, .rip] :=
    (movR64M64Effect_footprint 0x30009091 2 (.sib 4 none 0 (.d8 0x30))).toInstrSpec (mov_r64_m64_effect_step 0x30009091 0x48 (by decide) 2 (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f16 : InstrSpec 0x30009096 [0x48, 0x33, 0x94, 0xEC, 0x80, 0x01, 0x00, 0x00] (LoadPre 0x30009096 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x180)) s (0x30009096 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30009096 2 (.sib 4 (some 5) 3 (.d32 0x180)))
      [.gpr 2, .gpr 4, .gpr 5] [] [.reg 2, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30009096 2 (.sib 4 (some 5) 3 (.d32 0x180))).toInstrSpec (xor_r64_m64_effect_step 0x30009096 0x48 (by decide) 2 (.sib 4 (some 5) 3 (.d32 0x180)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f17 : InstrSpec 0x3000909e [0x48, 0x89, 0x54, 0x24, 0x30] (StorePre 0x3000909e 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x3000909e + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x3000909e 2 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x3000909e 2 (.sib 4 none 0 (.d8 0x30))).toInstrSpec (mov_m64_r64_effect_step 0x3000909e 0x48 (by decide) 2 (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f18 : InstrSpec 0x300090a3 [0x48, 0x8B, 0x4C, 0x24, 0x38] (LoadPre 0x300090a3 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x300090a3 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x300090a3 1 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movR64M64Effect_footprint 0x300090a3 1 (.sib 4 none 0 (.d8 0x38))).toInstrSpec (mov_r64_m64_effect_step 0x300090a3 0x48 (by decide) 1 (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f19 : InstrSpec 0x300090a8 [0x48, 0x33, 0x8C, 0xEC, 0x88, 0x01, 0x00, 0x00] (LoadPre 0x300090a8 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x188)) s (0x300090a8 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x300090a8 1 (.sib 4 (some 5) 3 (.d32 0x188)))
      [.gpr 1, .gpr 4, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x300090a8 1 (.sib 4 (some 5) 3 (.d32 0x188))).toInstrSpec (xor_r64_m64_effect_step 0x300090a8 0x48 (by decide) 1 (.sib 4 (some 5) 3 (.d32 0x188)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(3, 3), (4, 4), (5, 5), (10, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000903c) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(3, 3), (4, 4), (5, 5), (9, 55), (10, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009041) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(3, 3), (4, 4), (5, 5), (9, 55), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009049) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.exec (n := 59) (ρ' := [(3, 3), (4, 4), (5, 5), (9, 55), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000904e) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 60) (RestInside.out (n := 60) f4 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 61) (ρ' := [(3, 3), (4, 4), (5, 5), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009056) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 62) (RestInside.exec (n := 62) (ρ' := [(3, 3), (4, 4), (5, 5), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000905b) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f6 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(3, 3), (4, 4), (5, 5), (8, 63), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009060) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f7 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(3, 3), (4, 4), (5, 5), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009068) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.exec (n := 67) (ρ' := [(3, 3), (4, 4), (5, 5), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000906d) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 68) (RestInside.out (n := 68) f9 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 69) (ρ' := [(3, 3), (4, 4), (5, 5), (7, 68), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009072) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 70) (RestInside.out (n := 70) f10 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 71) (ρ' := [(3, 3), (4, 4), (5, 5), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000907a) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 72) (RestInside.exec (n := 72) (ρ' := [(3, 3), (4, 4), (5, 5), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000907f) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f12 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(3, 3), (4, 4), (5, 5), (6, 73), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009084) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f13 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000908c) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.exec (n := 77) (ρ' := [(3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009091) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 78) (RestInside.out (n := 78) f15 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 79) (ρ' := [(2, 78), (3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009096) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 80) (RestInside.out (n := 80) f16 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 81) (ρ' := [(2, 80), (3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000909e) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 82) (RestInside.exec (n := 82) (ρ' := [(2, 80), (3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300090a3) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 83) (RestInside.out (n := 83) f18 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 84) (ρ' := [(1, 83), (2, 80), (3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300090a8) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 85) (RestInside.out (n := 85) f19 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 86) (ρ' := [(1, 85), (2, 80), (3, 3), (4, 4), (5, 5), (6, 75), (7, 70), (8, 65), (9, 60), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300090b0) f19 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l109037_1 code

theorem block_l109037 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l109037 :=
  Rest.liftedBlock (rest_l109037 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l109037 x hx)

theorem rest_l1090d1 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x300090d1 bytes_l1090d1) (entryMap (live .l1090d1))
      3 0x300090d1 bytes_l1090d1 b_l1090d1 := by
  have f0 : InstrSpec 0x300090d1 [0xBE, 0x08, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x300090d1) (movR32Imm32Effect 0x300090d1 5 6 0x8)
      [] [] [.reg 6, .rip] :=
    (movR32Imm32Effect_footprint 0x300090d1 5 6 0x8).toInstrSpec (mov_r32_imm32_effect_step 0x300090d1 0xbe (by decide) 0x8) pre_rip
  have f1 : InstrSpec 0x300090d6 [0x48, 0x8D, 0x7C, 0x24, 0x08] (fun s => s.RIP = 0x300090d6) (leaR64Effect 0x300090d6 7 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (leaR64Effect_footprint 0x300090d6 7 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (lea_r64_effect_step 0x300090d6 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) pre_rip
  have f2 : InstrSpec 0x300090db [0xE8, 0xB0, 0x7D, 0xFF, 0xFF] (PushPre 0x300090db 5) (callEffect (fun _ => 0x30000e90) 0x300090e0)
      [.gpr 4] [] [.reg 4, .rip] :=
    (callEffect_footprint 0x300090db 0x30000e90 0x300090e0).toInstrSpec (call_rel32_effect_step 0x300090db 0xffff7db0 (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(3, 3), (4, 4), (5, 5), (6, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300090d6) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(3, 3), (4, 4), (5, 5), (6, 53), (7, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300090db) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(3, 3), (4, 57), (5, 5), (6, 53), (7, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30000e90) f2 (fun _ _ => rfl) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 59) (by decide) (by decide) rfl rfl

theorem block_l1090d1 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l1090d1 :=
  Rest.liftedBlock (rest_l1090d1 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l1090d1 x hx)

theorem rest_l1090e0_6 [Bindings] (code : CodeMap) :
    Rest (n := 283) code lifted (codeRange 0x300090e0 bytes_l1090e0) [(0, 276), (1, 187), (2, 267), (3, 216), (4, 4), (5, 5), (6, 272), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]
      17 0x300092d8 bytes_l1090e0_6 b_l1090e0_6 := by
  have f120 : InstrSpec 0x300092d8 [0x48, 0x8B, 0x94, 0x24, 0x80, 0x00, 0x00, 0x00] (LoadPre 0x300092d8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x300092d8 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x300092d8 2 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 4] [] [.reg 2, .rip] :=
    (movR64M64Effect_footprint 0x300092d8 2 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (mov_r64_m64_effect_step 0x300092d8 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f121 : InstrSpec 0x300092e0 [0x4C, 0x31, 0xEA] (fun s => s.RIP = 0x300092e0) (xorR64R64Effect 0x300092e0 2 13)
      [.gpr 2, .gpr 13] [] [.reg 2, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300092e0 2 13).toInstrSpec (xor_r64_r64_effect_step 0x300092e0 0x4c 0xea (by decide) (by decide)) pre_rip
  have f122 : InstrSpec 0x300092e3 [0x4C, 0x31, 0xEE] (fun s => s.RIP = 0x300092e3) (xorR64R64Effect 0x300092e3 6 13)
      [.gpr 6, .gpr 13] [] [.reg 6, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300092e3 6 13).toInstrSpec (xor_r64_r64_effect_step 0x300092e3 0x4c 0xee (by decide) (by decide)) pre_rip
  have f123 : InstrSpec 0x300092e6 [0x48, 0x89, 0xD0] (fun s => s.RIP = 0x300092e6) (movR64R64Effect 0x300092e6 0 2)
      [.gpr 2] [] [.reg 0, .rip] :=
    (movR64R64Effect_footprint 0x300092e6 0 2).toInstrSpec (mov_r64_r64_effect_step 0x300092e6 0x48 0xd0 (by decide) (by decide)) pre_rip
  have f124 : InstrSpec 0x300092e9 [0x48, 0xC1, 0xC0, 0x20] (fun s => s.RIP = 0x300092e9) (rolR64Effect 0x300092e9 4 0 32)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    (rolR64Effect_footprint 0x300092e9 4 0 32).toInstrSpec (rol_r64_imm8_effect_step 0x300092e9 0x48 0xc0 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f125 : InstrSpec 0x300092ed [0x48, 0x33, 0x84, 0xEC, 0xC8, 0x01, 0x00, 0x00] (LoadPre 0x300092ed (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1c8)) s (0x300092ed + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x300092ed 0 (.sib 4 (some 5) 3 (.d32 0x1c8)))
      [.gpr 0, .gpr 4, .gpr 5] [] [.reg 0, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x300092ed 0 (.sib 4 (some 5) 3 (.d32 0x1c8))).toInstrSpec (xor_r64_m64_effect_step 0x300092ed 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x1c8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f126 : InstrSpec 0x300092f5 [0x48, 0x31, 0xC6] (fun s => s.RIP = 0x300092f5) (xorR64R64Effect 0x300092f5 6 0)
      [.gpr 6, .gpr 0] [] [.reg 6, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300092f5 6 0).toInstrSpec (xor_r64_r64_effect_step 0x300092f5 0x48 0xc6 (by decide) (by decide)) pre_rip
  have f127 : InstrSpec 0x300092f8 [0x48, 0x89, 0x74, 0x24, 0x38] (StorePre 0x300092f8 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x300092f8 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x300092f8 6 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300092f8 6 (.sib 4 none 0 (.d8 0x38))).toInstrSpec (mov_m64_r64_effect_step 0x300092f8 0x48 (by decide) 6 (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f128 : InstrSpec 0x300092fd [0x48, 0x31, 0xCA] (fun s => s.RIP = 0x300092fd) (xorR64R64Effect 0x300092fd 2 1)
      [.gpr 2, .gpr 1] [] [.reg 2, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300092fd 2 1).toInstrSpec (xor_r64_r64_effect_step 0x300092fd 0x48 0xca (by decide) (by decide)) pre_rip
  have f129 : InstrSpec 0x30009300 [0x49, 0xC1, 0xC6, 0x20] (fun s => s.RIP = 0x30009300) (rolR64Effect 0x30009300 4 14 32)
      [.gpr 14, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 14, .flags, .rip] :=
    (rolR64Effect_footprint 0x30009300 4 14 32).toInstrSpec (rol_r64_imm8_effect_step 0x30009300 0x49 0xc6 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f130 : InstrSpec 0x30009304 [0x4C, 0x33, 0xB4, 0xEC, 0xD0, 0x01, 0x00, 0x00] (LoadPre 0x30009304 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1d0)) s (0x30009304 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30009304 14 (.sib 4 (some 5) 3 (.d32 0x1d0)))
      [.gpr 14, .gpr 4, .gpr 5] [] [.reg 14, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30009304 14 (.sib 4 (some 5) 3 (.d32 0x1d0))).toInstrSpec (xor_r64_m64_effect_step 0x30009304 0x4c (by decide) 6 (.sib 4 (some 5) 3 (.d32 0x1d0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f131 : InstrSpec 0x3000930c [0x4C, 0x31, 0xF2] (fun s => s.RIP = 0x3000930c) (xorR64R64Effect 0x3000930c 2 14)
      [.gpr 2, .gpr 14] [] [.reg 2, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x3000930c 2 14).toInstrSpec (xor_r64_r64_effect_step 0x3000930c 0x4c 0xf2 (by decide) (by decide)) pre_rip
  have f132 : InstrSpec 0x3000930f [0x48, 0x89, 0x54, 0x24, 0x40] (StorePre 0x3000930f 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x3000930f + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x3000930f 2 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x3000930f 2 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (mov_m64_r64_effect_step 0x3000930f 0x48 (by decide) 2 (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f133 : InstrSpec 0x30009314 [0xBE, 0x08, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30009314) (movR32Imm32Effect 0x30009314 5 6 0x8)
      [] [] [.reg 6, .rip] :=
    (movR32Imm32Effect_footprint 0x30009314 5 6 0x8).toInstrSpec (mov_r32_imm32_effect_step 0x30009314 0xbe (by decide) 0x8) pre_rip
  have f134 : InstrSpec 0x30009319 [0x48, 0x8D, 0x5C, 0x24, 0x08] (fun s => s.RIP = 0x30009319) (leaR64Effect 0x30009319 3 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (leaR64Effect_footprint 0x30009319 3 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (lea_r64_effect_step 0x30009319 0x48 (by decide) 3 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) pre_rip
  have f135 : InstrSpec 0x3000931e [0x48, 0x89, 0xDF] (fun s => s.RIP = 0x3000931e) (movR64R64Effect 0x3000931e 7 3)
      [.gpr 3] [] [.reg 7, .rip] :=
    (movR64R64Effect_footprint 0x3000931e 7 3).toInstrSpec (mov_r64_r64_effect_step 0x3000931e 0x48 0xdf (by decide) (by decide)) pre_rip
  have f136 : InstrSpec 0x30009321 [0xE8, 0x6A, 0x7B, 0xFF, 0xFF] (PushPre 0x30009321 5) (callEffect (fun _ => 0x30000e90) 0x30009326)
      [.gpr 4] [] [.reg 4, .rip] :=
    (callEffect_footprint 0x30009321 0x30000e90 0x30009326).toInstrSpec (call_rel32_effect_step 0x30009321 0xffff7b6a (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 283) (RestInside.out (n := 283) f120 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 284) (ρ' := [(0, 276), (1, 187), (2, 283), (3, 216), (4, 4), (5, 5), (6, 272), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300092e0) f120 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 285) (RestInside.out (n := 285) f121 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 286) (ρ' := [(0, 276), (1, 187), (2, 285), (3, 216), (4, 4), (5, 5), (6, 272), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300092e3) f121 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 287) (RestInside.out (n := 287) f122 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 288) (ρ' := [(0, 276), (1, 187), (2, 285), (3, 216), (4, 4), (5, 5), (6, 287), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300092e6) f122 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 289) (RestInside.out (n := 289) f123 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 290) (ρ' := [(0, 289), (1, 187), (2, 285), (3, 216), (4, 4), (5, 5), (6, 287), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300092e9) f123 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 291) (RestInside.out (n := 291) f124 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 292) (ρ' := [(0, 291), (1, 187), (2, 285), (3, 216), (4, 4), (5, 5), (6, 287), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300092ed) f124 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 293) (RestInside.out (n := 293) f125 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 294) (ρ' := [(0, 293), (1, 187), (2, 285), (3, 216), (4, 4), (5, 5), (6, 287), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300092f5) f125 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 295) (RestInside.out (n := 295) f126 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 296) (ρ' := [(0, 293), (1, 187), (2, 285), (3, 216), (4, 4), (5, 5), (6, 295), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300092f8) f126 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 297) (RestInside.exec (n := 297) (ρ' := [(0, 293), (1, 187), (2, 285), (3, 216), (4, 4), (5, 5), (6, 295), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300092fd) f127 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 298) (RestInside.out (n := 298) f128 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 299) (ρ' := [(0, 293), (1, 187), (2, 298), (3, 216), (4, 4), (5, 5), (6, 295), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009300) f128 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 300) (RestInside.out (n := 300) f129 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 301) (ρ' := [(0, 293), (1, 187), (2, 298), (3, 216), (4, 4), (5, 5), (6, 295), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 300), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009304) f129 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 302) (RestInside.out (n := 302) f130 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 303) (ρ' := [(0, 293), (1, 187), (2, 298), (3, 216), (4, 4), (5, 5), (6, 295), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 302), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000930c) f130 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 304) (RestInside.out (n := 304) f131 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 305) (ρ' := [(0, 293), (1, 187), (2, 304), (3, 216), (4, 4), (5, 5), (6, 295), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 302), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000930f) f131 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 306) (RestInside.exec (n := 306) (ρ' := [(0, 293), (1, 187), (2, 304), (3, 216), (4, 4), (5, 5), (6, 295), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 302), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009314) f132 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 307) (RestInside.out (n := 307) f133 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 308) (ρ' := [(0, 293), (1, 187), (2, 304), (3, 216), (4, 4), (5, 5), (6, 307), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 302), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009319) f133 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 309) (RestInside.out (n := 309) f134 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 310) (ρ' := [(0, 293), (1, 187), (2, 304), (3, 309), (4, 4), (5, 5), (6, 307), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 302), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000931e) f134 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 311) (RestInside.out (n := 311) f135 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 312) (ρ' := [(0, 293), (1, 187), (2, 304), (3, 309), (4, 4), (5, 5), (6, 307), (7, 311), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 302), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009321) f135 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 313) (RestInside.out (n := 313) f136 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 314) (ρ' := [(0, 293), (1, 187), (2, 304), (3, 309), (4, 313), (5, 5), (6, 307), (7, 311), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 302), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30000e90) f136 (fun _ _ => rfl) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 315) (by decide) (by decide) rfl rfl

theorem rest_l1090e0_5 [Bindings] (code : CodeMap) :
    Rest (n := 246) code lifted (codeRange 0x300090e0 bytes_l1090e0) [(0, 238), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 244), (8, 212), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]
      37 0x3000927e bytes_l1090e0_5 b_l1090e0_5 := by
  have f100 : InstrSpec 0x3000927e [0x4C, 0x8B, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00] (LoadPre 0x3000927e (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x3000927e + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x3000927e 8 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 4] [] [.reg 8, .rip] :=
    (movR64M64Effect_footprint 0x3000927e 8 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (mov_r64_m64_effect_step 0x3000927e 0x4c (by decide) 0 (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f101 : InstrSpec 0x30009286 [0x49, 0x31, 0xD0] (fun s => s.RIP = 0x30009286) (xorR64R64Effect 0x30009286 8 2)
      [.gpr 8, .gpr 2] [] [.reg 8, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30009286 8 2).toInstrSpec (xor_r64_r64_effect_step 0x30009286 0x49 0xd0 (by decide) (by decide)) pre_rip
  have f102 : InstrSpec 0x30009289 [0x48, 0x89, 0x7C, 0x24, 0x20] (StorePre 0x30009289 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x30009289 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30009289 7 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 7, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30009289 7 (.sib 4 none 0 (.d8 0x20))).toInstrSpec (mov_m64_r64_effect_step 0x30009289 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f103 : InstrSpec 0x3000928e [0x4C, 0x89, 0xC0] (fun s => s.RIP = 0x3000928e) (movR64R64Effect 0x3000928e 0 8)
      [.gpr 8] [] [.reg 0, .rip] :=
    (movR64R64Effect_footprint 0x3000928e 0 8).toInstrSpec (mov_r64_r64_effect_step 0x3000928e 0x4c 0xc0 (by decide) (by decide)) pre_rip
  have f104 : InstrSpec 0x30009291 [0x48, 0xC1, 0xC0, 0x20] (fun s => s.RIP = 0x30009291) (rolR64Effect 0x30009291 4 0 32)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    (rolR64Effect_footprint 0x30009291 4 0 32).toInstrSpec (rol_r64_imm8_effect_step 0x30009291 0x48 0xc0 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f105 : InstrSpec 0x30009295 [0x48, 0x31, 0xD6] (fun s => s.RIP = 0x30009295) (xorR64R64Effect 0x30009295 6 2)
      [.gpr 6, .gpr 2] [] [.reg 6, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30009295 6 2).toInstrSpec (xor_r64_r64_effect_step 0x30009295 0x48 0xd6 (by decide) (by decide)) pre_rip
  have f106 : InstrSpec 0x30009298 [0x48, 0x33, 0x84, 0xEC, 0xB8, 0x01, 0x00, 0x00] (LoadPre 0x30009298 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1b8)) s (0x30009298 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30009298 0 (.sib 4 (some 5) 3 (.d32 0x1b8)))
      [.gpr 0, .gpr 4, .gpr 5] [] [.reg 0, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30009298 0 (.sib 4 (some 5) 3 (.d32 0x1b8))).toInstrSpec (xor_r64_m64_effect_step 0x30009298 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x1b8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f107 : InstrSpec 0x300092a0 [0x4C, 0x31, 0xF6] (fun s => s.RIP = 0x300092a0) (xorR64R64Effect 0x300092a0 6 14)
      [.gpr 6, .gpr 14] [] [.reg 6, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300092a0 6 14).toInstrSpec (xor_r64_r64_effect_step 0x300092a0 0x4c 0xf6 (by decide) (by decide)) pre_rip
  have f108 : InstrSpec 0x300092a3 [0x48, 0x31, 0xC6] (fun s => s.RIP = 0x300092a3) (xorR64R64Effect 0x300092a3 6 0)
      [.gpr 6, .gpr 0] [] [.reg 6, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300092a3 6 0).toInstrSpec (xor_r64_r64_effect_step 0x300092a3 0x48 0xc6 (by decide) (by decide)) pre_rip
  have f109 : InstrSpec 0x300092a6 [0x48, 0x8B, 0x54, 0x24, 0x78] (LoadPre 0x300092a6 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x300092a6 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x300092a6 2 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 4] [] [.reg 2, .rip] :=
    (movR64M64Effect_footprint 0x300092a6 2 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (mov_r64_m64_effect_step 0x300092a6 0x48 (by decide) 2 (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f110 : InstrSpec 0x300092ab [0x48, 0x8B, 0xBC, 0x24, 0x90, 0x00, 0x00, 0x00] (LoadPre 0x300092ab (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s (0x300092ab + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x300092ab 7 (.sib 4 none 0 (.d32 0x90)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (movR64M64Effect_footprint 0x300092ab 7 (.sib 4 none 0 (.d32 0x90))).toInstrSpec (mov_r64_m64_effect_step 0x300092ab 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f111 : InstrSpec 0x300092b3 [0x48, 0x31, 0xFA] (fun s => s.RIP = 0x300092b3) (xorR64R64Effect 0x300092b3 2 7)
      [.gpr 2, .gpr 7] [] [.reg 2, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300092b3 2 7).toInstrSpec (xor_r64_r64_effect_step 0x300092b3 0x48 0xfa (by decide) (by decide)) pre_rip
  have f112 : InstrSpec 0x300092b6 [0x48, 0x89, 0x74, 0x24, 0x28] (StorePre 0x300092b6 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x300092b6 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x300092b6 6 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300092b6 6 (.sib 4 none 0 (.d8 0x28))).toInstrSpec (mov_m64_r64_effect_step 0x300092b6 0x48 (by decide) 6 (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f113 : InstrSpec 0x300092bb [0x48, 0x89, 0xD0] (fun s => s.RIP = 0x300092bb) (movR64R64Effect 0x300092bb 0 2)
      [.gpr 2] [] [.reg 0, .rip] :=
    (movR64R64Effect_footprint 0x300092bb 0 2).toInstrSpec (mov_r64_r64_effect_step 0x300092bb 0x48 0xd0 (by decide) (by decide)) pre_rip
  have f114 : InstrSpec 0x300092be [0x48, 0x89, 0xD6] (fun s => s.RIP = 0x300092be) (movR64R64Effect 0x300092be 6 2)
      [.gpr 2] [] [.reg 6, .rip] :=
    (movR64R64Effect_footprint 0x300092be 6 2).toInstrSpec (mov_r64_r64_effect_step 0x300092be 0x48 0xd6 (by decide) (by decide)) pre_rip
  have f115 : InstrSpec 0x300092c1 [0x48, 0xC1, 0xC0, 0x20] (fun s => s.RIP = 0x300092c1) (rolR64Effect 0x300092c1 4 0 32)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    (rolR64Effect_footprint 0x300092c1 4 0 32).toInstrSpec (rol_r64_imm8_effect_step 0x300092c1 0x48 0xc0 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f116 : InstrSpec 0x300092c5 [0x48, 0x33, 0x84, 0xEC, 0xC0, 0x01, 0x00, 0x00] (LoadPre 0x300092c5 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1c0)) s (0x300092c5 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x300092c5 0 (.sib 4 (some 5) 3 (.d32 0x1c0)))
      [.gpr 0, .gpr 4, .gpr 5] [] [.reg 0, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x300092c5 0 (.sib 4 (some 5) 3 (.d32 0x1c0))).toInstrSpec (xor_r64_m64_effect_step 0x300092c5 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x1c0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f117 : InstrSpec 0x300092cd [0x49, 0x31, 0xF8] (fun s => s.RIP = 0x300092cd) (xorR64R64Effect 0x300092cd 8 7)
      [.gpr 8, .gpr 7] [] [.reg 8, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300092cd 8 7).toInstrSpec (xor_r64_r64_effect_step 0x300092cd 0x49 0xf8 (by decide) (by decide)) pre_rip
  have f118 : InstrSpec 0x300092d0 [0x49, 0x31, 0xC0] (fun s => s.RIP = 0x300092d0) (xorR64R64Effect 0x300092d0 8 0)
      [.gpr 8, .gpr 0] [] [.reg 8, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300092d0 8 0).toInstrSpec (xor_r64_r64_effect_step 0x300092d0 0x49 0xc0 (by decide) (by decide)) pre_rip
  have f119 : InstrSpec 0x300092d3 [0x4C, 0x89, 0x44, 0x24, 0x30] (StorePre 0x300092d3 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x300092d3 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x300092d3 8 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 8, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300092d3 8 (.sib 4 none 0 (.d8 0x30))).toInstrSpec (mov_m64_r64_effect_step 0x300092d3 0x4c (by decide) 0 (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 246) (RestInside.out (n := 246) f100 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 247) (ρ' := [(0, 238), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 244), (8, 246), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009286) f100 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 248) (RestInside.out (n := 248) f101 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 249) (ρ' := [(0, 238), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 244), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009289) f101 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 250) (RestInside.exec (n := 250) (ρ' := [(0, 238), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 244), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000928e) f102 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 251) (RestInside.out (n := 251) f103 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 252) (ρ' := [(0, 251), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 244), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009291) f103 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 253) (RestInside.out (n := 253) f104 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 254) (ρ' := [(0, 253), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 244), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009295) f104 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 255) (RestInside.out (n := 255) f105 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 256) (ρ' := [(0, 253), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 255), (7, 244), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009298) f105 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 257) (RestInside.out (n := 257) f106 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 258) (ρ' := [(0, 257), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 255), (7, 244), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300092a0) f106 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 259) (RestInside.out (n := 259) f107 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 260) (ρ' := [(0, 257), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 259), (7, 244), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300092a3) f107 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 261) (RestInside.out (n := 261) f108 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 262) (ρ' := [(0, 257), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 261), (7, 244), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300092a6) f108 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 263) (RestInside.out (n := 263) f109 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 264) (ρ' := [(0, 257), (1, 187), (2, 263), (3, 216), (4, 4), (5, 5), (6, 261), (7, 244), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300092ab) f109 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 265) (RestInside.out (n := 265) f110 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 266) (ρ' := [(0, 257), (1, 187), (2, 263), (3, 216), (4, 4), (5, 5), (6, 261), (7, 265), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300092b3) f110 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 267) (RestInside.out (n := 267) f111 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 268) (ρ' := [(0, 257), (1, 187), (2, 267), (3, 216), (4, 4), (5, 5), (6, 261), (7, 265), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300092b6) f111 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 269) (RestInside.exec (n := 269) (ρ' := [(0, 257), (1, 187), (2, 267), (3, 216), (4, 4), (5, 5), (6, 261), (7, 265), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300092bb) f112 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 270) (RestInside.out (n := 270) f113 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 271) (ρ' := [(0, 270), (1, 187), (2, 267), (3, 216), (4, 4), (5, 5), (6, 261), (7, 265), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300092be) f113 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 272) (RestInside.out (n := 272) f114 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 273) (ρ' := [(0, 270), (1, 187), (2, 267), (3, 216), (4, 4), (5, 5), (6, 272), (7, 265), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300092c1) f114 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 274) (RestInside.out (n := 274) f115 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 275) (ρ' := [(0, 274), (1, 187), (2, 267), (3, 216), (4, 4), (5, 5), (6, 272), (7, 265), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300092c5) f115 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 276) (RestInside.out (n := 276) f116 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 277) (ρ' := [(0, 276), (1, 187), (2, 267), (3, 216), (4, 4), (5, 5), (6, 272), (7, 265), (8, 248), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300092cd) f116 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 278) (RestInside.out (n := 278) f117 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 279) (ρ' := [(0, 276), (1, 187), (2, 267), (3, 216), (4, 4), (5, 5), (6, 272), (7, 265), (8, 278), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300092d0) f117 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 280) (RestInside.out (n := 280) f118 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 281) (ρ' := [(0, 276), (1, 187), (2, 267), (3, 216), (4, 4), (5, 5), (6, 272), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300092d3) f118 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 282) (RestInside.exec (n := 282) (ρ' := [(0, 276), (1, 187), (2, 267), (3, 216), (4, 4), (5, 5), (6, 272), (7, 265), (8, 280), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300092d8) f119 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l1090e0_6 code

theorem rest_l1090e0_4 [Bindings] (code : CodeMap) :
    Rest (n := 208) code lifted (codeRange 0x300090e0 bytes_l1090e0) [(0, 111), (1, 187), (2, 138), (3, 206), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 201), (10, 197), (11, 204), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]
      57 0x3000922c bytes_l1090e0_4 b_l1090e0_4 := by
  have f80 : InstrSpec 0x3000922c [0x4D, 0x89, 0xD8] (fun s => s.RIP = 0x3000922c) (movR64R64Effect 0x3000922c 8 11)
      [.gpr 11] [] [.reg 8, .rip] :=
    (movR64R64Effect_footprint 0x3000922c 8 11).toInstrSpec (mov_r64_r64_effect_step 0x3000922c 0x4d 0xd8 (by decide) (by decide)) pre_rip
  have f81 : InstrSpec 0x3000922f [0x49, 0xC1, 0xC0, 0x20] (fun s => s.RIP = 0x3000922f) (rolR64Effect 0x3000922f 4 8 32)
      [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 8, .flags, .rip] :=
    (rolR64Effect_footprint 0x3000922f 4 8 32).toInstrSpec (rol_r64_imm8_effect_step 0x3000922f 0x49 0xc0 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f82 : InstrSpec 0x30009233 [0x4C, 0x33, 0x84, 0xEC, 0xA0, 0x01, 0x00, 0x00] (LoadPre 0x30009233 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1a0)) s (0x30009233 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30009233 8 (.sib 4 (some 5) 3 (.d32 0x1a0)))
      [.gpr 8, .gpr 4, .gpr 5] [] [.reg 8, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30009233 8 (.sib 4 (some 5) 3 (.d32 0x1a0))).toInstrSpec (xor_r64_m64_effect_step 0x30009233 0x4c (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x1a0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f83 : InstrSpec 0x3000923b [0x4C, 0x31, 0xF3] (fun s => s.RIP = 0x3000923b) (xorR64R64Effect 0x3000923b 3 14)
      [.gpr 3, .gpr 14] [] [.reg 3, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x3000923b 3 14).toInstrSpec (xor_r64_r64_effect_step 0x3000923b 0x4c 0xf3 (by decide) (by decide)) pre_rip
  have f84 : InstrSpec 0x3000923e [0x4C, 0x31, 0xC3] (fun s => s.RIP = 0x3000923e) (xorR64R64Effect 0x3000923e 3 8)
      [.gpr 3, .gpr 8] [] [.reg 3, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x3000923e 3 8).toInstrSpec (xor_r64_r64_effect_step 0x3000923e 0x4c 0xc3 (by decide) (by decide)) pre_rip
  have f85 : InstrSpec 0x30009241 [0x48, 0x89, 0x5C, 0x24, 0x10] (StorePre 0x30009241 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x30009241 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30009241 3 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 3, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30009241 3 (.sib 4 none 0 (.d8 0x10))).toInstrSpec (mov_m64_r64_effect_step 0x30009241 0x48 (by decide) 3 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f86 : InstrSpec 0x30009246 [0x48, 0x31, 0xC7] (fun s => s.RIP = 0x30009246) (xorR64R64Effect 0x30009246 7 0)
      [.gpr 7, .gpr 0] [] [.reg 7, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30009246 7 0).toInstrSpec (xor_r64_r64_effect_step 0x30009246 0x48 0xc7 (by decide) (by decide)) pre_rip
  have f87 : InstrSpec 0x30009249 [0x49, 0x31, 0xC3] (fun s => s.RIP = 0x30009249) (xorR64R64Effect 0x30009249 11 0)
      [.gpr 11, .gpr 0] [] [.reg 11, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30009249 11 0).toInstrSpec (xor_r64_r64_effect_step 0x30009249 0x49 0xc3 (by decide) (by decide)) pre_rip
  have f88 : InstrSpec 0x3000924c [0x48, 0x89, 0xF8] (fun s => s.RIP = 0x3000924c) (movR64R64Effect 0x3000924c 0 7)
      [.gpr 7] [] [.reg 0, .rip] :=
    (movR64R64Effect_footprint 0x3000924c 0 7).toInstrSpec (mov_r64_r64_effect_step 0x3000924c 0x48 0xf8 (by decide) (by decide)) pre_rip
  have f89 : InstrSpec 0x3000924f [0x48, 0xC1, 0xC0, 0x20] (fun s => s.RIP = 0x3000924f) (rolR64Effect 0x3000924f 4 0 32)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    (rolR64Effect_footprint 0x3000924f 4 0 32).toInstrSpec (rol_r64_imm8_effect_step 0x3000924f 0x48 0xc0 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f90 : InstrSpec 0x30009253 [0x48, 0x33, 0x84, 0xEC, 0xA8, 0x01, 0x00, 0x00] (LoadPre 0x30009253 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1a8)) s (0x30009253 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30009253 0 (.sib 4 (some 5) 3 (.d32 0x1a8)))
      [.gpr 0, .gpr 4, .gpr 5] [] [.reg 0, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30009253 0 (.sib 4 (some 5) 3 (.d32 0x1a8))).toInstrSpec (xor_r64_m64_effect_step 0x30009253 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x1a8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f91 : InstrSpec 0x3000925b [0x49, 0x31, 0xC3] (fun s => s.RIP = 0x3000925b) (xorR64R64Effect 0x3000925b 11 0)
      [.gpr 11, .gpr 0] [] [.reg 11, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x3000925b 11 0).toInstrSpec (xor_r64_r64_effect_step 0x3000925b 0x49 0xc3 (by decide) (by decide)) pre_rip
  have f92 : InstrSpec 0x3000925e [0x4C, 0x31, 0xFE] (fun s => s.RIP = 0x3000925e) (xorR64R64Effect 0x3000925e 6 15)
      [.gpr 6, .gpr 15] [] [.reg 6, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x3000925e 6 15).toInstrSpec (xor_r64_r64_effect_step 0x3000925e 0x4c 0xfe (by decide) (by decide)) pre_rip
  have f93 : InstrSpec 0x30009261 [0x4C, 0x89, 0x5C, 0x24, 0x18] (StorePre 0x30009261 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x30009261 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30009261 11 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 11, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30009261 11 (.sib 4 none 0 (.d8 0x18))).toInstrSpec (mov_m64_r64_effect_step 0x30009261 0x4c (by decide) 3 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f94 : InstrSpec 0x30009266 [0x48, 0x89, 0xF0] (fun s => s.RIP = 0x30009266) (movR64R64Effect 0x30009266 0 6)
      [.gpr 6] [] [.reg 0, .rip] :=
    (movR64R64Effect_footprint 0x30009266 0 6).toInstrSpec (mov_r64_r64_effect_step 0x30009266 0x48 0xf0 (by decide) (by decide)) pre_rip
  have f95 : InstrSpec 0x30009269 [0x48, 0xC1, 0xC0, 0x20] (fun s => s.RIP = 0x30009269) (rolR64Effect 0x30009269 4 0 32)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    (rolR64Effect_footprint 0x30009269 4 0 32).toInstrSpec (rol_r64_imm8_effect_step 0x30009269 0x48 0xc0 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f96 : InstrSpec 0x3000926d [0x48, 0x33, 0x84, 0xEC, 0xB0, 0x01, 0x00, 0x00] (LoadPre 0x3000926d (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1b0)) s (0x3000926d + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x3000926d 0 (.sib 4 (some 5) 3 (.d32 0x1b0)))
      [.gpr 0, .gpr 4, .gpr 5] [] [.reg 0, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x3000926d 0 (.sib 4 (some 5) 3 (.d32 0x1b0))).toInstrSpec (xor_r64_m64_effect_step 0x3000926d 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x1b0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f97 : InstrSpec 0x30009275 [0x4C, 0x31, 0xFF] (fun s => s.RIP = 0x30009275) (xorR64R64Effect 0x30009275 7 15)
      [.gpr 7, .gpr 15] [] [.reg 7, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30009275 7 15).toInstrSpec (xor_r64_r64_effect_step 0x30009275 0x4c 0xff (by decide) (by decide)) pre_rip
  have f98 : InstrSpec 0x30009278 [0x4C, 0x31, 0xF7] (fun s => s.RIP = 0x30009278) (xorR64R64Effect 0x30009278 7 14)
      [.gpr 7, .gpr 14] [] [.reg 7, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30009278 7 14).toInstrSpec (xor_r64_r64_effect_step 0x30009278 0x4c 0xf7 (by decide) (by decide)) pre_rip
  have f99 : InstrSpec 0x3000927b [0x48, 0x31, 0xC7] (fun s => s.RIP = 0x3000927b) (xorR64R64Effect 0x3000927b 7 0)
      [.gpr 7, .gpr 0] [] [.reg 7, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x3000927b 7 0).toInstrSpec (xor_r64_r64_effect_step 0x3000927b 0x48 0xc7 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 208) (RestInside.out (n := 208) f80 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 209) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 206), (4, 4), (5, 5), (6, 59), (7, 57), (8, 208), (9, 201), (10, 197), (11, 204), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000922f) f80 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 210) (RestInside.out (n := 210) f81 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 211) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 206), (4, 4), (5, 5), (6, 59), (7, 57), (8, 210), (9, 201), (10, 197), (11, 204), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009233) f81 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 212) (RestInside.out (n := 212) f82 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 213) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 206), (4, 4), (5, 5), (6, 59), (7, 57), (8, 212), (9, 201), (10, 197), (11, 204), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000923b) f82 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 214) (RestInside.out (n := 214) f83 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 215) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 214), (4, 4), (5, 5), (6, 59), (7, 57), (8, 212), (9, 201), (10, 197), (11, 204), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000923e) f83 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 216) (RestInside.out (n := 216) f84 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 217) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 59), (7, 57), (8, 212), (9, 201), (10, 197), (11, 204), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009241) f84 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 218) (RestInside.exec (n := 218) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 59), (7, 57), (8, 212), (9, 201), (10, 197), (11, 204), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009246) f85 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 219) (RestInside.out (n := 219) f86 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 220) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 59), (7, 219), (8, 212), (9, 201), (10, 197), (11, 204), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009249) f86 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 221) (RestInside.out (n := 221) f87 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 222) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 59), (7, 219), (8, 212), (9, 201), (10, 197), (11, 221), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000924c) f87 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 223) (RestInside.out (n := 223) f88 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 224) (ρ' := [(0, 223), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 59), (7, 219), (8, 212), (9, 201), (10, 197), (11, 221), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000924f) f88 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 225) (RestInside.out (n := 225) f89 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 226) (ρ' := [(0, 225), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 59), (7, 219), (8, 212), (9, 201), (10, 197), (11, 221), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009253) f89 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 227) (RestInside.out (n := 227) f90 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 228) (ρ' := [(0, 227), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 59), (7, 219), (8, 212), (9, 201), (10, 197), (11, 221), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000925b) f90 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 229) (RestInside.out (n := 229) f91 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 230) (ρ' := [(0, 227), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 59), (7, 219), (8, 212), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000925e) f91 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 231) (RestInside.out (n := 231) f92 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 232) (ρ' := [(0, 227), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 219), (8, 212), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009261) f92 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 233) (RestInside.exec (n := 233) (ρ' := [(0, 227), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 219), (8, 212), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009266) f93 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 234) (RestInside.out (n := 234) f94 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 235) (ρ' := [(0, 234), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 219), (8, 212), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009269) f94 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 236) (RestInside.out (n := 236) f95 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 237) (ρ' := [(0, 236), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 219), (8, 212), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000926d) f95 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 238) (RestInside.out (n := 238) f96 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 239) (ρ' := [(0, 238), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 219), (8, 212), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009275) f96 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 240) (RestInside.out (n := 240) f97 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 241) (ρ' := [(0, 238), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 240), (8, 212), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009278) f97 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 242) (RestInside.out (n := 242) f98 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 243) (ρ' := [(0, 238), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 242), (8, 212), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000927b) f98 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 244) (RestInside.out (n := 244) f99 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 245) (ρ' := [(0, 238), (1, 187), (2, 138), (3, 216), (4, 4), (5, 5), (6, 231), (7, 244), (8, 212), (9, 201), (10, 197), (11, 229), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000927e) f99 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l1090e0_5 code

theorem rest_l1090e0_3 [Bindings] (code : CodeMap) :
    Rest (n := 169) code lifted (codeRange 0x300090e0 bytes_l1090e0) [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 161), (11, 55), (12, 156), (13, 167), (14, 163), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]
      77 0x300091d6 bytes_l1090e0_3 b_l1090e0_3 := by
  have f60 : InstrSpec 0x300091d6 [0x4C, 0x8B, 0x74, 0x24, 0x40] (LoadPre 0x300091d6 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x300091d6 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x300091d6 14 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 4] [] [.reg 14, .rip] :=
    (movR64M64Effect_footprint 0x300091d6 14 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (mov_r64_m64_effect_step 0x300091d6 0x4c (by decide) 6 (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f61 : InstrSpec 0x300091db [0x4D, 0x89, 0xF2] (fun s => s.RIP = 0x300091db) (movR64R64Effect 0x300091db 10 14)
      [.gpr 14] [] [.reg 10, .rip] :=
    (movR64R64Effect_footprint 0x300091db 10 14).toInstrSpec (mov_r64_r64_effect_step 0x300091db 0x4d 0xf2 (by decide) (by decide)) pre_rip
  have f62 : InstrSpec 0x300091de [0x49, 0xC1, 0xC2, 0x28] (fun s => s.RIP = 0x300091de) (rolR64Effect 0x300091de 4 10 40)
      [.gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    (rolR64Effect_footprint 0x300091de 4 10 40).toInstrSpec (rol_r64_imm8_effect_step 0x300091de 0x49 0xc2 0x28 (by decide) (by decide) (by decide)) pre_rip
  have f63 : InstrSpec 0x300091e2 [0x48, 0xB9, 0xFF, 0x00, 0xFF, 0x00, 0xFF, 0x00, 0xFF, 0x00] (fun s => s.RIP = 0x300091e2) (movR64Imm64Effect 0x300091e2 1 0xff00ff00ff00ff)
      [] [] [.reg 1, .rip] :=
    (movR64Imm64Effect_footprint 0x300091e2 1 0xff00ff00ff00ff).toInstrSpec (mov_r64_imm64_effect_step 0x300091e2 0x48 0xb9 (by decide) (by decide) 0xff00ff00ff00ff) pre_rip
  have f64 : InstrSpec 0x300091ec [0x49, 0x21, 0xCA] (fun s => s.RIP = 0x300091ec) (andR64R64Effect 0x300091ec 10 1)
      [.gpr 10, .gpr 1] [] [.reg 10, .flags, .rip] :=
    (andR64R64Effect_footprint 0x300091ec 10 1).toInstrSpec (and_r64_r64_effect_step 0x300091ec 0x49 0xca (by decide) (by decide)) pre_rip
  have f65 : InstrSpec 0x300091ef [0x4C, 0x89, 0xF1] (fun s => s.RIP = 0x300091ef) (movR64R64Effect 0x300091ef 1 14)
      [.gpr 14] [] [.reg 1, .rip] :=
    (movR64R64Effect_footprint 0x300091ef 1 14).toInstrSpec (mov_r64_r64_effect_step 0x300091ef 0x4c 0xf1 (by decide) (by decide)) pre_rip
  have f66 : InstrSpec 0x300091f2 [0x48, 0xC1, 0xC1, 0x38] (fun s => s.RIP = 0x300091f2) (rolR64Effect 0x300091f2 4 1 56)
      [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 1, .flags, .rip] :=
    (rolR64Effect_footprint 0x300091f2 4 1 56).toInstrSpec (rol_r64_imm8_effect_step 0x300091f2 0x48 0xc1 0x38 (by decide) (by decide) (by decide)) pre_rip
  have f67 : InstrSpec 0x300091f6 [0x49, 0xBC, 0x00, 0xFF, 0x00, 0xFF, 0x00, 0xFF, 0x00, 0xFF] (fun s => s.RIP = 0x300091f6) (movR64Imm64Effect 0x300091f6 12 0xff00ff00ff00ff00)
      [] [] [.reg 12, .rip] :=
    (movR64Imm64Effect_footprint 0x300091f6 12 0xff00ff00ff00ff00).toInstrSpec (mov_r64_imm64_effect_step 0x300091f6 0x49 0xbc (by decide) (by decide) 0xff00ff00ff00ff00) pre_rip
  have f68 : InstrSpec 0x30009200 [0x4C, 0x21, 0xE1] (fun s => s.RIP = 0x30009200) (andR64R64Effect 0x30009200 1 12)
      [.gpr 1, .gpr 12] [] [.reg 1, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30009200 1 12).toInstrSpec (and_r64_r64_effect_step 0x30009200 0x4c 0xe1 (by decide) (by decide)) pre_rip
  have f69 : InstrSpec 0x30009203 [0x4C, 0x09, 0xD1] (fun s => s.RIP = 0x30009203) (orR64R64Effect 0x30009203 1 10)
      [.gpr 1, .gpr 10] [] [.reg 1, .flags, .rip] :=
    (orR64R64Effect_footprint 0x30009203 1 10).toInstrSpec (or_r64_r64_effect_step 0x30009203 0x4c 0xd1 (by decide) (by decide)) pre_rip
  have f70 : InstrSpec 0x30009206 [0x4C, 0x31, 0xCB] (fun s => s.RIP = 0x30009206) (xorR64R64Effect 0x30009206 3 9)
      [.gpr 3, .gpr 9] [] [.reg 3, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30009206 3 9).toInstrSpec (xor_r64_r64_effect_step 0x30009206 0x4c 0xcb (by decide) (by decide)) pre_rip
  have f71 : InstrSpec 0x30009209 [0x49, 0x31, 0xCE] (fun s => s.RIP = 0x30009209) (xorR64R64Effect 0x30009209 14 1)
      [.gpr 14, .gpr 1] [] [.reg 14, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30009209 14 1).toInstrSpec (xor_r64_r64_effect_step 0x30009209 0x49 0xce (by decide) (by decide)) pre_rip
  have f72 : InstrSpec 0x3000920c [0x49, 0x89, 0xDA] (fun s => s.RIP = 0x3000920c) (movR64R64Effect 0x3000920c 10 3)
      [.gpr 3] [] [.reg 10, .rip] :=
    (movR64R64Effect_footprint 0x3000920c 10 3).toInstrSpec (mov_r64_r64_effect_step 0x3000920c 0x49 0xda (by decide) (by decide)) pre_rip
  have f73 : InstrSpec 0x3000920f [0x49, 0xC1, 0xC2, 0x20] (fun s => s.RIP = 0x3000920f) (rolR64Effect 0x3000920f 4 10 32)
      [.gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    (rolR64Effect_footprint 0x3000920f 4 10 32).toInstrSpec (rol_r64_imm8_effect_step 0x3000920f 0x49 0xc2 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f74 : InstrSpec 0x30009213 [0x4C, 0x33, 0x94, 0xEC, 0x98, 0x01, 0x00, 0x00] (LoadPre 0x30009213 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x198)) s (0x30009213 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30009213 10 (.sib 4 (some 5) 3 (.d32 0x198)))
      [.gpr 10, .gpr 4, .gpr 5] [] [.reg 10, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30009213 10 (.sib 4 (some 5) 3 (.d32 0x198))).toInstrSpec (xor_r64_m64_effect_step 0x30009213 0x4c (by decide) 2 (.sib 4 (some 5) 3 (.d32 0x198)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f75 : InstrSpec 0x3000921b [0x4D, 0x31, 0xF1] (fun s => s.RIP = 0x3000921b) (xorR64R64Effect 0x3000921b 9 14)
      [.gpr 9, .gpr 14] [] [.reg 9, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x3000921b 9 14).toInstrSpec (xor_r64_r64_effect_step 0x3000921b 0x4d 0xf1 (by decide) (by decide)) pre_rip
  have f76 : InstrSpec 0x3000921e [0x4D, 0x31, 0xD1] (fun s => s.RIP = 0x3000921e) (xorR64R64Effect 0x3000921e 9 10)
      [.gpr 9, .gpr 10] [] [.reg 9, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x3000921e 9 10).toInstrSpec (xor_r64_r64_effect_step 0x3000921e 0x4d 0xd1 (by decide) (by decide)) pre_rip
  have f77 : InstrSpec 0x30009221 [0x4C, 0x89, 0x4C, 0x24, 0x08] (StorePre 0x30009221 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x30009221 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30009221 9 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 9, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30009221 9 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (mov_m64_r64_effect_step 0x30009221 0x4c (by decide) 1 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f78 : InstrSpec 0x30009226 [0x4D, 0x31, 0xC3] (fun s => s.RIP = 0x30009226) (xorR64R64Effect 0x30009226 11 8)
      [.gpr 11, .gpr 8] [] [.reg 11, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30009226 11 8).toInstrSpec (xor_r64_r64_effect_step 0x30009226 0x4d 0xc3 (by decide) (by decide)) pre_rip
  have f79 : InstrSpec 0x30009229 [0x4C, 0x31, 0xC3] (fun s => s.RIP = 0x30009229) (xorR64R64Effect 0x30009229 3 8)
      [.gpr 3, .gpr 8] [] [.reg 3, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30009229 3 8).toInstrSpec (xor_r64_r64_effect_step 0x30009229 0x4c 0xc3 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 169) (RestInside.out (n := 169) f60 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 170) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 161), (11, 55), (12, 156), (13, 167), (14, 169), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300091db) f60 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 171) (RestInside.out (n := 171) f61 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 172) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 171), (11, 55), (12, 156), (13, 167), (14, 169), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300091de) f61 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 173) (RestInside.out (n := 173) f62 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 174) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 173), (11, 55), (12, 156), (13, 167), (14, 169), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300091e2) f62 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 175) (RestInside.out (n := 175) f63 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 176) (ρ' := [(0, 111), (1, 175), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 173), (11, 55), (12, 156), (13, 167), (14, 169), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300091ec) f63 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 177) (RestInside.out (n := 177) f64 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 178) (ρ' := [(0, 111), (1, 175), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 177), (11, 55), (12, 156), (13, 167), (14, 169), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300091ef) f64 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 179) (RestInside.out (n := 179) f65 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 180) (ρ' := [(0, 111), (1, 179), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 177), (11, 55), (12, 156), (13, 167), (14, 169), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300091f2) f65 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 181) (RestInside.out (n := 181) f66 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 182) (ρ' := [(0, 111), (1, 181), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 177), (11, 55), (12, 156), (13, 167), (14, 169), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300091f6) f66 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 183) (RestInside.out (n := 183) f67 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 184) (ρ' := [(0, 111), (1, 181), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 177), (11, 55), (12, 183), (13, 167), (14, 169), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009200) f67 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 185) (RestInside.out (n := 185) f68 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 186) (ρ' := [(0, 111), (1, 185), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 177), (11, 55), (12, 183), (13, 167), (14, 169), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009203) f68 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 187) (RestInside.out (n := 187) f69 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 188) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 177), (11, 55), (12, 183), (13, 167), (14, 169), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009206) f69 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 189) (RestInside.out (n := 189) f70 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 190) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 189), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 177), (11, 55), (12, 183), (13, 167), (14, 169), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009209) f70 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 191) (RestInside.out (n := 191) f71 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 192) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 189), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 177), (11, 55), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000920c) f71 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 193) (RestInside.out (n := 193) f72 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 194) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 189), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 193), (11, 55), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000920f) f72 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 195) (RestInside.out (n := 195) f73 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 196) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 189), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 195), (11, 55), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009213) f73 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 197) (RestInside.out (n := 197) f74 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 198) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 189), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 197), (11, 55), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000921b) f74 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 199) (RestInside.out (n := 199) f75 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 200) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 189), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 199), (10, 197), (11, 55), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000921e) f75 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 201) (RestInside.out (n := 201) f76 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 202) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 189), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 201), (10, 197), (11, 55), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009221) f76 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 203) (RestInside.exec (n := 203) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 189), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 201), (10, 197), (11, 55), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009226) f77 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 204) (RestInside.out (n := 204) f78 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 205) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 189), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 201), (10, 197), (11, 204), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009229) f78 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 206) (RestInside.out (n := 206) f79 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 207) (ρ' := [(0, 111), (1, 187), (2, 138), (3, 206), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 201), (10, 197), (11, 204), (12, 183), (13, 167), (14, 191), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000922c) f79 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l1090e0_4 code

theorem rest_l1090e0_2 [Bindings] (code : CodeMap) :
    Rest (n := 132) code lifted (codeRange 0x300090e0 bytes_l1090e0) [(0, 111), (1, 79), (2, 127), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 130), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]
      97 0x30009182 bytes_l1090e0_2 b_l1090e0_2 := by
  have f40 : InstrSpec 0x30009182 [0x4D, 0x21, 0xEA] (fun s => s.RIP = 0x30009182) (andR64R64Effect 0x30009182 10 13)
      [.gpr 10, .gpr 13] [] [.reg 10, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30009182 10 13).toInstrSpec (and_r64_r64_effect_step 0x30009182 0x4d 0xea (by decide) (by decide)) pre_rip
  have f41 : InstrSpec 0x30009185 [0x48, 0xC1, 0xC2, 0x38] (fun s => s.RIP = 0x30009185) (rolR64Effect 0x30009185 4 2 56)
      [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    (rolR64Effect_footprint 0x30009185 4 2 56).toInstrSpec (rol_r64_imm8_effect_step 0x30009185 0x48 0xc2 0x38 (by decide) (by decide) (by decide)) pre_rip
  have f42 : InstrSpec 0x30009189 [0x48, 0x21, 0xCA] (fun s => s.RIP = 0x30009189) (andR64R64Effect 0x30009189 2 1)
      [.gpr 2, .gpr 1] [] [.reg 2, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30009189 2 1).toInstrSpec (and_r64_r64_effect_step 0x30009189 0x48 0xca (by decide) (by decide)) pre_rip
  have f43 : InstrSpec 0x3000918c [0x4C, 0x09, 0xD2] (fun s => s.RIP = 0x3000918c) (orR64R64Effect 0x3000918c 2 10)
      [.gpr 2, .gpr 10] [] [.reg 2, .flags, .rip] :=
    (orR64R64Effect_footprint 0x3000918c 2 10).toInstrSpec (or_r64_r64_effect_step 0x3000918c 0x4c 0xd2 (by decide) (by decide)) pre_rip
  have f44 : InstrSpec 0x3000918f [0x4C, 0x89, 0x64, 0x24, 0x78] (StorePre 0x3000918f 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x3000918f + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x3000918f 12 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 12, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x3000918f 12 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (mov_m64_r64_effect_step 0x3000918f 0x4c (by decide) 4 (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f45 : InstrSpec 0x30009194 [0x4D, 0x89, 0xE2] (fun s => s.RIP = 0x30009194) (movR64R64Effect 0x30009194 10 12)
      [.gpr 12] [] [.reg 10, .rip] :=
    (movR64R64Effect_footprint 0x30009194 10 12).toInstrSpec (mov_r64_r64_effect_step 0x30009194 0x4d 0xe2 (by decide) (by decide)) pre_rip
  have f46 : InstrSpec 0x30009197 [0x49, 0xC1, 0xC2, 0x28] (fun s => s.RIP = 0x30009197) (rolR64Effect 0x30009197 4 10 40)
      [.gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    (rolR64Effect_footprint 0x30009197 4 10 40).toInstrSpec (rol_r64_imm8_effect_step 0x30009197 0x49 0xc2 0x28 (by decide) (by decide) (by decide)) pre_rip
  have f47 : InstrSpec 0x3000919b [0x4D, 0x21, 0xEA] (fun s => s.RIP = 0x3000919b) (andR64R64Effect 0x3000919b 10 13)
      [.gpr 10, .gpr 13] [] [.reg 10, .flags, .rip] :=
    (andR64R64Effect_footprint 0x3000919b 10 13).toInstrSpec (and_r64_r64_effect_step 0x3000919b 0x4d 0xea (by decide) (by decide)) pre_rip
  have f48 : InstrSpec 0x3000919e [0x49, 0xC1, 0xC4, 0x38] (fun s => s.RIP = 0x3000919e) (rolR64Effect 0x3000919e 4 12 56)
      [.gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 12, .flags, .rip] :=
    (rolR64Effect_footprint 0x3000919e 4 12 56).toInstrSpec (rol_r64_imm8_effect_step 0x3000919e 0x49 0xc4 0x38 (by decide) (by decide) (by decide)) pre_rip
  have f49 : InstrSpec 0x300091a2 [0x49, 0x21, 0xCC] (fun s => s.RIP = 0x300091a2) (andR64R64Effect 0x300091a2 12 1)
      [.gpr 12, .gpr 1] [] [.reg 12, .flags, .rip] :=
    (andR64R64Effect_footprint 0x300091a2 12 1).toInstrSpec (and_r64_r64_effect_step 0x300091a2 0x49 0xcc (by decide) (by decide)) pre_rip
  have f50 : InstrSpec 0x300091a5 [0x4D, 0x89, 0xF5] (fun s => s.RIP = 0x300091a5) (movR64R64Effect 0x300091a5 13 14)
      [.gpr 14] [] [.reg 13, .rip] :=
    (movR64R64Effect_footprint 0x300091a5 13 14).toInstrSpec (mov_r64_r64_effect_step 0x300091a5 0x4d 0xf5 (by decide) (by decide)) pre_rip
  have f51 : InstrSpec 0x300091a8 [0x4C, 0x89, 0xB4, 0x24, 0x80, 0x00, 0x00, 0x00] (StorePre 0x300091a8 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x300091a8 + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x300091a8 14 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 14, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300091a8 14 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (mov_m64_r64_effect_step 0x300091a8 0x4c (by decide) 6 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f52 : InstrSpec 0x300091b0 [0x49, 0xC1, 0xC6, 0x28] (fun s => s.RIP = 0x300091b0) (rolR64Effect 0x300091b0 4 14 40)
      [.gpr 14, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 14, .flags, .rip] :=
    (rolR64Effect_footprint 0x300091b0 4 14 40).toInstrSpec (rol_r64_imm8_effect_step 0x300091b0 0x49 0xc6 0x28 (by decide) (by decide) (by decide)) pre_rip
  have f53 : InstrSpec 0x300091b4 [0x4D, 0x09, 0xD4] (fun s => s.RIP = 0x300091b4) (orR64R64Effect 0x300091b4 12 10)
      [.gpr 12, .gpr 10] [] [.reg 12, .flags, .rip] :=
    (orR64R64Effect_footprint 0x300091b4 12 10).toInstrSpec (or_r64_r64_effect_step 0x300091b4 0x4d 0xd4 (by decide) (by decide)) pre_rip
  have f54 : InstrSpec 0x300091b7 [0x4C, 0x89, 0xA4, 0x24, 0x90, 0x00, 0x00, 0x00] (StorePre 0x300091b7 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s (0x300091b7 + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x300091b7 12 (.sib 4 none 0 (.d32 0x90)))
      [.gpr 12, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300091b7 12 (.sib 4 none 0 (.d32 0x90))).toInstrSpec (mov_m64_r64_effect_step 0x300091b7 0x4c (by decide) 4 (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f55 : InstrSpec 0x300091bf [0x49, 0xC1, 0xC5, 0x38] (fun s => s.RIP = 0x300091bf) (rolR64Effect 0x300091bf 4 13 56)
      [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 13, .flags, .rip] :=
    (rolR64Effect_footprint 0x300091bf 4 13 56).toInstrSpec (rol_r64_imm8_effect_step 0x300091bf 0x49 0xc5 0x38 (by decide) (by decide) (by decide)) pre_rip
  have f56 : InstrSpec 0x300091c3 [0x49, 0xBA, 0xFF, 0x00, 0xFF, 0x00, 0xFF, 0x00, 0xFF, 0x00] (fun s => s.RIP = 0x300091c3) (movR64Imm64Effect 0x300091c3 10 0xff00ff00ff00ff)
      [] [] [.reg 10, .rip] :=
    (movR64Imm64Effect_footprint 0x300091c3 10 0xff00ff00ff00ff).toInstrSpec (mov_r64_imm64_effect_step 0x300091c3 0x49 0xba (by decide) (by decide) 0xff00ff00ff00ff) pre_rip
  have f57 : InstrSpec 0x300091cd [0x4D, 0x21, 0xD6] (fun s => s.RIP = 0x300091cd) (andR64R64Effect 0x300091cd 14 10)
      [.gpr 14, .gpr 10] [] [.reg 14, .flags, .rip] :=
    (andR64R64Effect_footprint 0x300091cd 14 10).toInstrSpec (and_r64_r64_effect_step 0x300091cd 0x4d 0xd6 (by decide) (by decide)) pre_rip
  have f58 : InstrSpec 0x300091d0 [0x49, 0x21, 0xCD] (fun s => s.RIP = 0x300091d0) (andR64R64Effect 0x300091d0 13 1)
      [.gpr 13, .gpr 1] [] [.reg 13, .flags, .rip] :=
    (andR64R64Effect_footprint 0x300091d0 13 1).toInstrSpec (and_r64_r64_effect_step 0x300091d0 0x49 0xcd (by decide) (by decide)) pre_rip
  have f59 : InstrSpec 0x300091d3 [0x4D, 0x09, 0xF5] (fun s => s.RIP = 0x300091d3) (orR64R64Effect 0x300091d3 13 14)
      [.gpr 13, .gpr 14] [] [.reg 13, .flags, .rip] :=
    (orR64R64Effect_footprint 0x300091d3 13 14).toInstrSpec (or_r64_r64_effect_step 0x300091d3 0x4d 0xf5 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 132) (RestInside.out (n := 132) f40 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 133) (ρ' := [(0, 111), (1, 79), (2, 127), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 132), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009185) f40 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 134) (RestInside.out (n := 134) f41 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 135) (ρ' := [(0, 111), (1, 79), (2, 134), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 132), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009189) f41 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 136) (RestInside.out (n := 136) f42 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 137) (ρ' := [(0, 111), (1, 79), (2, 136), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 132), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000918c) f42 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 138) (RestInside.out (n := 138) f43 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 139) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 132), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000918f) f43 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 140) (RestInside.exec (n := 140) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 132), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009194) f44 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 141) (RestInside.out (n := 141) f45 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 142) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 141), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009197) f45 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 143) (RestInside.out (n := 143) f46 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 144) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 143), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000919b) f46 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 145) (RestInside.out (n := 145) f47 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 146) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 145), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000919e) f47 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 147) (RestInside.out (n := 147) f48 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 148) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 145), (11, 55), (12, 147), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300091a2) f48 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 149) (RestInside.out (n := 149) f49 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 150) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 145), (11, 55), (12, 149), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300091a5) f49 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 151) (RestInside.out (n := 151) f50 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 152) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 145), (11, 55), (12, 149), (13, 151), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300091a8) f50 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 153) (RestInside.exec (n := 153) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 145), (11, 55), (12, 149), (13, 151), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300091b0) f51 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 154) (RestInside.out (n := 154) f52 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 155) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 145), (11, 55), (12, 149), (13, 151), (14, 154), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300091b4) f52 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 156) (RestInside.out (n := 156) f53 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 157) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 145), (11, 55), (12, 156), (13, 151), (14, 154), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300091b7) f53 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 158) (RestInside.exec (n := 158) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 145), (11, 55), (12, 156), (13, 151), (14, 154), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300091bf) f54 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 159) (RestInside.out (n := 159) f55 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 160) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 145), (11, 55), (12, 156), (13, 159), (14, 154), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300091c3) f55 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 161) (RestInside.out (n := 161) f56 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 162) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 161), (11, 55), (12, 156), (13, 159), (14, 154), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300091cd) f56 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 163) (RestInside.out (n := 163) f57 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 164) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 161), (11, 55), (12, 156), (13, 159), (14, 163), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300091d0) f57 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 165) (RestInside.out (n := 165) f58 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 166) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 161), (11, 55), (12, 156), (13, 165), (14, 163), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300091d3) f58 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 167) (RestInside.out (n := 167) f59 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 168) (ρ' := [(0, 111), (1, 79), (2, 138), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 161), (11, 55), (12, 156), (13, 167), (14, 163), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300091d6) f59 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l1090e0_3 code

theorem rest_l1090e0_1 [Bindings] (code : CodeMap) :
    Rest (n := 93) code lifted (codeRange 0x300090e0 bytes_l1090e0) [(0, 89), (1, 79), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 91), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]
      117 0x3000913b bytes_l1090e0_1 b_l1090e0_1 := by
  have f20 : InstrSpec 0x3000913b [0x49, 0xC1, 0xC0, 0x38] (fun s => s.RIP = 0x3000913b) (rolR64Effect 0x3000913b 4 8 56)
      [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 8, .flags, .rip] :=
    (rolR64Effect_footprint 0x3000913b 4 8 56).toInstrSpec (rol_r64_imm8_effect_step 0x3000913b 0x49 0xc0 0x38 (by decide) (by decide) (by decide)) pre_rip
  have f21 : InstrSpec 0x3000913f [0x49, 0x21, 0xC8] (fun s => s.RIP = 0x3000913f) (andR64R64Effect 0x3000913f 8 1)
      [.gpr 8, .gpr 1] [] [.reg 8, .flags, .rip] :=
    (andR64R64Effect_footprint 0x3000913f 8 1).toInstrSpec (and_r64_r64_effect_step 0x3000913f 0x49 0xc8 (by decide) (by decide)) pre_rip
  have f22 : InstrSpec 0x30009142 [0x48, 0x89, 0xFA] (fun s => s.RIP = 0x30009142) (movR64R64Effect 0x30009142 2 7)
      [.gpr 7] [] [.reg 2, .rip] :=
    (movR64R64Effect_footprint 0x30009142 2 7).toInstrSpec (mov_r64_r64_effect_step 0x30009142 0x48 0xfa (by decide) (by decide)) pre_rip
  have f23 : InstrSpec 0x30009145 [0x48, 0xC1, 0xC2, 0x28] (fun s => s.RIP = 0x30009145) (rolR64Effect 0x30009145 4 2 40)
      [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    (rolR64Effect_footprint 0x30009145 4 2 40).toInstrSpec (rol_r64_imm8_effect_step 0x30009145 0x48 0xc2 0x28 (by decide) (by decide) (by decide)) pre_rip
  have f24 : InstrSpec 0x30009149 [0x49, 0x09, 0xC0] (fun s => s.RIP = 0x30009149) (orR64R64Effect 0x30009149 8 0)
      [.gpr 8, .gpr 0] [] [.reg 8, .flags, .rip] :=
    (orR64R64Effect_footprint 0x30009149 8 0).toInstrSpec (or_r64_r64_effect_step 0x30009149 0x49 0xc0 (by decide) (by decide)) pre_rip
  have f25 : InstrSpec 0x3000914c [0x48, 0x89, 0xF8] (fun s => s.RIP = 0x3000914c) (movR64R64Effect 0x3000914c 0 7)
      [.gpr 7] [] [.reg 0, .rip] :=
    (movR64R64Effect_footprint 0x3000914c 0 7).toInstrSpec (mov_r64_r64_effect_step 0x3000914c 0x48 0xf8 (by decide) (by decide)) pre_rip
  have f26 : InstrSpec 0x3000914f [0x48, 0xC1, 0xC0, 0x38] (fun s => s.RIP = 0x3000914f) (rolR64Effect 0x3000914f 4 0 56)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    (rolR64Effect_footprint 0x3000914f 4 0 56).toInstrSpec (rol_r64_imm8_effect_step 0x3000914f 0x48 0xc0 0x38 (by decide) (by decide) (by decide)) pre_rip
  have f27 : InstrSpec 0x30009153 [0x4C, 0x21, 0xEA] (fun s => s.RIP = 0x30009153) (andR64R64Effect 0x30009153 2 13)
      [.gpr 2, .gpr 13] [] [.reg 2, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30009153 2 13).toInstrSpec (and_r64_r64_effect_step 0x30009153 0x4c 0xea (by decide) (by decide)) pre_rip
  have f28 : InstrSpec 0x30009156 [0x48, 0x21, 0xC8] (fun s => s.RIP = 0x30009156) (andR64R64Effect 0x30009156 0 1)
      [.gpr 0, .gpr 1] [] [.reg 0, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30009156 0 1).toInstrSpec (and_r64_r64_effect_step 0x30009156 0x48 0xc8 (by decide) (by decide)) pre_rip
  have f29 : InstrSpec 0x30009159 [0x48, 0x09, 0xD0] (fun s => s.RIP = 0x30009159) (orR64R64Effect 0x30009159 0 2)
      [.gpr 0, .gpr 2] [] [.reg 0, .flags, .rip] :=
    (orR64R64Effect_footprint 0x30009159 0 2).toInstrSpec (or_r64_r64_effect_step 0x30009159 0x48 0xd0 (by decide) (by decide)) pre_rip
  have f30 : InstrSpec 0x3000915c [0x48, 0x89, 0xF2] (fun s => s.RIP = 0x3000915c) (movR64R64Effect 0x3000915c 2 6)
      [.gpr 6] [] [.reg 2, .rip] :=
    (movR64R64Effect_footprint 0x3000915c 2 6).toInstrSpec (mov_r64_r64_effect_step 0x3000915c 0x48 0xf2 (by decide) (by decide)) pre_rip
  have f31 : InstrSpec 0x3000915f [0x48, 0xC1, 0xC2, 0x28] (fun s => s.RIP = 0x3000915f) (rolR64Effect 0x3000915f 4 2 40)
      [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    (rolR64Effect_footprint 0x3000915f 4 2 40).toInstrSpec (rol_r64_imm8_effect_step 0x3000915f 0x48 0xc2 0x28 (by decide) (by decide) (by decide)) pre_rip
  have f32 : InstrSpec 0x30009163 [0x4C, 0x21, 0xEA] (fun s => s.RIP = 0x30009163) (andR64R64Effect 0x30009163 2 13)
      [.gpr 2, .gpr 13] [] [.reg 2, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30009163 2 13).toInstrSpec (and_r64_r64_effect_step 0x30009163 0x4c 0xea (by decide) (by decide)) pre_rip
  have f33 : InstrSpec 0x30009166 [0x49, 0x89, 0xF7] (fun s => s.RIP = 0x30009166) (movR64R64Effect 0x30009166 15 6)
      [.gpr 6] [] [.reg 15, .rip] :=
    (movR64R64Effect_footprint 0x30009166 15 6).toInstrSpec (mov_r64_r64_effect_step 0x30009166 0x49 0xf7 (by decide) (by decide)) pre_rip
  have f34 : InstrSpec 0x30009169 [0x49, 0xC1, 0xC7, 0x38] (fun s => s.RIP = 0x30009169) (rolR64Effect 0x30009169 4 15 56)
      [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 15, .flags, .rip] :=
    (rolR64Effect_footprint 0x30009169 4 15 56).toInstrSpec (rol_r64_imm8_effect_step 0x30009169 0x49 0xc7 0x38 (by decide) (by decide) (by decide)) pre_rip
  have f35 : InstrSpec 0x3000916d [0x49, 0x21, 0xCF] (fun s => s.RIP = 0x3000916d) (andR64R64Effect 0x3000916d 15 1)
      [.gpr 15, .gpr 1] [] [.reg 15, .flags, .rip] :=
    (andR64R64Effect_footprint 0x3000916d 15 1).toInstrSpec (and_r64_r64_effect_step 0x3000916d 0x49 0xcf (by decide) (by decide)) pre_rip
  have f36 : InstrSpec 0x30009170 [0x49, 0x09, 0xD7] (fun s => s.RIP = 0x30009170) (orR64R64Effect 0x30009170 15 2)
      [.gpr 15, .gpr 2] [] [.reg 15, .flags, .rip] :=
    (orR64R64Effect_footprint 0x30009170 15 2).toInstrSpec (or_r64_r64_effect_step 0x30009170 0x49 0xd7 (by decide) (by decide)) pre_rip
  have f37 : InstrSpec 0x30009173 [0x4C, 0x89, 0xD2] (fun s => s.RIP = 0x30009173) (movR64R64Effect 0x30009173 2 10)
      [.gpr 10] [] [.reg 2, .rip] :=
    (movR64R64Effect_footprint 0x30009173 2 10).toInstrSpec (mov_r64_r64_effect_step 0x30009173 0x4c 0xd2 (by decide) (by decide)) pre_rip
  have f38 : InstrSpec 0x30009176 [0x4C, 0x89, 0x94, 0x24, 0x88, 0x00, 0x00, 0x00] (StorePre 0x30009176 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x30009176 + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x30009176 10 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 10, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30009176 10 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (mov_m64_r64_effect_step 0x30009176 0x4c (by decide) 2 (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f39 : InstrSpec 0x3000917e [0x49, 0xC1, 0xC2, 0x28] (fun s => s.RIP = 0x3000917e) (rolR64Effect 0x3000917e 4 10 40)
      [.gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    (rolR64Effect_footprint 0x3000917e 4 10 40).toInstrSpec (rol_r64_imm8_effect_step 0x3000917e 0x49 0xc2 0x28 (by decide) (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 93) (RestInside.out (n := 93) f20 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 94) (ρ' := [(0, 89), (1, 79), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 93), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000913f) f20 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 95) (RestInside.out (n := 95) f21 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 96) (ρ' := [(0, 89), (1, 79), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 95), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009142) f21 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 97) (RestInside.out (n := 97) f22 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 98) (ρ' := [(0, 89), (1, 79), (2, 97), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 95), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009145) f22 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 99) (RestInside.out (n := 99) f23 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 100) (ρ' := [(0, 89), (1, 79), (2, 99), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 95), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009149) f23 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 101) (RestInside.out (n := 101) f24 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 102) (ρ' := [(0, 89), (1, 79), (2, 99), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000914c) f24 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 103) (RestInside.out (n := 103) f25 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 104) (ρ' := [(0, 103), (1, 79), (2, 99), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000914f) f25 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 105) (RestInside.out (n := 105) f26 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 106) (ρ' := [(0, 105), (1, 79), (2, 99), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009153) f26 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 107) (RestInside.out (n := 107) f27 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 108) (ρ' := [(0, 105), (1, 79), (2, 107), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009156) f27 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 109) (RestInside.out (n := 109) f28 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 110) (ρ' := [(0, 109), (1, 79), (2, 107), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009159) f28 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 111) (RestInside.out (n := 111) f29 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 112) (ρ' := [(0, 111), (1, 79), (2, 107), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000915c) f29 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 113) (RestInside.out (n := 113) f30 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 114) (ρ' := [(0, 111), (1, 79), (2, 113), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000915f) f30 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 115) (RestInside.out (n := 115) f31 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 116) (ρ' := [(0, 111), (1, 79), (2, 115), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009163) f31 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 117) (RestInside.out (n := 117) f32 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 118) (ρ' := [(0, 111), (1, 79), (2, 117), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009166) f32 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 119) (RestInside.out (n := 119) f33 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 120) (ρ' := [(0, 111), (1, 79), (2, 117), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (15, 119), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009169) f33 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 121) (RestInside.out (n := 121) f34 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 122) (ρ' := [(0, 111), (1, 79), (2, 117), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (15, 121), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000916d) f34 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 123) (RestInside.out (n := 123) f35 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 124) (ρ' := [(0, 111), (1, 79), (2, 117), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (15, 123), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009170) f35 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 125) (RestInside.out (n := 125) f36 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 126) (ρ' := [(0, 111), (1, 79), (2, 117), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009173) f36 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 127) (RestInside.out (n := 127) f37 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 128) (ρ' := [(0, 111), (1, 79), (2, 127), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009176) f37 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 129) (RestInside.exec (n := 129) (ρ' := [(0, 111), (1, 79), (2, 127), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000917e) f38 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 130) (RestInside.out (n := 130) f39 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 131) (ρ' := [(0, 111), (1, 79), (2, 127), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 101), (9, 83), (10, 130), (11, 55), (12, 63), (13, 71), (14, 65), (15, 125), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009182) f39 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l1090e0_2 code

theorem rest_l1090e0 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x300090e0 bytes_l1090e0) (entryMap (live .l1090e0))
      137 0x300090e0 bytes_l1090e0 b_l1090e0 := by
  have f0 : InstrSpec 0x300090e0 [0x48, 0x8B, 0x5C, 0x24, 0x08] (LoadPre 0x300090e0 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x300090e0 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x300090e0 3 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (movR64M64Effect_footprint 0x300090e0 3 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (mov_r64_m64_effect_step 0x300090e0 0x48 (by decide) 3 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x300090e5 [0x4C, 0x8B, 0x5C, 0x24, 0x10] (LoadPre 0x300090e5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x300090e5 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x300090e5 11 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 4] [] [.reg 11, .rip] :=
    (movR64M64Effect_footprint 0x300090e5 11 (.sib 4 none 0 (.d8 0x10))).toInstrSpec (mov_r64_m64_effect_step 0x300090e5 0x4c (by decide) 3 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f2 : InstrSpec 0x300090ea [0x48, 0x8B, 0x7C, 0x24, 0x18] (LoadPre 0x300090ea (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x300090ea + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x300090ea 7 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (movR64M64Effect_footprint 0x300090ea 7 (.sib 4 none 0 (.d8 0x18))).toInstrSpec (mov_r64_m64_effect_step 0x300090ea 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x300090ef [0x48, 0x8B, 0x74, 0x24, 0x20] (LoadPre 0x300090ef (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x300090ef + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x300090ef 6 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movR64M64Effect_footprint 0x300090ef 6 (.sib 4 none 0 (.d8 0x20))).toInstrSpec (mov_r64_m64_effect_step 0x300090ef 0x48 (by decide) 6 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f4 : InstrSpec 0x300090f4 [0x4C, 0x8B, 0x54, 0x24, 0x28] (LoadPre 0x300090f4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x300090f4 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x300090f4 10 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 4] [] [.reg 10, .rip] :=
    (movR64M64Effect_footprint 0x300090f4 10 (.sib 4 none 0 (.d8 0x28))).toInstrSpec (mov_r64_m64_effect_step 0x300090f4 0x4c (by decide) 2 (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x300090f9 [0x4C, 0x8B, 0x64, 0x24, 0x30] (LoadPre 0x300090f9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x300090f9 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x300090f9 12 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 4] [] [.reg 12, .rip] :=
    (movR64M64Effect_footprint 0x300090f9 12 (.sib 4 none 0 (.d8 0x30))).toInstrSpec (mov_r64_m64_effect_step 0x300090f9 0x4c (by decide) 4 (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f6 : InstrSpec 0x300090fe [0x4C, 0x8B, 0x74, 0x24, 0x38] (LoadPre 0x300090fe (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x300090fe + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x300090fe 14 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 4] [] [.reg 14, .rip] :=
    (movR64M64Effect_footprint 0x300090fe 14 (.sib 4 none 0 (.d8 0x38))).toInstrSpec (mov_r64_m64_effect_step 0x300090fe 0x4c (by decide) 6 (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f7 : InstrSpec 0x30009103 [0x48, 0x89, 0xD8] (fun s => s.RIP = 0x30009103) (movR64R64Effect 0x30009103 0 3)
      [.gpr 3] [] [.reg 0, .rip] :=
    (movR64R64Effect_footprint 0x30009103 0 3).toInstrSpec (mov_r64_r64_effect_step 0x30009103 0x48 0xd8 (by decide) (by decide)) pre_rip
  have f8 : InstrSpec 0x30009106 [0x48, 0xC1, 0xC0, 0x28] (fun s => s.RIP = 0x30009106) (rolR64Effect 0x30009106 4 0 40)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    (rolR64Effect_footprint 0x30009106 4 0 40).toInstrSpec (rol_r64_imm8_effect_step 0x30009106 0x48 0xc0 0x28 (by decide) (by decide) (by decide)) pre_rip
  have f9 : InstrSpec 0x3000910a [0x49, 0xBD, 0xFF, 0x00, 0xFF, 0x00, 0xFF, 0x00, 0xFF, 0x00] (fun s => s.RIP = 0x3000910a) (movR64Imm64Effect 0x3000910a 13 0xff00ff00ff00ff)
      [] [] [.reg 13, .rip] :=
    (movR64Imm64Effect_footprint 0x3000910a 13 0xff00ff00ff00ff).toInstrSpec (mov_r64_imm64_effect_step 0x3000910a 0x49 0xbd (by decide) (by decide) 0xff00ff00ff00ff) pre_rip
  have f10 : InstrSpec 0x30009114 [0x4C, 0x21, 0xE8] (fun s => s.RIP = 0x30009114) (andR64R64Effect 0x30009114 0 13)
      [.gpr 0, .gpr 13] [] [.reg 0, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30009114 0 13).toInstrSpec (and_r64_r64_effect_step 0x30009114 0x4c 0xe8 (by decide) (by decide)) pre_rip
  have f11 : InstrSpec 0x30009117 [0x49, 0x89, 0xD9] (fun s => s.RIP = 0x30009117) (movR64R64Effect 0x30009117 9 3)
      [.gpr 3] [] [.reg 9, .rip] :=
    (movR64R64Effect_footprint 0x30009117 9 3).toInstrSpec (mov_r64_r64_effect_step 0x30009117 0x49 0xd9 (by decide) (by decide)) pre_rip
  have f12 : InstrSpec 0x3000911a [0x49, 0xC1, 0xC1, 0x38] (fun s => s.RIP = 0x3000911a) (rolR64Effect 0x3000911a 4 9 56)
      [.gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 9, .flags, .rip] :=
    (rolR64Effect_footprint 0x3000911a 4 9 56).toInstrSpec (rol_r64_imm8_effect_step 0x3000911a 0x49 0xc1 0x38 (by decide) (by decide) (by decide)) pre_rip
  have f13 : InstrSpec 0x3000911e [0x48, 0xB9, 0x00, 0xFF, 0x00, 0xFF, 0x00, 0xFF, 0x00, 0xFF] (fun s => s.RIP = 0x3000911e) (movR64Imm64Effect 0x3000911e 1 0xff00ff00ff00ff00)
      [] [] [.reg 1, .rip] :=
    (movR64Imm64Effect_footprint 0x3000911e 1 0xff00ff00ff00ff00).toInstrSpec (mov_r64_imm64_effect_step 0x3000911e 0x48 0xb9 (by decide) (by decide) 0xff00ff00ff00ff00) pre_rip
  have f14 : InstrSpec 0x30009128 [0x49, 0x21, 0xC9] (fun s => s.RIP = 0x30009128) (andR64R64Effect 0x30009128 9 1)
      [.gpr 9, .gpr 1] [] [.reg 9, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30009128 9 1).toInstrSpec (and_r64_r64_effect_step 0x30009128 0x49 0xc9 (by decide) (by decide)) pre_rip
  have f15 : InstrSpec 0x3000912b [0x49, 0x09, 0xC1] (fun s => s.RIP = 0x3000912b) (orR64R64Effect 0x3000912b 9 0)
      [.gpr 9, .gpr 0] [] [.reg 9, .flags, .rip] :=
    (orR64R64Effect_footprint 0x3000912b 9 0).toInstrSpec (or_r64_r64_effect_step 0x3000912b 0x49 0xc1 (by decide) (by decide)) pre_rip
  have f16 : InstrSpec 0x3000912e [0x4C, 0x89, 0xD8] (fun s => s.RIP = 0x3000912e) (movR64R64Effect 0x3000912e 0 11)
      [.gpr 11] [] [.reg 0, .rip] :=
    (movR64R64Effect_footprint 0x3000912e 0 11).toInstrSpec (mov_r64_r64_effect_step 0x3000912e 0x4c 0xd8 (by decide) (by decide)) pre_rip
  have f17 : InstrSpec 0x30009131 [0x48, 0xC1, 0xC0, 0x28] (fun s => s.RIP = 0x30009131) (rolR64Effect 0x30009131 4 0 40)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    (rolR64Effect_footprint 0x30009131 4 0 40).toInstrSpec (rol_r64_imm8_effect_step 0x30009131 0x48 0xc0 0x28 (by decide) (by decide) (by decide)) pre_rip
  have f18 : InstrSpec 0x30009135 [0x4C, 0x21, 0xE8] (fun s => s.RIP = 0x30009135) (andR64R64Effect 0x30009135 0 13)
      [.gpr 0, .gpr 13] [] [.reg 0, .flags, .rip] :=
    (andR64R64Effect_footprint 0x30009135 0 13).toInstrSpec (and_r64_r64_effect_step 0x30009135 0x4c 0xe8 (by decide) (by decide)) pre_rip
  have f19 : InstrSpec 0x30009138 [0x4D, 0x89, 0xD8] (fun s => s.RIP = 0x30009138) (movR64R64Effect 0x30009138 8 11)
      [.gpr 11] [] [.reg 8, .rip] :=
    (movR64R64Effect_footprint 0x30009138 8 11).toInstrSpec (mov_r64_r64_effect_step 0x30009138 0x4d 0xd8 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(3, 53), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300090e5) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(3, 53), (4, 4), (5, 5), (11, 55), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300090ea) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(3, 53), (4, 4), (5, 5), (7, 57), (11, 55), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300090ef) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (11, 55), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300090f4) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (10, 61), (11, 55), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300090f9) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (10, 61), (11, 55), (12, 63), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300090fe) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f6 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (10, 61), (11, 55), (12, 63), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009103) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f7 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 68) (ρ' := [(0, 67), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (10, 61), (11, 55), (12, 63), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009106) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 69) (RestInside.out (n := 69) f8 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 70) (ρ' := [(0, 69), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (10, 61), (11, 55), (12, 63), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000910a) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f9 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 69), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009114) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f10 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(0, 73), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009117) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f11 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(0, 73), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (9, 75), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000911a) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f12 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 73), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (9, 77), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000911e) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f13 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 73), (1, 79), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (9, 77), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009128) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.out (n := 81) f14 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 82) (ρ' := [(0, 73), (1, 79), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (9, 81), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000912b) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 83) (RestInside.out (n := 83) f15 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 84) (ρ' := [(0, 73), (1, 79), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000912e) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 85) (RestInside.out (n := 85) f16 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 86) (ρ' := [(0, 85), (1, 79), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009131) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 87) (RestInside.out (n := 87) f17 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 88) (ρ' := [(0, 87), (1, 79), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009135) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 89) (RestInside.out (n := 89) f18 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 90) (ρ' := [(0, 89), (1, 79), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009138) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 91) (RestInside.out (n := 91) f19 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 92) (ρ' := [(0, 89), (1, 79), (3, 53), (4, 4), (5, 5), (6, 59), (7, 57), (8, 91), (9, 83), (10, 61), (11, 55), (12, 63), (13, 71), (14, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000913b) f19 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l1090e0_1 code

theorem block_l1090e0 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l1090e0 :=
  Rest.liftedBlock (rest_l1090e0 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l1090e0 x hx)

theorem rest_l109326 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30009326 bytes_l109326) (entryMap (live .l109326))
      2 0x30009326 bytes_l109326 b_l109326 := by
  have f0 : InstrSpec 0x30009326 [0x48, 0x89, 0xDF] (fun s => s.RIP = 0x30009326) (movR64R64Effect 0x30009326 7 3)
      [.gpr 3] [] [.reg 7, .rip] :=
    (movR64R64Effect_footprint 0x30009326 7 3).toInstrSpec (mov_r64_r64_effect_step 0x30009326 0x48 0xdf (by decide) (by decide)) pre_rip
  have f1 : InstrSpec 0x30009329 [0xE8, 0x02, 0x75, 0xFF, 0xFF] (PushPre 0x30009329 5) (callEffect (fun _ => 0x30000830) 0x3000932e)
      [.gpr 4] [] [.reg 4, .rip] :=
    (callEffect_footprint 0x30009329 0x30000830 0x3000932e).toInstrSpec (call_rel32_effect_step 0x30009329 0xffff7502 (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(3, 3), (4, 4), (5, 5), (7, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009329) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(3, 3), (4, 55), (5, 5), (7, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30000830) f1 (fun _ _ => rfl) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 57) (by decide) (by decide) rfl rfl

theorem block_l109326 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l109326 :=
  Rest.liftedBlock (rest_l109326 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l109326 x hx)

theorem rest_l10932e [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x3000932e bytes_l10932e) (entryMap (live .l10932e))
      19 0x3000932e bytes_l10932e b_l10932e := by
  have f0 : InstrSpec 0x3000932e [0x48, 0x8B, 0x84, 0xEC, 0xD8, 0x01, 0x00, 0x00] (LoadPre 0x3000932e (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1d8)) s (0x3000932e + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x3000932e 0 (.sib 4 (some 5) 3 (.d32 0x1d8)))
      [.gpr 4, .gpr 5] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x3000932e 0 (.sib 4 (some 5) 3 (.d32 0x1d8))).toInstrSpec (mov_r64_m64_effect_step 0x3000932e 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x1d8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x30009336 [0x48, 0x31, 0x44, 0x24, 0x08] (StorePre 0x30009336 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x30009336 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30009336 5 64 0 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30009336 5 0 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (xor_m64_r64_effect_step 0x30009336 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f2 : InstrSpec 0x3000933b [0x48, 0x8B, 0x84, 0xEC, 0xE0, 0x01, 0x00, 0x00] (LoadPre 0x3000933b (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1e0)) s (0x3000933b + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x3000933b 0 (.sib 4 (some 5) 3 (.d32 0x1e0)))
      [.gpr 4, .gpr 5] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x3000933b 0 (.sib 4 (some 5) 3 (.d32 0x1e0))).toInstrSpec (mov_r64_m64_effect_step 0x3000933b 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x1e0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x30009343 [0x48, 0x31, 0x44, 0x24, 0x10] (StorePre 0x30009343 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x30009343 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30009343 5 64 0 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30009343 5 0 (.sib 4 none 0 (.d8 0x10))).toInstrSpec (xor_m64_r64_effect_step 0x30009343 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f4 : InstrSpec 0x30009348 [0x48, 0x8B, 0x84, 0xEC, 0xE8, 0x01, 0x00, 0x00] (LoadPre 0x30009348 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1e8)) s (0x30009348 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30009348 0 (.sib 4 (some 5) 3 (.d32 0x1e8)))
      [.gpr 4, .gpr 5] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30009348 0 (.sib 4 (some 5) 3 (.d32 0x1e8))).toInstrSpec (mov_r64_m64_effect_step 0x30009348 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x1e8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x30009350 [0x48, 0x31, 0x44, 0x24, 0x18] (StorePre 0x30009350 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x30009350 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30009350 5 64 0 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30009350 5 0 (.sib 4 none 0 (.d8 0x18))).toInstrSpec (xor_m64_r64_effect_step 0x30009350 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f6 : InstrSpec 0x30009355 [0x48, 0x8B, 0x84, 0xEC, 0xF0, 0x01, 0x00, 0x00] (LoadPre 0x30009355 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1f0)) s (0x30009355 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30009355 0 (.sib 4 (some 5) 3 (.d32 0x1f0)))
      [.gpr 4, .gpr 5] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30009355 0 (.sib 4 (some 5) 3 (.d32 0x1f0))).toInstrSpec (mov_r64_m64_effect_step 0x30009355 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x1f0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f7 : InstrSpec 0x3000935d [0x48, 0x31, 0x44, 0x24, 0x20] (StorePre 0x3000935d 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x3000935d + BitVec.ofNat 64 5)) 8) (xorMREffect 0x3000935d 5 64 0 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x3000935d 5 0 (.sib 4 none 0 (.d8 0x20))).toInstrSpec (xor_m64_r64_effect_step 0x3000935d 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f8 : InstrSpec 0x30009362 [0x48, 0x8B, 0x84, 0xEC, 0xF8, 0x01, 0x00, 0x00] (LoadPre 0x30009362 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x1f8)) s (0x30009362 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30009362 0 (.sib 4 (some 5) 3 (.d32 0x1f8)))
      [.gpr 4, .gpr 5] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30009362 0 (.sib 4 (some 5) 3 (.d32 0x1f8))).toInstrSpec (mov_r64_m64_effect_step 0x30009362 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x1f8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f9 : InstrSpec 0x3000936a [0x48, 0x31, 0x44, 0x24, 0x28] (StorePre 0x3000936a 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x3000936a + BitVec.ofNat 64 5)) 8) (xorMREffect 0x3000936a 5 64 0 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x3000936a 5 0 (.sib 4 none 0 (.d8 0x28))).toInstrSpec (xor_m64_r64_effect_step 0x3000936a 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f10 : InstrSpec 0x3000936f [0x48, 0x8B, 0x84, 0xEC, 0x00, 0x02, 0x00, 0x00] (LoadPre 0x3000936f (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x200)) s (0x3000936f + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x3000936f 0 (.sib 4 (some 5) 3 (.d32 0x200)))
      [.gpr 4, .gpr 5] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x3000936f 0 (.sib 4 (some 5) 3 (.d32 0x200))).toInstrSpec (mov_r64_m64_effect_step 0x3000936f 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x200)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f11 : InstrSpec 0x30009377 [0x48, 0x31, 0x44, 0x24, 0x30] (StorePre 0x30009377 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x30009377 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30009377 5 64 0 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30009377 5 0 (.sib 4 none 0 (.d8 0x30))).toInstrSpec (xor_m64_r64_effect_step 0x30009377 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f12 : InstrSpec 0x3000937c [0x48, 0x8B, 0x84, 0xEC, 0x08, 0x02, 0x00, 0x00] (LoadPre 0x3000937c (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x208)) s (0x3000937c + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x3000937c 0 (.sib 4 (some 5) 3 (.d32 0x208)))
      [.gpr 4, .gpr 5] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x3000937c 0 (.sib 4 (some 5) 3 (.d32 0x208))).toInstrSpec (mov_r64_m64_effect_step 0x3000937c 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x208)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f13 : InstrSpec 0x30009384 [0x48, 0x31, 0x44, 0x24, 0x38] (StorePre 0x30009384 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x30009384 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30009384 5 64 0 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30009384 5 0 (.sib 4 none 0 (.d8 0x38))).toInstrSpec (xor_m64_r64_effect_step 0x30009384 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f14 : InstrSpec 0x30009389 [0x48, 0x8B, 0x84, 0xEC, 0x10, 0x02, 0x00, 0x00] (LoadPre 0x30009389 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x210)) s (0x30009389 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30009389 0 (.sib 4 (some 5) 3 (.d32 0x210)))
      [.gpr 4, .gpr 5] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30009389 0 (.sib 4 (some 5) 3 (.d32 0x210))).toInstrSpec (mov_r64_m64_effect_step 0x30009389 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x210)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f15 : InstrSpec 0x30009391 [0x48, 0x31, 0x44, 0x24, 0x40] (StorePre 0x30009391 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x30009391 + BitVec.ofNat 64 5)) 8) (xorMREffect 0x30009391 5 64 0 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 0, .gpr 4] [] [.flags, .rip] :=
    (xorMREffect64_footprint 0x30009391 5 0 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (xor_m64_r64_effect_step 0x30009391 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f16 : InstrSpec 0x30009396 [0xBE, 0x08, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30009396) (movR32Imm32Effect 0x30009396 5 6 0x8)
      [] [] [.reg 6, .rip] :=
    (movR32Imm32Effect_footprint 0x30009396 5 6 0x8).toInstrSpec (mov_r32_imm32_effect_step 0x30009396 0xbe (by decide) 0x8) pre_rip
  have f17 : InstrSpec 0x3000939b [0x48, 0x89, 0xDF] (fun s => s.RIP = 0x3000939b) (movR64R64Effect 0x3000939b 7 3)
      [.gpr 3] [] [.reg 7, .rip] :=
    (movR64R64Effect_footprint 0x3000939b 7 3).toInstrSpec (mov_r64_r64_effect_step 0x3000939b 0x48 0xdf (by decide) (by decide)) pre_rip
  have f18 : InstrSpec 0x3000939e [0xE8, 0xED, 0x7A, 0xFF, 0xFF] (PushPre 0x3000939e 5) (callEffect (fun _ => 0x30000e90) 0x300093a3)
      [.gpr 4] [] [.reg 4, .rip] :=
    (callEffect_footprint 0x3000939e 0x30000e90 0x300093a3).toInstrSpec (call_rel32_effect_step 0x3000939e 0xffff7aed (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 53), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009336) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.exec (n := 55) (ρ' := [(0, 53), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000933b) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 56) (RestInside.out (n := 56) f2 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 57) (ρ' := [(0, 56), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009343) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 58) (RestInside.exec (n := 58) (ρ' := [(0, 56), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009348) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f4 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 59), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009350) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.exec (n := 61) (ρ' := [(0, 59), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009355) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 62) (RestInside.out (n := 62) f6 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 63) (ρ' := [(0, 62), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000935d) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 64) (RestInside.exec (n := 64) (ρ' := [(0, 62), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009362) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f8 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 65), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000936a) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.exec (n := 67) (ρ' := [(0, 65), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000936f) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 68) (RestInside.out (n := 68) f10 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 69) (ρ' := [(0, 68), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009377) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 70) (RestInside.exec (n := 70) (ρ' := [(0, 68), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000937c) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f12 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 71), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009384) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.exec (n := 73) (ρ' := [(0, 71), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009389) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 74) (RestInside.out (n := 74) f14 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 75) (ρ' := [(0, 74), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009391) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 76) (RestInside.exec (n := 76) (ρ' := [(0, 74), (3, 3), (4, 4), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009396) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f16 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 74), (3, 3), (4, 4), (5, 5), (6, 77), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000939b) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f17 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 74), (3, 3), (4, 4), (5, 5), (6, 77), (7, 79), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000939e) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.out (n := 81) f18 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 82) (ρ' := [(0, 74), (3, 3), (4, 81), (5, 5), (6, 77), (7, 79), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30000e90) f18 (fun _ _ => rfl) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 83) (by decide) (by decide) rfl rfl

theorem block_l10932e [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l10932e :=
  Rest.liftedBlock (rest_l10932e code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l10932e x hx)

theorem rest_l1093a3_4 [Bindings] (code : CodeMap) :
    Rest (n := 204) code lifted (codeRange 0x300093a3 bytes_l1093a3) [(0, 195), (1, 199), (2, 184), (3, 202), (4, 4), (5, 5), (6, 177), (7, 123), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]
      6 0x300094ec bytes_l1093a3_4 b_l1093a3_4 := by
  have f80 : InstrSpec 0x300094ec [0x48, 0xC1, 0xC7, 0x20] (fun s => s.RIP = 0x300094ec) (rolR64Effect 0x300094ec 4 7 32)
      [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 7, .flags, .rip] :=
    (rolR64Effect_footprint 0x300094ec 4 7 32).toInstrSpec (rol_r64_imm8_effect_step 0x300094ec 0x48 0xc7 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f81 : InstrSpec 0x300094f0 [0x48, 0x33, 0xBC, 0xEC, 0x48, 0x02, 0x00, 0x00] (LoadPre 0x300094f0 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x248)) s (0x300094f0 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x300094f0 7 (.sib 4 (some 5) 3 (.d32 0x248)))
      [.gpr 7, .gpr 4, .gpr 5] [] [.reg 7, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x300094f0 7 (.sib 4 (some 5) 3 (.d32 0x248))).toInstrSpec (xor_r64_m64_effect_step 0x300094f0 0x48 (by decide) 7 (.sib 4 (some 5) 3 (.d32 0x248)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f82 : InstrSpec 0x300094f8 [0x48, 0x31, 0xFB] (fun s => s.RIP = 0x300094f8) (xorR64R64Effect 0x300094f8 3 7)
      [.gpr 3, .gpr 7] [] [.reg 3, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300094f8 3 7).toInstrSpec (xor_r64_r64_effect_step 0x300094f8 0x48 0xfb (by decide) (by decide)) pre_rip
  have f83 : InstrSpec 0x300094fb [0x48, 0x89, 0x5C, 0x24, 0x38] (StorePre 0x300094fb 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x300094fb + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x300094fb 3 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 3, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300094fb 3 (.sib 4 none 0 (.d8 0x38))).toInstrSpec (mov_m64_r64_effect_step 0x300094fb 0x48 (by decide) 3 (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f84 : InstrSpec 0x30009500 [0x48, 0x83, 0xC5, 0x20] (fun s => s.RIP = 0x30009500) (addR64Imm8Effect 0x30009500 5 0x20)
      [.gpr 5] [] [.reg 5, .flags, .rip] :=
    (addR64Imm8Effect_footprint 0x30009500 5 0x20).toInstrSpec (add_r64_imm8_effect_step 0x30009500 0x48 0xc5 0x20 (by decide) (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 204) (RestInside.out (n := 204) f80 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 205) (ρ' := [(0, 195), (1, 199), (2, 184), (3, 202), (4, 4), (5, 5), (6, 177), (7, 204), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300094f0) f80 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 206) (RestInside.out (n := 206) f81 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 207) (ρ' := [(0, 195), (1, 199), (2, 184), (3, 202), (4, 4), (5, 5), (6, 177), (7, 206), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300094f8) f81 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 208) (RestInside.out (n := 208) f82 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 209) (ρ' := [(0, 195), (1, 199), (2, 184), (3, 208), (4, 4), (5, 5), (6, 177), (7, 206), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300094fb) f82 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 210) (RestInside.exec (n := 210) (ρ' := [(0, 195), (1, 199), (2, 184), (3, 208), (4, 4), (5, 5), (6, 177), (7, 206), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009500) f83 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 211) (RestInside.out (n := 211) f84 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 212) (ρ' := [(0, 195), (1, 199), (2, 184), (3, 208), (4, 4), (5, 211), (6, 177), (7, 206), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009504) f84 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jmp (n := 213) (jmp_rel32_effect_step 0x30009504 0xfffffb07 (by decide)) (List.cons_ne_nil _ _) (by decide) rfl

theorem rest_l1093a3_3 [Bindings] (code : CodeMap) :
    Rest (n := 168) code lifted (codeRange 0x300093a3 bytes_l1093a3) [(0, 139), (1, 115), (2, 137), (3, 151), (4, 4), (5, 5), (6, 117), (7, 123), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]
      26 0x30009495 bytes_l1093a3_3 b_l1093a3_3 := by
  have f60 : InstrSpec 0x30009495 [0x4C, 0x89, 0x44, 0x24, 0x18] (StorePre 0x30009495 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x30009495 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30009495 8 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 8, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30009495 8 (.sib 4 none 0 (.d8 0x18))).toInstrSpec (mov_m64_r64_effect_step 0x30009495 0x4c (by decide) 0 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f61 : InstrSpec 0x3000949a [0x48, 0xC1, 0xC6, 0x20] (fun s => s.RIP = 0x3000949a) (rolR64Effect 0x3000949a 4 6 32)
      [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 6, .flags, .rip] :=
    (rolR64Effect_footprint 0x3000949a 4 6 32).toInstrSpec (rol_r64_imm8_effect_step 0x3000949a 0x48 0xc6 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f62 : InstrSpec 0x3000949e [0x48, 0x33, 0xB4, 0xEC, 0x30, 0x02, 0x00, 0x00] (LoadPre 0x3000949e (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x230)) s (0x3000949e + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x3000949e 6 (.sib 4 (some 5) 3 (.d32 0x230)))
      [.gpr 6, .gpr 4, .gpr 5] [] [.reg 6, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x3000949e 6 (.sib 4 (some 5) 3 (.d32 0x230))).toInstrSpec (xor_r64_m64_effect_step 0x3000949e 0x48 (by decide) 6 (.sib 4 (some 5) 3 (.d32 0x230)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f63 : InstrSpec 0x300094a6 [0x48, 0x31, 0xF2] (fun s => s.RIP = 0x300094a6) (xorR64R64Effect 0x300094a6 2 6)
      [.gpr 2, .gpr 6] [] [.reg 2, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300094a6 2 6).toInstrSpec (xor_r64_r64_effect_step 0x300094a6 0x48 0xf2 (by decide) (by decide)) pre_rip
  have f64 : InstrSpec 0x300094a9 [0x48, 0x89, 0xDE] (fun s => s.RIP = 0x300094a9) (movR64R64Effect 0x300094a9 6 3)
      [.gpr 3] [] [.reg 6, .rip] :=
    (movR64R64Effect_footprint 0x300094a9 6 3).toInstrSpec (mov_r64_r64_effect_step 0x300094a9 0x48 0xde (by decide) (by decide)) pre_rip
  have f65 : InstrSpec 0x300094ac [0x48, 0xC1, 0xC6, 0x30] (fun s => s.RIP = 0x300094ac) (rolR64Effect 0x300094ac 4 6 48)
      [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 6, .flags, .rip] :=
    (rolR64Effect_footprint 0x300094ac 4 6 48).toInstrSpec (rol_r64_imm8_effect_step 0x300094ac 0x48 0xc6 0x30 (by decide) (by decide) (by decide)) pre_rip
  have f66 : InstrSpec 0x300094b0 [0x48, 0x89, 0x54, 0x24, 0x20] (StorePre 0x300094b0 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x300094b0 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x300094b0 2 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300094b0 2 (.sib 4 none 0 (.d8 0x20))).toInstrSpec (mov_m64_r64_effect_step 0x300094b0 0x48 (by decide) 2 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f67 : InstrSpec 0x300094b5 [0x48, 0x89, 0xCA] (fun s => s.RIP = 0x300094b5) (movR64R64Effect 0x300094b5 2 1)
      [.gpr 1] [] [.reg 2, .rip] :=
    (movR64R64Effect_footprint 0x300094b5 2 1).toInstrSpec (mov_r64_r64_effect_step 0x300094b5 0x48 0xca (by decide) (by decide)) pre_rip
  have f68 : InstrSpec 0x300094b8 [0x48, 0xC1, 0xC2, 0x20] (fun s => s.RIP = 0x300094b8) (rolR64Effect 0x300094b8 4 2 32)
      [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    (rolR64Effect_footprint 0x300094b8 4 2 32).toInstrSpec (rol_r64_imm8_effect_step 0x300094b8 0x48 0xc2 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f69 : InstrSpec 0x300094bc [0x48, 0x33, 0x94, 0xEC, 0x38, 0x02, 0x00, 0x00] (LoadPre 0x300094bc (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x238)) s (0x300094bc + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x300094bc 2 (.sib 4 (some 5) 3 (.d32 0x238)))
      [.gpr 2, .gpr 4, .gpr 5] [] [.reg 2, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x300094bc 2 (.sib 4 (some 5) 3 (.d32 0x238))).toInstrSpec (xor_r64_m64_effect_step 0x300094bc 0x48 (by decide) 2 (.sib 4 (some 5) 3 (.d32 0x238)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f70 : InstrSpec 0x300094c4 [0x48, 0x31, 0xD0] (fun s => s.RIP = 0x300094c4) (xorR64R64Effect 0x300094c4 0 2)
      [.gpr 0, .gpr 2] [] [.reg 0, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300094c4 0 2).toInstrSpec (xor_r64_r64_effect_step 0x300094c4 0x48 0xd0 (by decide) (by decide)) pre_rip
  have f71 : InstrSpec 0x300094c7 [0x48, 0x31, 0xF3] (fun s => s.RIP = 0x300094c7) (xorR64R64Effect 0x300094c7 3 6)
      [.gpr 3, .gpr 6] [] [.reg 3, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300094c7 3 6).toInstrSpec (xor_r64_r64_effect_step 0x300094c7 0x48 0xf3 (by decide) (by decide)) pre_rip
  have f72 : InstrSpec 0x300094ca [0x48, 0x89, 0x44, 0x24, 0x28] (StorePre 0x300094ca 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x300094ca + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x300094ca 0 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300094ca 0 (.sib 4 none 0 (.d8 0x28))).toInstrSpec (mov_m64_r64_effect_step 0x300094ca 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f73 : InstrSpec 0x300094cf [0x48, 0x89, 0xD8] (fun s => s.RIP = 0x300094cf) (movR64R64Effect 0x300094cf 0 3)
      [.gpr 3] [] [.reg 0, .rip] :=
    (movR64R64Effect_footprint 0x300094cf 0 3).toInstrSpec (mov_r64_r64_effect_step 0x300094cf 0x48 0xd8 (by decide) (by decide)) pre_rip
  have f74 : InstrSpec 0x300094d2 [0x48, 0xC1, 0xC0, 0x20] (fun s => s.RIP = 0x300094d2) (rolR64Effect 0x300094d2 4 0 32)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    (rolR64Effect_footprint 0x300094d2 4 0 32).toInstrSpec (rol_r64_imm8_effect_step 0x300094d2 0x48 0xc0 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f75 : InstrSpec 0x300094d6 [0x48, 0x33, 0x84, 0xEC, 0x40, 0x02, 0x00, 0x00] (LoadPre 0x300094d6 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x240)) s (0x300094d6 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x300094d6 0 (.sib 4 (some 5) 3 (.d32 0x240)))
      [.gpr 0, .gpr 4, .gpr 5] [] [.reg 0, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x300094d6 0 (.sib 4 (some 5) 3 (.d32 0x240))).toInstrSpec (xor_r64_m64_effect_step 0x300094d6 0x48 (by decide) 0 (.sib 4 (some 5) 3 (.d32 0x240)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f76 : InstrSpec 0x300094de [0x48, 0x31, 0xF1] (fun s => s.RIP = 0x300094de) (xorR64R64Effect 0x300094de 1 6)
      [.gpr 1, .gpr 6] [] [.reg 1, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300094de 1 6).toInstrSpec (xor_r64_r64_effect_step 0x300094de 0x48 0xf1 (by decide) (by decide)) pre_rip
  have f77 : InstrSpec 0x300094e1 [0x48, 0x31, 0xC1] (fun s => s.RIP = 0x300094e1) (xorR64R64Effect 0x300094e1 1 0)
      [.gpr 1, .gpr 0] [] [.reg 1, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300094e1 1 0).toInstrSpec (xor_r64_r64_effect_step 0x300094e1 0x48 0xc1 (by decide) (by decide)) pre_rip
  have f78 : InstrSpec 0x300094e4 [0x48, 0x89, 0x4C, 0x24, 0x30] (StorePre 0x300094e4 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x300094e4 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x300094e4 1 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300094e4 1 (.sib 4 none 0 (.d8 0x30))).toInstrSpec (mov_m64_r64_effect_step 0x300094e4 0x48 (by decide) 1 (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f79 : InstrSpec 0x300094e9 [0x4C, 0x31, 0xDB] (fun s => s.RIP = 0x300094e9) (xorR64R64Effect 0x300094e9 3 11)
      [.gpr 3, .gpr 11] [] [.reg 3, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x300094e9 3 11).toInstrSpec (xor_r64_r64_effect_step 0x300094e9 0x4c 0xdb (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 168) (RestInside.exec (n := 168) (ρ' := [(0, 139), (1, 115), (2, 137), (3, 151), (4, 4), (5, 5), (6, 117), (7, 123), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000949a) f60 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 169) (RestInside.out (n := 169) f61 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 170) (ρ' := [(0, 139), (1, 115), (2, 137), (3, 151), (4, 4), (5, 5), (6, 169), (7, 123), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000949e) f61 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 171) (RestInside.out (n := 171) f62 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 172) (ρ' := [(0, 139), (1, 115), (2, 137), (3, 151), (4, 4), (5, 5), (6, 171), (7, 123), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300094a6) f62 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 173) (RestInside.out (n := 173) f63 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 174) (ρ' := [(0, 139), (1, 115), (2, 173), (3, 151), (4, 4), (5, 5), (6, 171), (7, 123), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300094a9) f63 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 175) (RestInside.out (n := 175) f64 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 176) (ρ' := [(0, 139), (1, 115), (2, 173), (3, 151), (4, 4), (5, 5), (6, 175), (7, 123), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300094ac) f64 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 177) (RestInside.out (n := 177) f65 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 178) (ρ' := [(0, 139), (1, 115), (2, 173), (3, 151), (4, 4), (5, 5), (6, 177), (7, 123), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300094b0) f65 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 179) (RestInside.exec (n := 179) (ρ' := [(0, 139), (1, 115), (2, 173), (3, 151), (4, 4), (5, 5), (6, 177), (7, 123), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300094b5) f66 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 180) (RestInside.out (n := 180) f67 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 181) (ρ' := [(0, 139), (1, 115), (2, 180), (3, 151), (4, 4), (5, 5), (6, 177), (7, 123), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300094b8) f67 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 182) (RestInside.out (n := 182) f68 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 183) (ρ' := [(0, 139), (1, 115), (2, 182), (3, 151), (4, 4), (5, 5), (6, 177), (7, 123), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300094bc) f68 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 184) (RestInside.out (n := 184) f69 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 185) (ρ' := [(0, 139), (1, 115), (2, 184), (3, 151), (4, 4), (5, 5), (6, 177), (7, 123), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300094c4) f69 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 186) (RestInside.out (n := 186) f70 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 187) (ρ' := [(0, 186), (1, 115), (2, 184), (3, 151), (4, 4), (5, 5), (6, 177), (7, 123), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300094c7) f70 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 188) (RestInside.out (n := 188) f71 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 189) (ρ' := [(0, 186), (1, 115), (2, 184), (3, 188), (4, 4), (5, 5), (6, 177), (7, 123), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300094ca) f71 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 190) (RestInside.exec (n := 190) (ρ' := [(0, 186), (1, 115), (2, 184), (3, 188), (4, 4), (5, 5), (6, 177), (7, 123), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300094cf) f72 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 191) (RestInside.out (n := 191) f73 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 192) (ρ' := [(0, 191), (1, 115), (2, 184), (3, 188), (4, 4), (5, 5), (6, 177), (7, 123), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300094d2) f73 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 193) (RestInside.out (n := 193) f74 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 194) (ρ' := [(0, 193), (1, 115), (2, 184), (3, 188), (4, 4), (5, 5), (6, 177), (7, 123), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300094d6) f74 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 195) (RestInside.out (n := 195) f75 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 196) (ρ' := [(0, 195), (1, 115), (2, 184), (3, 188), (4, 4), (5, 5), (6, 177), (7, 123), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300094de) f75 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 197) (RestInside.out (n := 197) f76 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 198) (ρ' := [(0, 195), (1, 197), (2, 184), (3, 188), (4, 4), (5, 5), (6, 177), (7, 123), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300094e1) f76 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 199) (RestInside.out (n := 199) f77 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 200) (ρ' := [(0, 195), (1, 199), (2, 184), (3, 188), (4, 4), (5, 5), (6, 177), (7, 123), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300094e4) f77 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 201) (RestInside.exec (n := 201) (ρ' := [(0, 195), (1, 199), (2, 184), (3, 188), (4, 4), (5, 5), (6, 177), (7, 123), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300094e9) f78 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 202) (RestInside.out (n := 202) f79 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 203) (ρ' := [(0, 195), (1, 199), (2, 184), (3, 202), (4, 4), (5, 5), (6, 177), (7, 123), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300094ec) f79 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l1093a3_4 code

theorem rest_l1093a3_2 [Bindings] (code : CodeMap) :
    Rest (n := 131) code lifted (codeRange 0x300093a3 bytes_l1093a3) [(0, 119), (1, 115), (2, 109), (3, 127), (4, 4), (5, 5), (6, 117), (7, 123), (8, 97), (9, 105), (10, 61), (11, 121), (12, 125), (13, 107), (14, 129), (15, 113), (22, 22), (39, 39), (50, 50), (51, 51)]
      46 0x3000943a bytes_l1093a3_2 b_l1093a3_2 := by
  have f40 : InstrSpec 0x3000943a [0x49, 0xC1, 0xC6, 0x20] (fun s => s.RIP = 0x3000943a) (rolR64Effect 0x3000943a 4 14 32)
      [.gpr 14, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 14, .flags, .rip] :=
    (rolR64Effect_footprint 0x3000943a 4 14 32).toInstrSpec (rol_r64_imm8_effect_step 0x3000943a 0x49 0xc6 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f41 : InstrSpec 0x3000943e [0x49, 0x31, 0xDA] (fun s => s.RIP = 0x3000943e) (xorR64R64Effect 0x3000943e 10 3)
      [.gpr 10, .gpr 3] [] [.reg 10, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x3000943e 10 3).toInstrSpec (xor_r64_r64_effect_step 0x3000943e 0x49 0xda (by decide) (by decide)) pre_rip
  have f42 : InstrSpec 0x30009441 [0x49, 0x31, 0xD9] (fun s => s.RIP = 0x30009441) (xorR64R64Effect 0x30009441 9 3)
      [.gpr 9, .gpr 3] [] [.reg 9, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30009441 9 3).toInstrSpec (xor_r64_r64_effect_step 0x30009441 0x49 0xd9 (by decide) (by decide)) pre_rip
  have f43 : InstrSpec 0x30009444 [0x48, 0x31, 0xDA] (fun s => s.RIP = 0x30009444) (xorR64R64Effect 0x30009444 2 3)
      [.gpr 2, .gpr 3] [] [.reg 2, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30009444 2 3).toInstrSpec (xor_r64_r64_effect_step 0x30009444 0x48 0xda (by decide) (by decide)) pre_rip
  have f44 : InstrSpec 0x30009447 [0x48, 0x31, 0xD8] (fun s => s.RIP = 0x30009447) (xorR64R64Effect 0x30009447 0 3)
      [.gpr 0, .gpr 3] [] [.reg 0, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30009447 0 3).toInstrSpec (xor_r64_r64_effect_step 0x30009447 0x48 0xd8 (by decide) (by decide)) pre_rip
  have f45 : InstrSpec 0x3000944a [0x48, 0xC1, 0xC3, 0x20] (fun s => s.RIP = 0x3000944a) (rolR64Effect 0x3000944a 4 3 32)
      [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 3, .flags, .rip] :=
    (rolR64Effect_footprint 0x3000944a 4 3 32).toInstrSpec (rol_r64_imm8_effect_step 0x3000944a 0x48 0xc3 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f46 : InstrSpec 0x3000944e [0x49, 0x31, 0xFF] (fun s => s.RIP = 0x3000944e) (xorR64R64Effect 0x3000944e 15 7)
      [.gpr 15, .gpr 7] [] [.reg 15, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x3000944e 15 7).toInstrSpec (xor_r64_r64_effect_step 0x3000944e 0x49 0xff (by decide) (by decide)) pre_rip
  have f47 : InstrSpec 0x30009451 [0x49, 0x31, 0xDF] (fun s => s.RIP = 0x30009451) (xorR64R64Effect 0x30009451 15 3)
      [.gpr 15, .gpr 3] [] [.reg 15, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30009451 15 3).toInstrSpec (xor_r64_r64_effect_step 0x30009451 0x49 0xdf (by decide) (by decide)) pre_rip
  have f48 : InstrSpec 0x30009454 [0x4C, 0x33, 0xA4, 0xEC, 0x18, 0x02, 0x00, 0x00] (LoadPre 0x30009454 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x218)) s (0x30009454 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30009454 12 (.sib 4 (some 5) 3 (.d32 0x218)))
      [.gpr 12, .gpr 4, .gpr 5] [] [.reg 12, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30009454 12 (.sib 4 (some 5) 3 (.d32 0x218))).toInstrSpec (xor_r64_m64_effect_step 0x30009454 0x4c (by decide) 4 (.sib 4 (some 5) 3 (.d32 0x218)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f49 : InstrSpec 0x3000945c [0x4D, 0x31, 0xE2] (fun s => s.RIP = 0x3000945c) (xorR64R64Effect 0x3000945c 10 12)
      [.gpr 10, .gpr 12] [] [.reg 10, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x3000945c 10 12).toInstrSpec (xor_r64_r64_effect_step 0x3000945c 0x4d 0xe2 (by decide) (by decide)) pre_rip
  have f50 : InstrSpec 0x3000945f [0x48, 0x8B, 0x5C, 0x24, 0x30] (LoadPre 0x3000945f (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x3000945f + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x3000945f 3 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (movR64M64Effect_footprint 0x3000945f 3 (.sib 4 none 0 (.d8 0x30))).toInstrSpec (mov_r64_m64_effect_step 0x3000945f 0x48 (by decide) 3 (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f51 : InstrSpec 0x30009464 [0x4C, 0x89, 0x7C, 0x24, 0x40] (StorePre 0x30009464 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x30009464 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30009464 15 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 15, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30009464 15 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (mov_m64_r64_effect_step 0x30009464 0x4c (by decide) 7 (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f52 : InstrSpec 0x30009469 [0x4C, 0x33, 0xB4, 0xEC, 0x20, 0x02, 0x00, 0x00] (LoadPre 0x30009469 (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x220)) s (0x30009469 + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x30009469 14 (.sib 4 (some 5) 3 (.d32 0x220)))
      [.gpr 14, .gpr 4, .gpr 5] [] [.reg 14, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x30009469 14 (.sib 4 (some 5) 3 (.d32 0x220))).toInstrSpec (xor_r64_m64_effect_step 0x30009469 0x4c (by decide) 6 (.sib 4 (some 5) 3 (.d32 0x220)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f53 : InstrSpec 0x30009471 [0x4C, 0x89, 0x54, 0x24, 0x08] (StorePre 0x30009471 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x30009471 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30009471 10 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 10, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30009471 10 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (mov_m64_r64_effect_step 0x30009471 0x4c (by decide) 2 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f54 : InstrSpec 0x30009476 [0x4D, 0x31, 0xF1] (fun s => s.RIP = 0x30009476) (xorR64R64Effect 0x30009476 9 14)
      [.gpr 9, .gpr 14] [] [.reg 9, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30009476 9 14).toInstrSpec (xor_r64_r64_effect_step 0x30009476 0x4d 0xf1 (by decide) (by decide)) pre_rip
  have f55 : InstrSpec 0x30009479 [0x4C, 0x89, 0x4C, 0x24, 0x10] (StorePre 0x30009479 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x30009479 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30009479 9 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 9, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30009479 9 (.sib 4 none 0 (.d8 0x10))).toInstrSpec (mov_m64_r64_effect_step 0x30009479 0x4c (by decide) 1 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f56 : InstrSpec 0x3000947e [0x4C, 0x33, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00] (LoadPre 0x3000947e (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x3000947e + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x3000947e 8 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 8, .gpr 4] [] [.reg 8, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x3000947e 8 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (xor_r64_m64_effect_step 0x3000947e 0x4c (by decide) 0 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f57 : InstrSpec 0x30009486 [0x49, 0xC1, 0xC5, 0x20] (fun s => s.RIP = 0x30009486) (rolR64Effect 0x30009486 4 13 32)
      [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 13, .flags, .rip] :=
    (rolR64Effect_footprint 0x30009486 4 13 32).toInstrSpec (rol_r64_imm8_effect_step 0x30009486 0x49 0xc5 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f58 : InstrSpec 0x3000948a [0x4C, 0x33, 0xAC, 0xEC, 0x28, 0x02, 0x00, 0x00] (LoadPre 0x3000948a (fun s => AddrMode.addr (.sib 4 (some 5) 3 (.d32 0x228)) s (0x3000948a + BitVec.ofNat 64 8)) 8) (xorR64M64Effect 0x3000948a 13 (.sib 4 (some 5) 3 (.d32 0x228)))
      [.gpr 13, .gpr 4, .gpr 5] [] [.reg 13, .flags, .rip] :=
    (xorR64M64Effect_footprint 0x3000948a 13 (.sib 4 (some 5) 3 (.d32 0x228))).toInstrSpec (xor_r64_m64_effect_step 0x3000948a 0x4c (by decide) 5 (.sib 4 (some 5) 3 (.d32 0x228)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f59 : InstrSpec 0x30009492 [0x4D, 0x31, 0xE8] (fun s => s.RIP = 0x30009492) (xorR64R64Effect 0x30009492 8 13)
      [.gpr 8, .gpr 13] [] [.reg 8, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30009492 8 13).toInstrSpec (xor_r64_r64_effect_step 0x30009492 0x4d 0xe8 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 131) (RestInside.out (n := 131) f40 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 132) (ρ' := [(0, 119), (1, 115), (2, 109), (3, 127), (4, 4), (5, 5), (6, 117), (7, 123), (8, 97), (9, 105), (10, 61), (11, 121), (12, 125), (13, 107), (14, 131), (15, 113), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000943e) f40 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 133) (RestInside.out (n := 133) f41 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 134) (ρ' := [(0, 119), (1, 115), (2, 109), (3, 127), (4, 4), (5, 5), (6, 117), (7, 123), (8, 97), (9, 105), (10, 133), (11, 121), (12, 125), (13, 107), (14, 131), (15, 113), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009441) f41 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 135) (RestInside.out (n := 135) f42 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 136) (ρ' := [(0, 119), (1, 115), (2, 109), (3, 127), (4, 4), (5, 5), (6, 117), (7, 123), (8, 97), (9, 135), (10, 133), (11, 121), (12, 125), (13, 107), (14, 131), (15, 113), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009444) f42 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 137) (RestInside.out (n := 137) f43 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 138) (ρ' := [(0, 119), (1, 115), (2, 137), (3, 127), (4, 4), (5, 5), (6, 117), (7, 123), (8, 97), (9, 135), (10, 133), (11, 121), (12, 125), (13, 107), (14, 131), (15, 113), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009447) f43 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 139) (RestInside.out (n := 139) f44 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 140) (ρ' := [(0, 139), (1, 115), (2, 137), (3, 127), (4, 4), (5, 5), (6, 117), (7, 123), (8, 97), (9, 135), (10, 133), (11, 121), (12, 125), (13, 107), (14, 131), (15, 113), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000944a) f44 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 141) (RestInside.out (n := 141) f45 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 142) (ρ' := [(0, 139), (1, 115), (2, 137), (3, 141), (4, 4), (5, 5), (6, 117), (7, 123), (8, 97), (9, 135), (10, 133), (11, 121), (12, 125), (13, 107), (14, 131), (15, 113), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000944e) f45 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 143) (RestInside.out (n := 143) f46 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 144) (ρ' := [(0, 139), (1, 115), (2, 137), (3, 141), (4, 4), (5, 5), (6, 117), (7, 123), (8, 97), (9, 135), (10, 133), (11, 121), (12, 125), (13, 107), (14, 131), (15, 143), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009451) f46 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 145) (RestInside.out (n := 145) f47 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 146) (ρ' := [(0, 139), (1, 115), (2, 137), (3, 141), (4, 4), (5, 5), (6, 117), (7, 123), (8, 97), (9, 135), (10, 133), (11, 121), (12, 125), (13, 107), (14, 131), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009454) f47 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 147) (RestInside.out (n := 147) f48 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 148) (ρ' := [(0, 139), (1, 115), (2, 137), (3, 141), (4, 4), (5, 5), (6, 117), (7, 123), (8, 97), (9, 135), (10, 133), (11, 121), (12, 147), (13, 107), (14, 131), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000945c) f48 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 149) (RestInside.out (n := 149) f49 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 150) (ρ' := [(0, 139), (1, 115), (2, 137), (3, 141), (4, 4), (5, 5), (6, 117), (7, 123), (8, 97), (9, 135), (10, 149), (11, 121), (12, 147), (13, 107), (14, 131), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000945f) f49 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 151) (RestInside.out (n := 151) f50 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 152) (ρ' := [(0, 139), (1, 115), (2, 137), (3, 151), (4, 4), (5, 5), (6, 117), (7, 123), (8, 97), (9, 135), (10, 149), (11, 121), (12, 147), (13, 107), (14, 131), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009464) f50 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 153) (RestInside.exec (n := 153) (ρ' := [(0, 139), (1, 115), (2, 137), (3, 151), (4, 4), (5, 5), (6, 117), (7, 123), (8, 97), (9, 135), (10, 149), (11, 121), (12, 147), (13, 107), (14, 131), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009469) f51 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 154) (RestInside.out (n := 154) f52 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 155) (ρ' := [(0, 139), (1, 115), (2, 137), (3, 151), (4, 4), (5, 5), (6, 117), (7, 123), (8, 97), (9, 135), (10, 149), (11, 121), (12, 147), (13, 107), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009471) f52 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 156) (RestInside.exec (n := 156) (ρ' := [(0, 139), (1, 115), (2, 137), (3, 151), (4, 4), (5, 5), (6, 117), (7, 123), (8, 97), (9, 135), (10, 149), (11, 121), (12, 147), (13, 107), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009476) f53 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 157) (RestInside.out (n := 157) f54 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 158) (ρ' := [(0, 139), (1, 115), (2, 137), (3, 151), (4, 4), (5, 5), (6, 117), (7, 123), (8, 97), (9, 157), (10, 149), (11, 121), (12, 147), (13, 107), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009479) f54 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 159) (RestInside.exec (n := 159) (ρ' := [(0, 139), (1, 115), (2, 137), (3, 151), (4, 4), (5, 5), (6, 117), (7, 123), (8, 97), (9, 157), (10, 149), (11, 121), (12, 147), (13, 107), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000947e) f55 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 160) (RestInside.out (n := 160) f56 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 161) (ρ' := [(0, 139), (1, 115), (2, 137), (3, 151), (4, 4), (5, 5), (6, 117), (7, 123), (8, 160), (9, 157), (10, 149), (11, 121), (12, 147), (13, 107), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009486) f56 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 162) (RestInside.out (n := 162) f57 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 163) (ρ' := [(0, 139), (1, 115), (2, 137), (3, 151), (4, 4), (5, 5), (6, 117), (7, 123), (8, 160), (9, 157), (10, 149), (11, 121), (12, 147), (13, 162), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000948a) f57 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 164) (RestInside.out (n := 164) f58 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 165) (ρ' := [(0, 139), (1, 115), (2, 137), (3, 151), (4, 4), (5, 5), (6, 117), (7, 123), (8, 160), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009492) f58 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 166) (RestInside.out (n := 166) f59 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 167) (ρ' := [(0, 139), (1, 115), (2, 137), (3, 151), (4, 4), (5, 5), (6, 117), (7, 123), (8, 166), (9, 157), (10, 149), (11, 121), (12, 147), (13, 164), (14, 154), (15, 145), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009495) f59 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l1093a3_3 code

theorem rest_l1093a3_1 [Bindings] (code : CodeMap) :
    Rest (n := 92) code lifted (codeRange 0x300093a3 bytes_l1093a3) [(0, 63), (1, 69), (2, 57), (3, 84), (4, 4), (5, 5), (6, 90), (7, 78), (8, 55), (9, 53), (10, 61), (11, 75), (13, 67), (14, 88), (15, 82), (22, 22), (39, 39), (50, 50), (51, 51)]
      66 0x300093f7 bytes_l1093a3_1 b_l1093a3_1 := by
  have f20 : InstrSpec 0x300093f7 [0x48, 0xC1, 0xC6, 0x30] (fun s => s.RIP = 0x300093f7) (rolR64Effect 0x300093f7 4 6 48)
      [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 6, .flags, .rip] :=
    (rolR64Effect_footprint 0x300093f7 4 6 48).toInstrSpec (rol_r64_imm8_effect_step 0x300093f7 0x48 0xc6 0x30 (by decide) (by decide) (by decide)) pre_rip
  have f21 : InstrSpec 0x300093fb [0x48, 0x89, 0x74, 0x24, 0x78] (StorePre 0x300093fb 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x300093fb + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x300093fb 6 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300093fb 6 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (mov_m64_r64_effect_step 0x300093fb 0x48 (by decide) 6 (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f22 : InstrSpec 0x30009400 [0x4D, 0x31, 0xD1] (fun s => s.RIP = 0x30009400) (xorR64R64Effect 0x30009400 9 10)
      [.gpr 9, .gpr 10] [] [.reg 9, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30009400 9 10).toInstrSpec (xor_r64_r64_effect_step 0x30009400 0x4d 0xd1 (by decide) (by decide)) pre_rip
  have f23 : InstrSpec 0x30009403 [0x4D, 0x31, 0xE8] (fun s => s.RIP = 0x30009403) (xorR64R64Effect 0x30009403 8 13)
      [.gpr 8, .gpr 13] [] [.reg 8, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30009403 8 13).toInstrSpec (xor_r64_r64_effect_step 0x30009403 0x4d 0xe8 (by decide) (by decide)) pre_rip
  have f24 : InstrSpec 0x30009406 [0x4C, 0x31, 0xDA] (fun s => s.RIP = 0x30009406) (xorR64R64Effect 0x30009406 2 11)
      [.gpr 2, .gpr 11] [] [.reg 2, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30009406 2 11).toInstrSpec (xor_r64_r64_effect_step 0x30009406 0x4c 0xda (by decide) (by decide)) pre_rip
  have f25 : InstrSpec 0x30009409 [0x4C, 0x31, 0xF8] (fun s => s.RIP = 0x30009409) (xorR64R64Effect 0x30009409 0 15)
      [.gpr 0, .gpr 15] [] [.reg 0, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30009409 0 15).toInstrSpec (xor_r64_r64_effect_step 0x30009409 0x4c 0xf8 (by decide) (by decide)) pre_rip
  have f26 : InstrSpec 0x3000940c [0x4D, 0x89, 0xCC] (fun s => s.RIP = 0x3000940c) (movR64R64Effect 0x3000940c 12 9)
      [.gpr 9] [] [.reg 12, .rip] :=
    (movR64R64Effect_footprint 0x3000940c 12 9).toInstrSpec (mov_r64_r64_effect_step 0x3000940c 0x4d 0xcc (by decide) (by decide)) pre_rip
  have f27 : InstrSpec 0x3000940f [0x4D, 0x31, 0xE9] (fun s => s.RIP = 0x3000940f) (xorR64R64Effect 0x3000940f 9 13)
      [.gpr 9, .gpr 13] [] [.reg 9, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x3000940f 9 13).toInstrSpec (xor_r64_r64_effect_step 0x3000940f 0x4d 0xe9 (by decide) (by decide)) pre_rip
  have f28 : InstrSpec 0x30009412 [0x49, 0x89, 0xD5] (fun s => s.RIP = 0x30009412) (movR64R64Effect 0x30009412 13 2)
      [.gpr 2] [] [.reg 13, .rip] :=
    (movR64R64Effect_footprint 0x30009412 13 2).toInstrSpec (mov_r64_r64_effect_step 0x30009412 0x49 0xd5 (by decide) (by decide)) pre_rip
  have f29 : InstrSpec 0x30009415 [0x4C, 0x31, 0xFA] (fun s => s.RIP = 0x30009415) (xorR64R64Effect 0x30009415 2 15)
      [.gpr 2, .gpr 15] [] [.reg 2, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30009415 2 15).toInstrSpec (xor_r64_r64_effect_step 0x30009415 0x4c 0xfa (by decide) (by decide)) pre_rip
  have f30 : InstrSpec 0x30009418 [0x49, 0x89, 0xDF] (fun s => s.RIP = 0x30009418) (movR64R64Effect 0x30009418 15 3)
      [.gpr 3] [] [.reg 15, .rip] :=
    (movR64R64Effect_footprint 0x30009418 15 3).toInstrSpec (mov_r64_r64_effect_step 0x30009418 0x49 0xdf (by decide) (by decide)) pre_rip
  have f31 : InstrSpec 0x3000941b [0x49, 0xC1, 0xC7, 0x30] (fun s => s.RIP = 0x3000941b) (rolR64Effect 0x3000941b 4 15 48)
      [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 15, .flags, .rip] :=
    (rolR64Effect_footprint 0x3000941b 4 15 48).toInstrSpec (rol_r64_imm8_effect_step 0x3000941b 0x49 0xc7 0x30 (by decide) (by decide) (by decide)) pre_rip
  have f32 : InstrSpec 0x3000941f [0x4C, 0x31, 0xF1] (fun s => s.RIP = 0x3000941f) (xorR64R64Effect 0x3000941f 1 14)
      [.gpr 1, .gpr 14] [] [.reg 1, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x3000941f 1 14).toInstrSpec (xor_r64_r64_effect_step 0x3000941f 0x4c 0xf1 (by decide) (by decide)) pre_rip
  have f33 : InstrSpec 0x30009422 [0x48, 0x89, 0xC6] (fun s => s.RIP = 0x30009422) (movR64R64Effect 0x30009422 6 0)
      [.gpr 0] [] [.reg 6, .rip] :=
    (movR64R64Effect_footprint 0x30009422 6 0).toInstrSpec (mov_r64_r64_effect_step 0x30009422 0x48 0xc6 (by decide) (by decide)) pre_rip
  have f34 : InstrSpec 0x30009425 [0x4C, 0x31, 0xF0] (fun s => s.RIP = 0x30009425) (xorR64R64Effect 0x30009425 0 14)
      [.gpr 0, .gpr 14] [] [.reg 0, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30009425 0 14).toInstrSpec (xor_r64_r64_effect_step 0x30009425 0x4c 0xf0 (by decide) (by decide)) pre_rip
  have f35 : InstrSpec 0x30009428 [0x4C, 0x8B, 0x5C, 0x24, 0x78] (LoadPre 0x30009428 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x30009428 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x30009428 11 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 4] [] [.reg 11, .rip] :=
    (movR64M64Effect_footprint 0x30009428 11 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (mov_r64_m64_effect_step 0x30009428 0x4c (by decide) 3 (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f36 : InstrSpec 0x3000942d [0x4C, 0x31, 0xDF] (fun s => s.RIP = 0x3000942d) (xorR64R64Effect 0x3000942d 7 11)
      [.gpr 7, .gpr 11] [] [.reg 7, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x3000942d 7 11).toInstrSpec (xor_r64_r64_effect_step 0x3000942d 0x4c 0xdf (by decide) (by decide)) pre_rip
  have f37 : InstrSpec 0x30009430 [0x49, 0xC1, 0xC4, 0x20] (fun s => s.RIP = 0x30009430) (rolR64Effect 0x30009430 4 12 32)
      [.gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 12, .flags, .rip] :=
    (rolR64Effect_footprint 0x30009430 4 12 32).toInstrSpec (rol_r64_imm8_effect_step 0x30009430 0x49 0xc4 0x20 (by decide) (by decide) (by decide)) pre_rip
  have f38 : InstrSpec 0x30009434 [0x4C, 0x31, 0xFB] (fun s => s.RIP = 0x30009434) (xorR64R64Effect 0x30009434 3 15)
      [.gpr 3, .gpr 15] [] [.reg 3, .flags, .rip] :=
    (xorR64R64Effect_footprint 0x30009434 3 15).toInstrSpec (xor_r64_r64_effect_step 0x30009434 0x4c 0xfb (by decide) (by decide)) pre_rip
  have f39 : InstrSpec 0x30009437 [0x4D, 0x89, 0xC6] (fun s => s.RIP = 0x30009437) (movR64R64Effect 0x30009437 14 8)
      [.gpr 8] [] [.reg 14, .rip] :=
    (movR64R64Effect_footprint 0x30009437 14 8).toInstrSpec (mov_r64_r64_effect_step 0x30009437 0x4d 0xc6 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 92) (RestInside.out (n := 92) f20 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 93) (ρ' := [(0, 63), (1, 69), (2, 57), (3, 84), (4, 4), (5, 5), (6, 92), (7, 78), (8, 55), (9, 53), (10, 61), (11, 75), (13, 67), (14, 88), (15, 82), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300093fb) f20 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 94) (RestInside.exec (n := 94) (ρ' := [(0, 63), (1, 69), (2, 57), (3, 84), (4, 4), (5, 5), (6, 92), (7, 78), (8, 55), (9, 53), (10, 61), (11, 75), (13, 67), (14, 88), (15, 82), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009400) f21 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 95) (RestInside.out (n := 95) f22 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 96) (ρ' := [(0, 63), (1, 69), (2, 57), (3, 84), (4, 4), (5, 5), (6, 92), (7, 78), (8, 55), (9, 95), (10, 61), (11, 75), (13, 67), (14, 88), (15, 82), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009403) f22 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 97) (RestInside.out (n := 97) f23 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 98) (ρ' := [(0, 63), (1, 69), (2, 57), (3, 84), (4, 4), (5, 5), (6, 92), (7, 78), (8, 97), (9, 95), (10, 61), (11, 75), (13, 67), (14, 88), (15, 82), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009406) f23 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 99) (RestInside.out (n := 99) f24 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 100) (ρ' := [(0, 63), (1, 69), (2, 99), (3, 84), (4, 4), (5, 5), (6, 92), (7, 78), (8, 97), (9, 95), (10, 61), (11, 75), (13, 67), (14, 88), (15, 82), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009409) f24 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 101) (RestInside.out (n := 101) f25 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 102) (ρ' := [(0, 101), (1, 69), (2, 99), (3, 84), (4, 4), (5, 5), (6, 92), (7, 78), (8, 97), (9, 95), (10, 61), (11, 75), (13, 67), (14, 88), (15, 82), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000940c) f25 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 103) (RestInside.out (n := 103) f26 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 104) (ρ' := [(0, 101), (1, 69), (2, 99), (3, 84), (4, 4), (5, 5), (6, 92), (7, 78), (8, 97), (9, 95), (10, 61), (11, 75), (12, 103), (13, 67), (14, 88), (15, 82), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000940f) f26 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 105) (RestInside.out (n := 105) f27 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 106) (ρ' := [(0, 101), (1, 69), (2, 99), (3, 84), (4, 4), (5, 5), (6, 92), (7, 78), (8, 97), (9, 105), (10, 61), (11, 75), (12, 103), (13, 67), (14, 88), (15, 82), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009412) f27 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 107) (RestInside.out (n := 107) f28 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 108) (ρ' := [(0, 101), (1, 69), (2, 99), (3, 84), (4, 4), (5, 5), (6, 92), (7, 78), (8, 97), (9, 105), (10, 61), (11, 75), (12, 103), (13, 107), (14, 88), (15, 82), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009415) f28 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 109) (RestInside.out (n := 109) f29 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 110) (ρ' := [(0, 101), (1, 69), (2, 109), (3, 84), (4, 4), (5, 5), (6, 92), (7, 78), (8, 97), (9, 105), (10, 61), (11, 75), (12, 103), (13, 107), (14, 88), (15, 82), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009418) f29 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 111) (RestInside.out (n := 111) f30 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 112) (ρ' := [(0, 101), (1, 69), (2, 109), (3, 84), (4, 4), (5, 5), (6, 92), (7, 78), (8, 97), (9, 105), (10, 61), (11, 75), (12, 103), (13, 107), (14, 88), (15, 111), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000941b) f30 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 113) (RestInside.out (n := 113) f31 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 114) (ρ' := [(0, 101), (1, 69), (2, 109), (3, 84), (4, 4), (5, 5), (6, 92), (7, 78), (8, 97), (9, 105), (10, 61), (11, 75), (12, 103), (13, 107), (14, 88), (15, 113), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000941f) f31 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 115) (RestInside.out (n := 115) f32 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 116) (ρ' := [(0, 101), (1, 115), (2, 109), (3, 84), (4, 4), (5, 5), (6, 92), (7, 78), (8, 97), (9, 105), (10, 61), (11, 75), (12, 103), (13, 107), (14, 88), (15, 113), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009422) f32 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 117) (RestInside.out (n := 117) f33 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 118) (ρ' := [(0, 101), (1, 115), (2, 109), (3, 84), (4, 4), (5, 5), (6, 117), (7, 78), (8, 97), (9, 105), (10, 61), (11, 75), (12, 103), (13, 107), (14, 88), (15, 113), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009425) f33 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 119) (RestInside.out (n := 119) f34 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 120) (ρ' := [(0, 119), (1, 115), (2, 109), (3, 84), (4, 4), (5, 5), (6, 117), (7, 78), (8, 97), (9, 105), (10, 61), (11, 75), (12, 103), (13, 107), (14, 88), (15, 113), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009428) f34 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 121) (RestInside.out (n := 121) f35 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 122) (ρ' := [(0, 119), (1, 115), (2, 109), (3, 84), (4, 4), (5, 5), (6, 117), (7, 78), (8, 97), (9, 105), (10, 61), (11, 121), (12, 103), (13, 107), (14, 88), (15, 113), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000942d) f35 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 123) (RestInside.out (n := 123) f36 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 124) (ρ' := [(0, 119), (1, 115), (2, 109), (3, 84), (4, 4), (5, 5), (6, 117), (7, 123), (8, 97), (9, 105), (10, 61), (11, 121), (12, 103), (13, 107), (14, 88), (15, 113), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009430) f36 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 125) (RestInside.out (n := 125) f37 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 126) (ρ' := [(0, 119), (1, 115), (2, 109), (3, 84), (4, 4), (5, 5), (6, 117), (7, 123), (8, 97), (9, 105), (10, 61), (11, 121), (12, 125), (13, 107), (14, 88), (15, 113), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009434) f37 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 127) (RestInside.out (n := 127) f38 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 128) (ρ' := [(0, 119), (1, 115), (2, 109), (3, 127), (4, 4), (5, 5), (6, 117), (7, 123), (8, 97), (9, 105), (10, 61), (11, 121), (12, 125), (13, 107), (14, 88), (15, 113), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009437) f38 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 129) (RestInside.out (n := 129) f39 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 130) (ρ' := [(0, 119), (1, 115), (2, 109), (3, 127), (4, 4), (5, 5), (6, 117), (7, 123), (8, 97), (9, 105), (10, 61), (11, 121), (12, 125), (13, 107), (14, 129), (15, 113), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000943a) f39 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l1093a3_2 code

theorem rest_l1093a3 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x300093a3 bytes_l1093a3) (entryMap (live .l1093a3))
      86 0x300093a3 bytes_l1093a3 b_l1093a3 := by
  have f0 : InstrSpec 0x300093a3 [0x4C, 0x8B, 0x4C, 0x24, 0x08] (LoadPre 0x300093a3 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x300093a3 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x300093a3 9 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 9, .rip] :=
    (movR64M64Effect_footprint 0x300093a3 9 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (mov_r64_m64_effect_step 0x300093a3 0x4c (by decide) 1 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x300093a8 [0x4C, 0x8B, 0x44, 0x24, 0x10] (LoadPre 0x300093a8 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x300093a8 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x300093a8 8 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 4] [] [.reg 8, .rip] :=
    (movR64M64Effect_footprint 0x300093a8 8 (.sib 4 none 0 (.d8 0x10))).toInstrSpec (mov_r64_m64_effect_step 0x300093a8 0x4c (by decide) 0 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f2 : InstrSpec 0x300093ad [0x48, 0x8B, 0x54, 0x24, 0x18] (LoadPre 0x300093ad (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x300093ad + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x300093ad 2 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 4] [] [.reg 2, .rip] :=
    (movR64M64Effect_footprint 0x300093ad 2 (.sib 4 none 0 (.d8 0x18))).toInstrSpec (mov_r64_m64_effect_step 0x300093ad 0x48 (by decide) 2 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x300093b2 [0x4D, 0x89, 0xCA] (fun s => s.RIP = 0x300093b2) (movR64R64Effect 0x300093b2 10 9)
      [.gpr 9] [] [.reg 10, .rip] :=
    (movR64R64Effect_footprint 0x300093b2 10 9).toInstrSpec (mov_r64_r64_effect_step 0x300093b2 0x4d 0xca (by decide) (by decide)) pre_rip
  have f4 : InstrSpec 0x300093b5 [0x49, 0xC1, 0xC2, 0x30] (fun s => s.RIP = 0x300093b5) (rolR64Effect 0x300093b5 4 10 48)
      [.gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    (rolR64Effect_footprint 0x300093b5 4 10 48).toInstrSpec (rol_r64_imm8_effect_step 0x300093b5 0x49 0xc2 0x30 (by decide) (by decide) (by decide)) pre_rip
  have f5 : InstrSpec 0x300093b9 [0x48, 0x8B, 0x44, 0x24, 0x20] (LoadPre 0x300093b9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x300093b9 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x300093b9 0 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x300093b9 0 (.sib 4 none 0 (.d8 0x20))).toInstrSpec (mov_r64_m64_effect_step 0x300093b9 0x48 (by decide) 0 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f6 : InstrSpec 0x300093be [0x4D, 0x89, 0xC5] (fun s => s.RIP = 0x300093be) (movR64R64Effect 0x300093be 13 8)
      [.gpr 8] [] [.reg 13, .rip] :=
    (movR64R64Effect_footprint 0x300093be 13 8).toInstrSpec (mov_r64_r64_effect_step 0x300093be 0x4d 0xc5 (by decide) (by decide)) pre_rip
  have f7 : InstrSpec 0x300093c1 [0x49, 0xC1, 0xC5, 0x30] (fun s => s.RIP = 0x300093c1) (rolR64Effect 0x300093c1 4 13 48)
      [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 13, .flags, .rip] :=
    (rolR64Effect_footprint 0x300093c1 4 13 48).toInstrSpec (rol_r64_imm8_effect_step 0x300093c1 0x49 0xc5 0x30 (by decide) (by decide) (by decide)) pre_rip
  have f8 : InstrSpec 0x300093c5 [0x48, 0x8B, 0x4C, 0x24, 0x28] (LoadPre 0x300093c5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x300093c5 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x300093c5 1 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movR64M64Effect_footprint 0x300093c5 1 (.sib 4 none 0 (.d8 0x28))).toInstrSpec (mov_r64_m64_effect_step 0x300093c5 0x48 (by decide) 1 (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f9 : InstrSpec 0x300093ca [0x48, 0x89, 0xD6] (fun s => s.RIP = 0x300093ca) (movR64R64Effect 0x300093ca 6 2)
      [.gpr 2] [] [.reg 6, .rip] :=
    (movR64R64Effect_footprint 0x300093ca 6 2).toInstrSpec (mov_r64_r64_effect_step 0x300093ca 0x48 0xd6 (by decide) (by decide)) pre_rip
  have f10 : InstrSpec 0x300093cd [0x48, 0xC1, 0xC6, 0x30] (fun s => s.RIP = 0x300093cd) (rolR64Effect 0x300093cd 4 6 48)
      [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 6, .flags, .rip] :=
    (rolR64Effect_footprint 0x300093cd 4 6 48).toInstrSpec (rol_r64_imm8_effect_step 0x300093cd 0x48 0xc6 0x30 (by decide) (by decide) (by decide)) pre_rip
  have f11 : InstrSpec 0x300093d1 [0x49, 0x89, 0xF3] (fun s => s.RIP = 0x300093d1) (movR64R64Effect 0x300093d1 11 6)
      [.gpr 6] [] [.reg 11, .rip] :=
    (movR64R64Effect_footprint 0x300093d1 11 6).toInstrSpec (mov_r64_r64_effect_step 0x300093d1 0x49 0xf3 (by decide) (by decide)) pre_rip
  have f12 : InstrSpec 0x300093d4 [0x48, 0x89, 0xB4, 0x24, 0x80, 0x00, 0x00, 0x00] (StorePre 0x300093d4 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x300093d4 + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x300093d4 6 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300093d4 6 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (mov_m64_r64_effect_step 0x300093d4 0x48 (by decide) 6 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f13 : InstrSpec 0x300093dc [0x48, 0x8B, 0x7C, 0x24, 0x38] (LoadPre 0x300093dc (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x300093dc + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x300093dc 7 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (movR64M64Effect_footprint 0x300093dc 7 (.sib 4 none 0 (.d8 0x38))).toInstrSpec (mov_r64_m64_effect_step 0x300093dc 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f14 : InstrSpec 0x300093e1 [0x49, 0x89, 0xC7] (fun s => s.RIP = 0x300093e1) (movR64R64Effect 0x300093e1 15 0)
      [.gpr 0] [] [.reg 15, .rip] :=
    (movR64R64Effect_footprint 0x300093e1 15 0).toInstrSpec (mov_r64_r64_effect_step 0x300093e1 0x49 0xc7 (by decide) (by decide)) pre_rip
  have f15 : InstrSpec 0x300093e4 [0x49, 0xC1, 0xC7, 0x30] (fun s => s.RIP = 0x300093e4) (rolR64Effect 0x300093e4 4 15 48)
      [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 15, .flags, .rip] :=
    (rolR64Effect_footprint 0x300093e4 4 15 48).toInstrSpec (rol_r64_imm8_effect_step 0x300093e4 0x49 0xc7 0x30 (by decide) (by decide) (by decide)) pre_rip
  have f16 : InstrSpec 0x300093e8 [0x48, 0x8B, 0x5C, 0x24, 0x40] (LoadPre 0x300093e8 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x300093e8 + BitVec.ofNat 64 5)) 8) (movR64M64Effect 0x300093e8 3 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (movR64M64Effect_footprint 0x300093e8 3 (.sib 4 none 0 (.d8 0x40))).toInstrSpec (mov_r64_m64_effect_step 0x300093e8 0x48 (by decide) 3 (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f17 : InstrSpec 0x300093ed [0x49, 0x89, 0xCE] (fun s => s.RIP = 0x300093ed) (movR64R64Effect 0x300093ed 14 1)
      [.gpr 1] [] [.reg 14, .rip] :=
    (movR64R64Effect_footprint 0x300093ed 14 1).toInstrSpec (mov_r64_r64_effect_step 0x300093ed 0x49 0xce (by decide) (by decide)) pre_rip
  have f18 : InstrSpec 0x300093f0 [0x49, 0xC1, 0xC6, 0x30] (fun s => s.RIP = 0x300093f0) (rolR64Effect 0x300093f0 4 14 48)
      [.gpr 14, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 14, .flags, .rip] :=
    (rolR64Effect_footprint 0x300093f0 4 14 48).toInstrSpec (rol_r64_imm8_effect_step 0x300093f0 0x49 0xc6 0x30 (by decide) (by decide) (by decide)) pre_rip
  have f19 : InstrSpec 0x300093f4 [0x48, 0x89, 0xFE] (fun s => s.RIP = 0x300093f4) (movR64R64Effect 0x300093f4 6 7)
      [.gpr 7] [] [.reg 6, .rip] :=
    (movR64R64Effect_footprint 0x300093f4 6 7).toInstrSpec (mov_r64_r64_effect_step 0x300093f4 0x48 0xfe (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(4, 4), (5, 5), (9, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300093a8) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(4, 4), (5, 5), (8, 55), (9, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300093ad) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(2, 57), (4, 4), (5, 5), (8, 55), (9, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300093b2) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(2, 57), (4, 4), (5, 5), (8, 55), (9, 53), (10, 59), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300093b5) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(2, 57), (4, 4), (5, 5), (8, 55), (9, 53), (10, 61), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300093b9) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(0, 63), (2, 57), (4, 4), (5, 5), (8, 55), (9, 53), (10, 61), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300093be) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f6 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 63), (2, 57), (4, 4), (5, 5), (8, 55), (9, 53), (10, 61), (13, 65), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300093c1) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f7 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 68) (ρ' := [(0, 63), (2, 57), (4, 4), (5, 5), (8, 55), (9, 53), (10, 61), (13, 67), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300093c5) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 69) (RestInside.out (n := 69) f8 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 70) (ρ' := [(0, 63), (1, 69), (2, 57), (4, 4), (5, 5), (8, 55), (9, 53), (10, 61), (13, 67), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300093ca) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f9 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 63), (1, 69), (2, 57), (4, 4), (5, 5), (6, 71), (8, 55), (9, 53), (10, 61), (13, 67), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300093cd) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f10 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(0, 63), (1, 69), (2, 57), (4, 4), (5, 5), (6, 73), (8, 55), (9, 53), (10, 61), (13, 67), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300093d1) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f11 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(0, 63), (1, 69), (2, 57), (4, 4), (5, 5), (6, 73), (8, 55), (9, 53), (10, 61), (11, 75), (13, 67), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300093d4) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.exec (n := 77) (ρ' := [(0, 63), (1, 69), (2, 57), (4, 4), (5, 5), (6, 73), (8, 55), (9, 53), (10, 61), (11, 75), (13, 67), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300093dc) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 78) (RestInside.out (n := 78) f13 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 79) (ρ' := [(0, 63), (1, 69), (2, 57), (4, 4), (5, 5), (6, 73), (7, 78), (8, 55), (9, 53), (10, 61), (11, 75), (13, 67), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300093e1) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 80) (RestInside.out (n := 80) f14 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 81) (ρ' := [(0, 63), (1, 69), (2, 57), (4, 4), (5, 5), (6, 73), (7, 78), (8, 55), (9, 53), (10, 61), (11, 75), (13, 67), (15, 80), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300093e4) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 82) (RestInside.out (n := 82) f15 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 83) (ρ' := [(0, 63), (1, 69), (2, 57), (4, 4), (5, 5), (6, 73), (7, 78), (8, 55), (9, 53), (10, 61), (11, 75), (13, 67), (15, 82), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300093e8) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 84) (RestInside.out (n := 84) f16 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 85) (ρ' := [(0, 63), (1, 69), (2, 57), (3, 84), (4, 4), (5, 5), (6, 73), (7, 78), (8, 55), (9, 53), (10, 61), (11, 75), (13, 67), (15, 82), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300093ed) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 86) (RestInside.out (n := 86) f17 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 87) (ρ' := [(0, 63), (1, 69), (2, 57), (3, 84), (4, 4), (5, 5), (6, 73), (7, 78), (8, 55), (9, 53), (10, 61), (11, 75), (13, 67), (14, 86), (15, 82), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300093f0) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 88) (RestInside.out (n := 88) f18 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 89) (ρ' := [(0, 63), (1, 69), (2, 57), (3, 84), (4, 4), (5, 5), (6, 73), (7, 78), (8, 55), (9, 53), (10, 61), (11, 75), (13, 67), (14, 88), (15, 82), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300093f4) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 90) (RestInside.out (n := 90) f19 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 91) (ρ' := [(0, 63), (1, 69), (2, 57), (3, 84), (4, 4), (5, 5), (6, 90), (7, 78), (8, 55), (9, 53), (10, 61), (11, 75), (13, 67), (14, 88), (15, 82), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300093f7) f19 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l1093a3_1 code

theorem block_l1093a3 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l1093a3 :=
  Rest.liftedBlock (rest_l1093a3 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l1093a3 x hx)

theorem rest_l109509 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30009509 bytes_l109509) (entryMap (live .l109509))
      12 0x30009509 bytes_l109509 b_l109509 := by
  have f0 : InstrSpec 0x30009509 [0x48, 0xC7, 0x44, 0x24, 0x40, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30009509 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s (0x30009509 + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30009509 (.sib 4 none 0 (.d8 0x40)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30009509 (.sib 4 none 0 (.d8 0x40)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30009509 0x48 (by decide) (.sib 4 none 0 (.d8 0x40)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f1 : InstrSpec 0x30009512 [0x48, 0xC7, 0x44, 0x24, 0x38, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30009512 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (0x30009512 + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30009512 (.sib 4 none 0 (.d8 0x38)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30009512 (.sib 4 none 0 (.d8 0x38)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30009512 0x48 (by decide) (.sib 4 none 0 (.d8 0x38)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f2 : InstrSpec 0x3000951b [0x48, 0xC7, 0x44, 0x24, 0x30, 0x00, 0x00, 0x00, 0x00] (StorePre 0x3000951b 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x3000951b + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x3000951b (.sib 4 none 0 (.d8 0x30)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x3000951b (.sib 4 none 0 (.d8 0x30)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x3000951b 0x48 (by decide) (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f3 : InstrSpec 0x30009524 [0x48, 0xC7, 0x44, 0x24, 0x28, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30009524 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x30009524 + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30009524 (.sib 4 none 0 (.d8 0x28)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30009524 (.sib 4 none 0 (.d8 0x28)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30009524 0x48 (by decide) (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f4 : InstrSpec 0x3000952d [0x48, 0xC7, 0x44, 0x24, 0x20, 0x00, 0x00, 0x00, 0x00] (StorePre 0x3000952d 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x3000952d + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x3000952d (.sib 4 none 0 (.d8 0x20)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x3000952d (.sib 4 none 0 (.d8 0x20)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x3000952d 0x48 (by decide) (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f5 : InstrSpec 0x30009536 [0x48, 0xC7, 0x44, 0x24, 0x18, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30009536 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x30009536 + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30009536 (.sib 4 none 0 (.d8 0x18)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30009536 (.sib 4 none 0 (.d8 0x18)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30009536 0x48 (by decide) (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f6 : InstrSpec 0x3000953f [0x48, 0xC7, 0x44, 0x24, 0x10, 0x00, 0x00, 0x00, 0x00] (StorePre 0x3000953f 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x3000953f + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x3000953f (.sib 4 none 0 (.d8 0x10)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x3000953f (.sib 4 none 0 (.d8 0x10)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x3000953f 0x48 (by decide) (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f7 : InstrSpec 0x30009548 [0x48, 0xC7, 0x44, 0x24, 0x08, 0x00, 0x00, 0x00, 0x00] (StorePre 0x30009548 9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x30009548 + BitVec.ofNat 64 9)) 8) (movM64Imm32Effect 0x30009548 (.sib 4 none 0 (.d8 0x8)) 0x0)
      [.gpr 4] [] [.rip] :=
    (movM64Imm32Effect_footprint 0x30009548 (.sib 4 none 0 (.d8 0x8)) 0x0).toInstrSpec (mov_m64_imm32_effect_step 0x30009548 0x48 (by decide) (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide) 0x0) (StorePre.of_addr rfl)
  have f8 : InstrSpec 0x30009551 [0x4C, 0x8B, 0xA4, 0x24, 0xE8, 0x00, 0x00, 0x00] (LoadPre 0x30009551 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe8)) s (0x30009551 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30009551 12 (.sib 4 none 0 (.d32 0xe8)))
      [.gpr 4] [] [.reg 12, .rip] :=
    (movR64M64Effect_footprint 0x30009551 12 (.sib 4 none 0 (.d32 0xe8))).toInstrSpec (mov_r64_m64_effect_step 0x30009551 0x4c (by decide) 4 (.sib 4 none 0 (.d32 0xe8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f9 : InstrSpec 0x30009559 [0x4D, 0x85, 0xE4] (fun s => s.RIP = 0x30009559) (testR64R64Effect 0x30009559 12 12)
      [.gpr 12, .gpr 12] [] [.flags, .rip] :=
    (testR64R64Effect_footprint 0x30009559 12 12).toInstrSpec (test_r64_r64_effect_step 0x30009559 0x4d 0xe4 (by decide) (by decide)) pre_rip
  have f10 : InstrSpec 0x3000955c [0x48, 0x8B, 0xAC, 0x24, 0xF0, 0x00, 0x00, 0x00] (LoadPre 0x3000955c (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xf0)) s (0x3000955c + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x3000955c 5 (.sib 4 none 0 (.d32 0xf0)))
      [.gpr 4] [] [.reg 5, .rip] :=
    (movR64M64Effect_footprint 0x3000955c 5 (.sib 4 none 0 (.d32 0xf0))).toInstrSpec (mov_r64_m64_effect_step 0x3000955c 0x48 (by decide) 5 (.sib 4 none 0 (.d32 0xf0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 53) (RestInside.exec (n := 53) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009512) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 54) (RestInside.exec (n := 54) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000951b) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 55) (RestInside.exec (n := 55) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009524) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 56) (RestInside.exec (n := 56) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000952d) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 57) (RestInside.exec (n := 57) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009536) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 58) (RestInside.exec (n := 58) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000953f) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 59) (RestInside.exec (n := 59) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009548) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 60) (RestInside.exec (n := 60) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009551) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f8 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 61), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009559) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f9 (.flag .ZF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 61), (13, 13), (19, 63), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000955c) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f10 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 4), (5, 65), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 61), (13, 13), (19, 63), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009564) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jcc (n := 67) (jcc_rel32_effect_step 0x30009564 4 0x3f7) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem block_l109509 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l109509 :=
  Rest.liftedBlock (rest_l109509 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l109509 x hx)

theorem rest_l10956a [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x3000956a bytes_l10956a) (entryMap (live .l10956a))
      12 0x3000956a bytes_l10956a b_l10956a := by
  have f0 : InstrSpec 0x3000956a [0x48, 0xB8, 0xFC, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x0F] (fun s => s.RIP = 0x3000956a) (movR64Imm64Effect 0x3000956a 0 0xffffffffffffffc)
      [] [] [.reg 0, .rip] :=
    (movR64Imm64Effect_footprint 0x3000956a 0 0xffffffffffffffc).toInstrSpec (mov_r64_imm64_effect_step 0x3000956a 0x48 0xb8 (by decide) (by decide) 0xffffffffffffffc) pre_rip
  have f1 : InstrSpec 0x30009574 [0x48, 0x8B, 0x8C, 0x24, 0x40, 0x01, 0x00, 0x00] (LoadPre 0x30009574 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x140)) s (0x30009574 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30009574 1 (.sib 4 none 0 (.d32 0x140)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movR64M64Effect_footprint 0x30009574 1 (.sib 4 none 0 (.d32 0x140))).toInstrSpec (mov_r64_m64_effect_step 0x30009574 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f2 : InstrSpec 0x3000957c [0x48, 0x21, 0xC1] (fun s => s.RIP = 0x3000957c) (andR64R64Effect 0x3000957c 1 0)
      [.gpr 1, .gpr 0] [] [.reg 1, .flags, .rip] :=
    (andR64R64Effect_footprint 0x3000957c 1 0).toInstrSpec (and_r64_r64_effect_step 0x3000957c 0x48 0xc1 (by decide) (by decide)) pre_rip
  have f3 : InstrSpec 0x3000957f [0x48, 0xC1, 0xE1, 0x04] (fun s => s.RIP = 0x3000957f) (shlR64Effect 0x3000957f 4 1 4)
      [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 1, .flags, .rip] :=
    (shlR64Effect_footprint 0x3000957f 4 1 4).toInstrSpec (shl_r64_imm8_effect_step 0x3000957f 0x48 0xe1 0x4 (by decide) (by decide) (by decide)) pre_rip
  have f4 : InstrSpec 0x30009583 [0x48, 0x01, 0xCD] (fun s => s.RIP = 0x30009583) (addR64R64Effect 0x30009583 5 1)
      [.gpr 5, .gpr 1] [] [.reg 5, .flags, .rip] :=
    (addR64R64Effect_footprint 0x30009583 5 1).toInstrSpec (add_r64_r64_effect_step 0x30009583 0x48 0xcd (by decide) (by decide)) pre_rip
  have f5 : InstrSpec 0x30009586 [0x48, 0x01, 0xCA] (fun s => s.RIP = 0x30009586) (addR64R64Effect 0x30009586 2 1)
      [.gpr 2, .gpr 1] [] [.reg 2, .flags, .rip] :=
    (addR64R64Effect_footprint 0x30009586 2 1).toInstrSpec (add_r64_r64_effect_step 0x30009586 0x48 0xca (by decide) (by decide)) pre_rip
  have f6 : InstrSpec 0x30009589 [0x48, 0x89, 0x94, 0x24, 0xD8, 0x00, 0x00, 0x00] (StorePre 0x30009589 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd8)) s (0x30009589 + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x30009589 2 (.sib 4 none 0 (.d32 0xd8)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x30009589 2 (.sib 4 none 0 (.d32 0xd8))).toInstrSpec (mov_m64_r64_effect_step 0x30009589 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0xd8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f7 : InstrSpec 0x30009591 [0x41, 0xC1, 0xE4, 0x04] (fun s => s.RIP = 0x30009591) (shlR32Effect 0x30009591 4 12 4)
      [.gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 12, .flags, .rip] :=
    (shlR32Effect_footprint 0x30009591 4 12 4).toInstrSpec (shl_r32_imm8_rex_effect_step 0x30009591 0x41 0xe4 0x4 (by decide) (by decide) (by decide)) pre_rip
  have f8 : InstrSpec 0x30009595 [0x48, 0x8B, 0x9C, 0x24, 0x50, 0x01, 0x00, 0x00] (LoadPre 0x30009595 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x150)) s (0x30009595 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30009595 3 (.sib 4 none 0 (.d32 0x150)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (movR64M64Effect_footprint 0x30009595 3 (.sib 4 none 0 (.d32 0x150))).toInstrSpec (mov_r64_m64_effect_step 0x30009595 0x48 (by decide) 3 (.sib 4 none 0 (.d32 0x150)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f9 : InstrSpec 0x3000959d [0x45, 0x31, 0xED] (fun s => s.RIP = 0x3000959d) (xorR32R32Effect 0x3000959d 3 13 13)
      [.gpr 13, .gpr 13] [] [.reg 13, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x3000959d 3 13 13).toInstrSpec (xor_r32_r32_rex_effect_step 0x3000959d 0x45 0xed (by decide) (by decide)) pre_rip
  have f10 : InstrSpec 0x300095a0 [0x4C, 0x8D, 0xB4, 0x24, 0x98, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x300095a0) (leaR64Effect 0x300095a0 14 (.sib 4 none 0 (.d32 0x98)))
      [.gpr 4] [] [.reg 14, .rip] :=
    (leaR64Effect_footprint 0x300095a0 14 (.sib 4 none 0 (.d32 0x98))).toInstrSpec (lea_r64_effect_step 0x300095a0 0x4c (by decide) 6 (.sib 4 none 0 (.d32 0x98)) (by decide) (by decide) (by decide)) pre_rip
  have f11 : InstrSpec 0x300095a8 [0x4C, 0x8D, 0xBC, 0x24, 0x00, 0x01, 0x00, 0x00] (fun s => s.RIP = 0x300095a8) (leaR64Effect 0x300095a8 15 (.sib 4 none 0 (.d32 0x100)))
      [.gpr 4] [] [.reg 15, .rip] :=
    (leaR64Effect_footprint 0x300095a8 15 (.sib 4 none 0 (.d32 0x100))).toInstrSpec (lea_r64_effect_step 0x300095a8 0x4c (by decide) 7 (.sib 4 none 0 (.d32 0x100)) (by decide) (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 53), (2, 2), (4, 4), (5, 5), (9, 9), (12, 12), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009574) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 53), (1, 55), (2, 2), (4, 4), (5, 5), (9, 9), (12, 12), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000957c) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(0, 53), (1, 57), (2, 2), (4, 4), (5, 5), (9, 9), (12, 12), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000957f) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 53), (1, 59), (2, 2), (4, 4), (5, 5), (9, 9), (12, 12), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009583) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(0, 53), (1, 59), (2, 2), (4, 4), (5, 61), (9, 9), (12, 12), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009586) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(0, 53), (1, 59), (2, 63), (4, 4), (5, 61), (9, 9), (12, 12), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009589) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.exec (n := 65) (ρ' := [(0, 53), (1, 59), (2, 63), (4, 4), (5, 61), (9, 9), (12, 12), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009591) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 66) (RestInside.out (n := 66) f7 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 67) (ρ' := [(0, 53), (1, 59), (2, 63), (4, 4), (5, 61), (9, 9), (12, 66), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009595) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 68) (RestInside.out (n := 68) f8 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 69) (ρ' := [(0, 53), (1, 59), (2, 63), (3, 68), (4, 4), (5, 61), (9, 9), (12, 66), (13, 13), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000959d) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 70) (RestInside.out (n := 70) f9 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 71) (ρ' := [(0, 53), (1, 59), (2, 63), (3, 68), (4, 4), (5, 61), (9, 9), (12, 66), (13, 70), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300095a0) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 72) (RestInside.out (n := 72) f10 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 73) (ρ' := [(0, 53), (1, 59), (2, 63), (3, 68), (4, 4), (5, 61), (9, 9), (12, 66), (13, 70), (14, 72), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300095a8) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 74) (RestInside.out (n := 74) f11 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 75) (ρ' := [(0, 53), (1, 59), (2, 63), (3, 68), (4, 4), (5, 61), (9, 9), (12, 66), (13, 70), (14, 72), (15, 74), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300095b0) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.br (n := 76) (by decide) rfl

theorem block_l10956a [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l10956a :=
  Rest.liftedBlock (rest_l10956a code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l10956a x hx)

theorem rest_l1095b0 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x300095b0 bytes_l1095b0) (entryMap (live .l1095b0))
      15 0x300095b0 bytes_l1095b0 b_l1095b0 := by
  have f0 : InstrSpec 0x300095b0 [0x41, 0x8B, 0x41, 0x10] (LoadPre 0x300095b0 (fun s => AddrMode.addr (.base 9 (.d8 0x10)) s (0x300095b0 + BitVec.ofNat 64 4)) 4) (movR32M32Effect 0x300095b0 0 (.base 9 (.d8 0x10)))
      [.gpr 9] [] [.reg 0, .rip] :=
    (movR32M32Effect_footprint 0x300095b0 0 (.base 9 (.d8 0x10))).toInstrSpec (mov_r32_m32_effect_step 0x300095b0 0x41 (by decide) 0 (.base 9 (.d8 0x10)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x300095b4 [0x49, 0x8B, 0x09] (LoadPre 0x300095b4 (fun s => AddrMode.addr (.base 9 .none) s (0x300095b4 + BitVec.ofNat 64 3)) 8) (movR64M64Effect 0x300095b4 1 (.base 9 .none))
      [.gpr 9] [] [.reg 1, .rip] :=
    (movR64M64Effect_footprint 0x300095b4 1 (.base 9 .none)).toInstrSpec (mov_r64_m64_effect_step 0x300095b4 0x49 (by decide) 1 (.base 9 .none) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f2 : InstrSpec 0x300095b7 [0x41, 0x8B, 0x51, 0x08] (LoadPre 0x300095b7 (fun s => AddrMode.addr (.base 9 (.d8 0x8)) s (0x300095b7 + BitVec.ofNat 64 4)) 4) (movR32M32Effect 0x300095b7 2 (.base 9 (.d8 0x8)))
      [.gpr 9] [] [.reg 2, .rip] :=
    (movR32M32Effect_footprint 0x300095b7 2 (.base 9 (.d8 0x8))).toInstrSpec (mov_r32_m32_effect_step 0x300095b7 0x41 (by decide) 2 (.base 9 (.d8 0x8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x300095bb [0x41, 0x8B, 0x71, 0x0C] (LoadPre 0x300095bb (fun s => AddrMode.addr (.base 9 (.d8 0xc)) s (0x300095bb + BitVec.ofNat 64 4)) 4) (movR32M32Effect 0x300095bb 6 (.base 9 (.d8 0xc)))
      [.gpr 9] [] [.reg 6, .rip] :=
    (movR32M32Effect_footprint 0x300095bb 6 (.base 9 (.d8 0xc))).toInstrSpec (mov_r32_m32_effect_step 0x300095bb 0x41 (by decide) 6 (.base 9 (.d8 0xc)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f4 : InstrSpec 0x300095bf [0x01, 0xC6] (fun s => s.RIP = 0x300095bf) (addR32R32Effect 0x300095bf 2 6 0)
      [.gpr 6, .gpr 0] [] [.reg 6, .flags, .rip] :=
    (addR32R32Effect_footprint 0x300095bf 2 6 0).toInstrSpec (add_r32_r32_effect_step 0x300095bf 0xc6 (by decide)) pre_rip
  have f5 : InstrSpec 0x300095c1 [0x0F, 0xCE] (fun s => s.RIP = 0x300095c1) (bswapR32Effect 0x300095c1 2 6)
      [.gpr 6] [] [.reg 6, .rip] :=
    (bswapR32Effect_footprint 0x300095c1 2 6).toInstrSpec (bswap_r32_effect_step 0x300095c1 0xce (by decide)) pre_rip
  have f6 : InstrSpec 0x300095c3 [0xFF, 0xC0] (fun s => s.RIP = 0x300095c3) (incR32Effect 0x300095c3 2 0)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    (incR32Effect_footprint 0x300095c3 2 0).toInstrSpec (inc_r32_effect_step 0x300095c3 0xc0 (by decide) (by decide)) pre_rip
  have f7 : InstrSpec 0x300095c5 [0x41, 0x89, 0x41, 0x10] (StorePre 0x300095c5 4 (fun s => AddrMode.addr (.base 9 (.d8 0x10)) s (0x300095c5 + BitVec.ofNat 64 4)) 4) (movM32R32Effect 0x300095c5 0 (.base 9 (.d8 0x10)))
      [.gpr 0, .gpr 9] [] [.rip] :=
    (movM32R32Effect_footprint 0x300095c5 0 (.base 9 (.d8 0x10))).toInstrSpec (mov_m32_r32_effect_step 0x300095c5 0x41 (by decide) 0 (.base 9 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f8 : InstrSpec 0x300095c9 [0x48, 0x89, 0x8C, 0x24, 0x00, 0x01, 0x00, 0x00] (StorePre 0x300095c9 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x100)) s (0x300095c9 + BitVec.ofNat 64 8)) 8) (movM64R64Effect 0x300095c9 1 (.sib 4 none 0 (.d32 0x100)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM64R64Effect_footprint 0x300095c9 1 (.sib 4 none 0 (.d32 0x100))).toInstrSpec (mov_m64_r64_effect_step 0x300095c9 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0x100)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f9 : InstrSpec 0x300095d1 [0x89, 0x94, 0x24, 0x08, 0x01, 0x00, 0x00] (StorePre 0x300095d1 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x108)) s (0x300095d1 + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x300095d1 2 (.sib 4 none 0 (.d32 0x108)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x300095d1 2 (.sib 4 none 0 (.d32 0x108))).toInstrSpec (mov_m32_r32_low_effect_step 0x300095d1 2 (.sib 4 none 0 (.d32 0x108)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f10 : InstrSpec 0x300095d8 [0x89, 0xB4, 0x24, 0x0C, 0x01, 0x00, 0x00] (StorePre 0x300095d8 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x10c)) s (0x300095d8 + BitVec.ofNat 64 7)) 4) (movM32R32LowEffect 0x300095d8 6 (.sib 4 none 0 (.d32 0x10c)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM32R32LowEffect_footprint 0x300095d8 6 (.sib 4 none 0 (.d32 0x10c))).toInstrSpec (mov_m32_r32_low_effect_step 0x300095d8 6 (.sib 4 none 0 (.d32 0x10c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f11 : InstrSpec 0x300095df [0x4C, 0x89, 0xF7] (fun s => s.RIP = 0x300095df) (movR64R64Effect 0x300095df 7 14)
      [.gpr 14] [] [.reg 7, .rip] :=
    (movR64R64Effect_footprint 0x300095df 7 14).toInstrSpec (mov_r64_r64_effect_step 0x300095df 0x4c 0xf7 (by decide) (by decide)) pre_rip
  have f12 : InstrSpec 0x300095e2 [0x48, 0x89, 0xDE] (fun s => s.RIP = 0x300095e2) (movR64R64Effect 0x300095e2 6 3)
      [.gpr 3] [] [.reg 6, .rip] :=
    (movR64R64Effect_footprint 0x300095e2 6 3).toInstrSpec (mov_r64_r64_effect_step 0x300095e2 0x48 0xde (by decide) (by decide)) pre_rip
  have f13 : InstrSpec 0x300095e5 [0x4C, 0x89, 0xFA] (fun s => s.RIP = 0x300095e5) (movR64R64Effect 0x300095e5 2 15)
      [.gpr 15] [] [.reg 2, .rip] :=
    (movR64R64Effect_footprint 0x300095e5 2 15).toInstrSpec (mov_r64_r64_effect_step 0x300095e5 0x4c 0xfa (by decide) (by decide)) pre_rip
  have f14 : InstrSpec 0x300095e8 [0xE8, 0x73, 0xD3, 0xFF, 0xFF] (PushPre 0x300095e8 5) (callEffect (fun _ => 0x30006960) 0x300095ed)
      [.gpr 4] [] [.reg 4, .rip] :=
    (callEffect_footprint 0x300095e8 0x30006960 0x300095ed).toInstrSpec (call_rel32_effect_step 0x300095e8 0xffffd373 (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 53), (3, 3), (4, 4), (5, 5), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300095b4) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 53), (1, 55), (3, 3), (4, 4), (5, 5), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300095b7) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(0, 53), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300095bb) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 53), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 59), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300095bf) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(0, 53), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 61), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300095c1) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(0, 53), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300095c3) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f6 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 65), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300095c5) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.exec (n := 67) (ρ' := [(0, 65), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300095c9) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 68) (RestInside.exec (n := 68) (ρ' := [(0, 65), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300095d1) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 69) (RestInside.exec (n := 69) (ρ' := [(0, 65), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300095d8) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 70) (RestInside.exec (n := 70) (ρ' := [(0, 65), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300095df) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f11 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 65), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 71), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300095e2) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f12 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(0, 65), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 73), (7, 71), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300095e5) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f13 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(0, 65), (1, 55), (2, 75), (3, 3), (4, 4), (5, 5), (6, 73), (7, 71), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300095e8) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f14 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 65), (1, 55), (2, 75), (3, 3), (4, 77), (5, 5), (6, 73), (7, 71), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30006960) f14 (fun _ _ => rfl) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 79) (by decide) (by decide) rfl rfl

theorem block_l1095b0 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l1095b0 :=
  Rest.liftedBlock (rest_l1095b0 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l1095b0 x hx)

theorem rest_l1095ed [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x300095ed bytes_l1095ed) (entryMap (live .l1095ed))
      8 0x300095ed bytes_l1095ed b_l1095ed := by
  have f0 : InstrSpec 0x300095ed [0x4C, 0x8B, 0x8C, 0x24, 0xF8, 0x00, 0x00, 0x00] (LoadPre 0x300095ed (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xf8)) s (0x300095ed + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x300095ed 9 (.sib 4 none 0 (.d32 0xf8)))
      [.gpr 4] [] [.reg 9, .rip] :=
    (movR64M64Effect_footprint 0x300095ed 9 (.sib 4 none 0 (.d32 0xf8))).toInstrSpec (mov_r64_m64_effect_step 0x300095ed 0x4c (by decide) 1 (.sib 4 none 0 (.d32 0xf8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x300095f5 [0x48, 0x8B, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00] (LoadPre 0x300095f5 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x98)) s (0x300095f5 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x300095f5 0 (.sib 4 none 0 (.d32 0x98)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x300095f5 0 (.sib 4 none 0 (.d32 0x98))).toInstrSpec (mov_r64_m64_effect_step 0x300095f5 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x98)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f2 : InstrSpec 0x300095fd [0x48, 0x8B, 0x8C, 0x24, 0xA0, 0x00, 0x00, 0x00] (LoadPre 0x300095fd (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa0)) s (0x300095fd + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x300095fd 1 (.sib 4 none 0 (.d32 0xa0)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movR64M64Effect_footprint 0x300095fd 1 (.sib 4 none 0 (.d32 0xa0))).toInstrSpec (mov_r64_m64_effect_step 0x300095fd 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0xa0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x30009605 [0x4A, 0x89, 0x4C, 0x2C, 0x10] (StorePre 0x30009605 5 (fun s => AddrMode.addr (.sib 4 (some 13) 0 (.d8 0x10)) s (0x30009605 + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x30009605 1 (.sib 4 (some 13) 0 (.d8 0x10)))
      [.gpr 1, .gpr 4, .gpr 13] [] [.rip] :=
    (movM64R64Effect_footprint 0x30009605 1 (.sib 4 (some 13) 0 (.d8 0x10))).toInstrSpec (mov_m64_r64_effect_step 0x30009605 0x4a (by decide) 1 (.sib 4 (some 13) 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f4 : InstrSpec 0x3000960a [0x4A, 0x89, 0x44, 0x2C, 0x08] (StorePre 0x3000960a 5 (fun s => AddrMode.addr (.sib 4 (some 13) 0 (.d8 0x8)) s (0x3000960a + BitVec.ofNat 64 5)) 8) (movM64R64Effect 0x3000960a 0 (.sib 4 (some 13) 0 (.d8 0x8)))
      [.gpr 0, .gpr 4, .gpr 13] [] [.rip] :=
    (movM64R64Effect_footprint 0x3000960a 0 (.sib 4 (some 13) 0 (.d8 0x8))).toInstrSpec (mov_m64_r64_effect_step 0x3000960a 0x4a (by decide) 0 (.sib 4 (some 13) 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f5 : InstrSpec 0x3000960f [0x49, 0x83, 0xC5, 0x10] (fun s => s.RIP = 0x3000960f) (addR64Imm8Effect 0x3000960f 13 0x10)
      [.gpr 13] [] [.reg 13, .flags, .rip] :=
    (addR64Imm8Effect_footprint 0x3000960f 13 0x10).toInstrSpec (add_r64_imm8_effect_step 0x3000960f 0x49 0xc5 0x10 (by decide) (by decide) (by decide)) pre_rip
  have f6 : InstrSpec 0x30009613 [0x4D, 0x39, 0xEC] (fun s => s.RIP = 0x30009613) (cmpR64R64Effect 0x30009613 12 13)
      [.gpr 12, .gpr 13] [] [.flags, .rip] :=
    (cmpR64R64Effect_footprint 0x30009613 12 13).toInstrSpec (cmp_r64_r64_effect_step 0x30009613 0x4d 0xec (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(3, 3), (4, 4), (5, 5), (9, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300095f5) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 55), (3, 3), (4, 4), (5, 5), (9, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300095fd) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(0, 55), (1, 57), (3, 3), (4, 4), (5, 5), (9, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009605) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.exec (n := 59) (ρ' := [(0, 55), (1, 57), (3, 3), (4, 4), (5, 5), (9, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000960a) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 60) (RestInside.exec (n := 60) (ρ' := [(0, 55), (1, 57), (3, 3), (4, 4), (5, 5), (9, 53), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000960f) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f5 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(0, 55), (1, 57), (3, 3), (4, 4), (5, 5), (9, 53), (12, 12), (13, 61), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009613) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f6 (.flag .ZF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(0, 55), (1, 57), (3, 3), (4, 4), (5, 5), (9, 53), (12, 12), (13, 61), (14, 14), (15, 15), (19, 63), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009616) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jcc (n := 65) (jcc_rel8_effect_step 0x30009616 5 0x98) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem block_l1095ed [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l1095ed :=
  Rest.liftedBlock (rest_l1095ed code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l1095ed x hx)

theorem rest_l109618_3 [Bindings] (code : CodeMap) :
    Rest (n := 153) code lifted (codeRange 0x30009618 bytes_l109618) [(0, 149), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (19, 151), (22, 22), (39, 39), (50, 50), (51, 51)]
      1 0x30009733 bytes_l109618_3 b_l109618_3 := by
  exact Rest.jcc (n := 153) (jcc_rel32_effect_step 0x30009733 4 0x228) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem rest_l109618_2 [Bindings] (code : CodeMap) :
    Rest (n := 128) code lifted (codeRange 0x30009618 bytes_l109618) [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 125), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]
      21 0x300096d9 bytes_l109618_2 b_l109618_2 := by
  have f40 : InstrSpec 0x300096d9 [0x0F, 0xB6, 0x74, 0x24, 0x78] (LoadPre 0x300096d9 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x300096d9 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x300096d9 5 6 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x300096d9 5 6 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (movzx_r32_m8_effect_step 0x300096d9 6 (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f41 : InstrSpec 0x300096de [0x40, 0x88, 0x70, 0x01] (StorePre 0x300096de 4 (fun s => AddrMode.addr (.base 0 (.d8 0x1)) s (0x300096de + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300096de 4 6 (.base 0 (.d8 0x1)))
      [.gpr 6, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x300096de 4 6 (.base 0 (.d8 0x1))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300096de 0x40 (by decide) 6 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f42 : InstrSpec 0x300096e2 [0x0F, 0xB6, 0xB4, 0x24, 0x88, 0x00, 0x00, 0x00] (LoadPre 0x300096e2 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x300096e2 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300096e2 8 6 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x300096e2 8 6 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (movzx_r32_m8_effect_step 0x300096e2 6 (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f43 : InstrSpec 0x300096ea [0x40, 0x88, 0x70, 0x02] (StorePre 0x300096ea 4 (fun s => AddrMode.addr (.base 0 (.d8 0x2)) s (0x300096ea + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300096ea 4 6 (.base 0 (.d8 0x2)))
      [.gpr 6, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x300096ea 4 6 (.base 0 (.d8 0x2))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300096ea 0x40 (by decide) 6 (.base 0 (.d8 0x2)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f44 : InstrSpec 0x300096ee [0x0F, 0xB6, 0xB4, 0x24, 0x90, 0x00, 0x00, 0x00] (LoadPre 0x300096ee (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s (0x300096ee + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300096ee 8 6 (.sib 4 none 0 (.d32 0x90)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x300096ee 8 6 (.sib 4 none 0 (.d32 0x90))).toInstrSpec (movzx_r32_m8_effect_step 0x300096ee 6 (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f45 : InstrSpec 0x300096f6 [0x40, 0x88, 0x70, 0x03] (StorePre 0x300096f6 4 (fun s => AddrMode.addr (.base 0 (.d8 0x3)) s (0x300096f6 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300096f6 4 6 (.base 0 (.d8 0x3)))
      [.gpr 6, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x300096f6 4 6 (.base 0 (.d8 0x3))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300096f6 0x40 (by decide) 6 (.base 0 (.d8 0x3)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f46 : InstrSpec 0x300096fa [0x40, 0x88, 0x78, 0x04] (StorePre 0x300096fa 4 (fun s => AddrMode.addr (.base 0 (.d8 0x4)) s (0x300096fa + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300096fa 4 7 (.base 0 (.d8 0x4)))
      [.gpr 7, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x300096fa 4 7 (.base 0 (.d8 0x4))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300096fa 0x40 (by decide) 7 (.base 0 (.d8 0x4)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f47 : InstrSpec 0x300096fe [0x44, 0x88, 0x40, 0x05] (StorePre 0x300096fe 4 (fun s => AddrMode.addr (.base 0 (.d8 0x5)) s (0x300096fe + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300096fe 4 8 (.base 0 (.d8 0x5)))
      [.gpr 8, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x300096fe 4 8 (.base 0 (.d8 0x5))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300096fe 0x44 (by decide) 0 (.base 0 (.d8 0x5)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f48 : InstrSpec 0x30009702 [0x44, 0x88, 0x48, 0x06] (StorePre 0x30009702 4 (fun s => AddrMode.addr (.base 0 (.d8 0x6)) s (0x30009702 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30009702 4 9 (.base 0 (.d8 0x6)))
      [.gpr 9, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009702 4 9 (.base 0 (.d8 0x6))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30009702 0x44 (by decide) 1 (.base 0 (.d8 0x6)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f49 : InstrSpec 0x30009706 [0x44, 0x88, 0x50, 0x07] (StorePre 0x30009706 4 (fun s => AddrMode.addr (.base 0 (.d8 0x7)) s (0x30009706 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30009706 4 10 (.base 0 (.d8 0x7)))
      [.gpr 10, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009706 4 10 (.base 0 (.d8 0x7))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30009706 0x44 (by decide) 2 (.base 0 (.d8 0x7)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f50 : InstrSpec 0x3000970a [0x44, 0x88, 0x58, 0x08] (StorePre 0x3000970a 4 (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s (0x3000970a + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000970a 4 11 (.base 0 (.d8 0x8)))
      [.gpr 11, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000970a 4 11 (.base 0 (.d8 0x8))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000970a 0x44 (by decide) 3 (.base 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f51 : InstrSpec 0x3000970e [0x88, 0x58, 0x09] (StorePre 0x3000970e 3 (fun s => AddrMode.addr (.base 0 (.d8 0x9)) s (0x3000970e + BitVec.ofNat 64 3)) 1) (movM8R8Effect 0x3000970e 3 3 (.base 0 (.d8 0x9)))
      [.gpr 3, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000970e 3 3 (.base 0 (.d8 0x9))).toInstrSpec (mov_m8_r8_effect_step 0x3000970e 3 (by decide) (.base 0 (.d8 0x9)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f52 : InstrSpec 0x30009711 [0x40, 0x88, 0x68, 0x0A] (StorePre 0x30009711 4 (fun s => AddrMode.addr (.base 0 (.d8 0xa)) s (0x30009711 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30009711 4 5 (.base 0 (.d8 0xa)))
      [.gpr 5, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009711 4 5 (.base 0 (.d8 0xa))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30009711 0x40 (by decide) 5 (.base 0 (.d8 0xa)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f53 : InstrSpec 0x30009715 [0x44, 0x88, 0x70, 0x0B] (StorePre 0x30009715 4 (fun s => AddrMode.addr (.base 0 (.d8 0xb)) s (0x30009715 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30009715 4 14 (.base 0 (.d8 0xb)))
      [.gpr 14, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009715 4 14 (.base 0 (.d8 0xb))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30009715 0x44 (by decide) 6 (.base 0 (.d8 0xb)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f54 : InstrSpec 0x30009719 [0x44, 0x88, 0x78, 0x0C] (StorePre 0x30009719 4 (fun s => AddrMode.addr (.base 0 (.d8 0xc)) s (0x30009719 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30009719 4 15 (.base 0 (.d8 0xc)))
      [.gpr 15, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009719 4 15 (.base 0 (.d8 0xc))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30009719 0x44 (by decide) 7 (.base 0 (.d8 0xc)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f55 : InstrSpec 0x3000971d [0x44, 0x88, 0x60, 0x0D] (StorePre 0x3000971d 4 (fun s => AddrMode.addr (.base 0 (.d8 0xd)) s (0x3000971d + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000971d 4 12 (.base 0 (.d8 0xd)))
      [.gpr 12, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000971d 4 12 (.base 0 (.d8 0xd))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000971d 0x44 (by decide) 4 (.base 0 (.d8 0xd)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f56 : InstrSpec 0x30009721 [0x44, 0x88, 0x68, 0x0E] (StorePre 0x30009721 4 (fun s => AddrMode.addr (.base 0 (.d8 0xe)) s (0x30009721 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30009721 4 13 (.base 0 (.d8 0xe)))
      [.gpr 13, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009721 4 13 (.base 0 (.d8 0xe))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30009721 0x44 (by decide) 5 (.base 0 (.d8 0xe)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f57 : InstrSpec 0x30009725 [0x88, 0x48, 0x0F] (StorePre 0x30009725 3 (fun s => AddrMode.addr (.base 0 (.d8 0xf)) s (0x30009725 + BitVec.ofNat 64 3)) 1) (movM8R8Effect 0x30009725 3 1 (.base 0 (.d8 0xf)))
      [.gpr 1, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009725 3 1 (.base 0 (.d8 0xf))).toInstrSpec (mov_m8_r8_effect_step 0x30009725 1 (by decide) (.base 0 (.d8 0xf)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f58 : InstrSpec 0x30009728 [0x48, 0x8B, 0x84, 0x24, 0xE8, 0x00, 0x00, 0x00] (LoadPre 0x30009728 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe8)) s (0x30009728 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x30009728 0 (.sib 4 none 0 (.d32 0xe8)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x30009728 0 (.sib 4 none 0 (.d32 0xe8))).toInstrSpec (mov_r64_m64_effect_step 0x30009728 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0xe8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f59 : InstrSpec 0x30009730 [0x83, 0xF8, 0x01] (fun s => s.RIP = 0x30009730) (cmpR32Imm8Effect 0x30009730 3 0 0x1)
      [.gpr 0] [] [.flags, .rip] :=
    (cmpR32Imm8Effect_footprint 0x30009730 3 0 0x1).toInstrSpec (cmp_r32_imm8_effect_step 0x30009730 0xf8 0x1 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 128) (RestInside.out (n := 128) f40 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 129) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 128), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300096de) f40 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 130) (RestInside.exec (n := 130) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 128), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300096e2) f41 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 131) (RestInside.out (n := 131) f42 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 132) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 131), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300096ea) f42 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 133) (RestInside.exec (n := 133) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 131), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300096ee) f43 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 134) (RestInside.out (n := 134) f44 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 135) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300096f6) f44 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 136) (RestInside.exec (n := 136) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300096fa) f45 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 137) (RestInside.exec (n := 137) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300096fe) f46 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 138) (RestInside.exec (n := 138) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009702) f47 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 139) (RestInside.exec (n := 139) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009706) f48 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 140) (RestInside.exec (n := 140) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000970a) f49 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 141) (RestInside.exec (n := 141) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000970e) f50 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 142) (RestInside.exec (n := 142) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009711) f51 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 143) (RestInside.exec (n := 143) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009715) f52 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 144) (RestInside.exec (n := 144) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009719) f53 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 145) (RestInside.exec (n := 145) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000971d) f54 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 146) (RestInside.exec (n := 146) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009721) f55 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 147) (RestInside.exec (n := 147) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009725) f56 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 148) (RestInside.exec (n := 148) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009728) f57 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 149) (RestInside.out (n := 149) f58 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 150) (ρ' := [(0, 149), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009730) f58 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 151) (RestInside.out (n := 151) f59 (.flag .ZF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 152) (ρ' := [(0, 149), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 134), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (19, 151), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009733) f59 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l109618_3 code

theorem rest_l109618_1 [Bindings] (code : CodeMap) :
    Rest (n := 89) code lifted (codeRange 0x30009618 bytes_l109618) [(0, 70), (1, 60), (4, 4), (5, 5), (7, 75), (8, 79), (9, 83), (10, 87), (22, 22), (39, 39), (50, 50), (51, 51)]
      41 0x30009678 bytes_l109618_1 b_l109618_1 := by
  have f20 : InstrSpec 0x30009678 [0x44, 0x0F, 0xB6, 0x5C, 0x24, 0x10] (LoadPre 0x30009678 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (0x30009678 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30009678 6 11 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 4] [] [.reg 11, .rip] :=
    (movzxR32M8Effect_footprint 0x30009678 6 11 (.sib 4 none 0 (.d8 0x10))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30009678 0x44 (by decide) 3 (.sib 4 none 0 (.d8 0x10)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f21 : InstrSpec 0x3000967e [0x44, 0x32, 0x5D, 0x08] (LoadPre 0x3000967e (fun s => AddrMode.addr (.base 5 (.d8 0x8)) s (0x3000967e + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000967e 4 11 (.base 5 (.d8 0x8)))
      [.gpr 11, .gpr 5] [] [.reg 11, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000967e 4 11 (.base 5 (.d8 0x8))).toInstrSpec (xor_r8_m8_rex_effect_step 0x3000967e 0x44 (by decide) 3 (.base 5 (.d8 0x8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f22 : InstrSpec 0x30009682 [0x0F, 0xB6, 0x5C, 0x24, 0x11] (LoadPre 0x30009682 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x11)) s (0x30009682 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30009682 5 3 (.sib 4 none 0 (.d8 0x11)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (movzxR32M8Effect_footprint 0x30009682 5 3 (.sib 4 none 0 (.d8 0x11))).toInstrSpec (movzx_r32_m8_effect_step 0x30009682 3 (.sib 4 none 0 (.d8 0x11)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f23 : InstrSpec 0x30009687 [0x32, 0x5D, 0x09] (LoadPre 0x30009687 (fun s => AddrMode.addr (.base 5 (.d8 0x9)) s (0x30009687 + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x30009687 3 3 (.base 5 (.d8 0x9)))
      [.gpr 3, .gpr 5] [] [.reg 3, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30009687 3 3 (.base 5 (.d8 0x9))).toInstrSpec (xor_r8_m8_effect_step 0x30009687 3 (by decide) (.base 5 (.d8 0x9)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f24 : InstrSpec 0x3000968a [0x48, 0x89, 0xEA] (fun s => s.RIP = 0x3000968a) (movR64R64Effect 0x3000968a 2 5)
      [.gpr 5] [] [.reg 2, .rip] :=
    (movR64R64Effect_footprint 0x3000968a 2 5).toInstrSpec (mov_r64_r64_effect_step 0x3000968a 0x48 0xea (by decide) (by decide)) pre_rip
  have f25 : InstrSpec 0x3000968d [0x0F, 0xB6, 0x6C, 0x24, 0x12] (LoadPre 0x3000968d (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x12)) s (0x3000968d + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x3000968d 5 5 (.sib 4 none 0 (.d8 0x12)))
      [.gpr 4] [] [.reg 5, .rip] :=
    (movzxR32M8Effect_footprint 0x3000968d 5 5 (.sib 4 none 0 (.d8 0x12))).toInstrSpec (movzx_r32_m8_effect_step 0x3000968d 5 (.sib 4 none 0 (.d8 0x12)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f26 : InstrSpec 0x30009692 [0x40, 0x32, 0x6A, 0x0A] (LoadPre 0x30009692 (fun s => AddrMode.addr (.base 2 (.d8 0xa)) s (0x30009692 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30009692 4 5 (.base 2 (.d8 0xa)))
      [.gpr 5, .gpr 2] [] [.reg 5, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30009692 4 5 (.base 2 (.d8 0xa))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30009692 0x40 (by decide) 5 (.base 2 (.d8 0xa)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f27 : InstrSpec 0x30009696 [0x44, 0x0F, 0xB6, 0x74, 0x24, 0x13] (LoadPre 0x30009696 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x13)) s (0x30009696 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30009696 6 14 (.sib 4 none 0 (.d8 0x13)))
      [.gpr 4] [] [.reg 14, .rip] :=
    (movzxR32M8Effect_footprint 0x30009696 6 14 (.sib 4 none 0 (.d8 0x13))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30009696 0x44 (by decide) 6 (.sib 4 none 0 (.d8 0x13)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f28 : InstrSpec 0x3000969c [0x44, 0x32, 0x72, 0x0B] (LoadPre 0x3000969c (fun s => AddrMode.addr (.base 2 (.d8 0xb)) s (0x3000969c + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000969c 4 14 (.base 2 (.d8 0xb)))
      [.gpr 14, .gpr 2] [] [.reg 14, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000969c 4 14 (.base 2 (.d8 0xb))).toInstrSpec (xor_r8_m8_rex_effect_step 0x3000969c 0x44 (by decide) 6 (.base 2 (.d8 0xb)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f29 : InstrSpec 0x300096a0 [0x44, 0x0F, 0xB6, 0x7C, 0x24, 0x14] (LoadPre 0x300096a0 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s (0x300096a0 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300096a0 6 15 (.sib 4 none 0 (.d8 0x14)))
      [.gpr 4] [] [.reg 15, .rip] :=
    (movzxR32M8Effect_footprint 0x300096a0 6 15 (.sib 4 none 0 (.d8 0x14))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300096a0 0x44 (by decide) 7 (.sib 4 none 0 (.d8 0x14)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f30 : InstrSpec 0x300096a6 [0x44, 0x32, 0x7A, 0x0C] (LoadPre 0x300096a6 (fun s => AddrMode.addr (.base 2 (.d8 0xc)) s (0x300096a6 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300096a6 4 15 (.base 2 (.d8 0xc)))
      [.gpr 15, .gpr 2] [] [.reg 15, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300096a6 4 15 (.base 2 (.d8 0xc))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300096a6 0x44 (by decide) 7 (.base 2 (.d8 0xc)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f31 : InstrSpec 0x300096aa [0x44, 0x0F, 0xB6, 0x64, 0x24, 0x15] (LoadPre 0x300096aa (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x15)) s (0x300096aa + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300096aa 6 12 (.sib 4 none 0 (.d8 0x15)))
      [.gpr 4] [] [.reg 12, .rip] :=
    (movzxR32M8Effect_footprint 0x300096aa 6 12 (.sib 4 none 0 (.d8 0x15))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300096aa 0x44 (by decide) 4 (.sib 4 none 0 (.d8 0x15)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f32 : InstrSpec 0x300096b0 [0x44, 0x32, 0x62, 0x0D] (LoadPre 0x300096b0 (fun s => AddrMode.addr (.base 2 (.d8 0xd)) s (0x300096b0 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300096b0 4 12 (.base 2 (.d8 0xd)))
      [.gpr 12, .gpr 2] [] [.reg 12, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300096b0 4 12 (.base 2 (.d8 0xd))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300096b0 0x44 (by decide) 4 (.base 2 (.d8 0xd)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f33 : InstrSpec 0x300096b4 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x16] (LoadPre 0x300096b4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x16)) s (0x300096b4 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300096b4 6 13 (.sib 4 none 0 (.d8 0x16)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x300096b4 6 13 (.sib 4 none 0 (.d8 0x16))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300096b4 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x16)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f34 : InstrSpec 0x300096ba [0x44, 0x32, 0x6A, 0x0E] (LoadPre 0x300096ba (fun s => AddrMode.addr (.base 2 (.d8 0xe)) s (0x300096ba + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300096ba 4 13 (.base 2 (.d8 0xe)))
      [.gpr 13, .gpr 2] [] [.reg 13, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300096ba 4 13 (.base 2 (.d8 0xe))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300096ba 0x44 (by decide) 5 (.base 2 (.d8 0xe)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f35 : InstrSpec 0x300096be [0x0F, 0xB6, 0x4C, 0x24, 0x17] (LoadPre 0x300096be (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x17)) s (0x300096be + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x300096be 5 1 (.sib 4 none 0 (.d8 0x17)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x300096be 5 1 (.sib 4 none 0 (.d8 0x17))).toInstrSpec (movzx_r32_m8_effect_step 0x300096be 1 (.sib 4 none 0 (.d8 0x17)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f36 : InstrSpec 0x300096c3 [0x32, 0x4A, 0x0F] (LoadPre 0x300096c3 (fun s => AddrMode.addr (.base 2 (.d8 0xf)) s (0x300096c3 + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x300096c3 3 1 (.base 2 (.d8 0xf)))
      [.gpr 1, .gpr 2] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300096c3 3 1 (.base 2 (.d8 0xf))).toInstrSpec (xor_r8_m8_effect_step 0x300096c3 1 (by decide) (.base 2 (.d8 0xf)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f37 : InstrSpec 0x300096c6 [0x48, 0x8B, 0x84, 0x24, 0xD8, 0x00, 0x00, 0x00] (LoadPre 0x300096c6 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd8)) s (0x300096c6 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x300096c6 0 (.sib 4 none 0 (.d32 0xd8)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movR64M64Effect_footprint 0x300096c6 0 (.sib 4 none 0 (.d32 0xd8))).toInstrSpec (mov_r64_m64_effect_step 0x300096c6 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0xd8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f38 : InstrSpec 0x300096ce [0x0F, 0xB6, 0xB4, 0x24, 0x80, 0x00, 0x00, 0x00] (LoadPre 0x300096ce (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x300096ce + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300096ce 8 6 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x300096ce 8 6 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (movzx_r32_m8_effect_step 0x300096ce 6 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f39 : InstrSpec 0x300096d6 [0x40, 0x88, 0x30] (StorePre 0x300096d6 3 (fun s => AddrMode.addr (.base 0 .none) s (0x300096d6 + BitVec.ofNat 64 3)) 1) (movM8R8Effect 0x300096d6 3 6 (.base 0 .none))
      [.gpr 6, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x300096d6 3 6 (.base 0 .none)).toInstrSpec (mov_m8_r8_rex_effect_step 0x300096d6 0x40 (by decide) 6 (.base 0 .none) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 89) (RestInside.out (n := 89) f20 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 90) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (7, 75), (8, 79), (9, 83), (10, 87), (11, 89), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000967e) f20 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 91) (RestInside.out (n := 91) f21 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 92) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009682) f21 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 93) (RestInside.out (n := 93) f22 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 94) (ρ' := [(0, 70), (1, 60), (3, 93), (4, 4), (5, 5), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009687) f22 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 95) (RestInside.out (n := 95) f23 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 96) (ρ' := [(0, 70), (1, 60), (3, 95), (4, 4), (5, 5), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000968a) f23 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 97) (RestInside.out (n := 97) f24 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 98) (ρ' := [(0, 70), (1, 60), (2, 97), (3, 95), (4, 4), (5, 5), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000968d) f24 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 99) (RestInside.out (n := 99) f25 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 100) (ρ' := [(0, 70), (1, 60), (2, 97), (3, 95), (4, 4), (5, 99), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009692) f25 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 101) (RestInside.out (n := 101) f26 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 102) (ρ' := [(0, 70), (1, 60), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009696) f26 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 103) (RestInside.out (n := 103) f27 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 104) (ρ' := [(0, 70), (1, 60), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (14, 103), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000969c) f27 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 105) (RestInside.out (n := 105) f28 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 106) (ρ' := [(0, 70), (1, 60), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (14, 105), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300096a0) f28 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 107) (RestInside.out (n := 107) f29 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 108) (ρ' := [(0, 70), (1, 60), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (14, 105), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300096a6) f29 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 109) (RestInside.out (n := 109) f30 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 110) (ρ' := [(0, 70), (1, 60), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300096aa) f30 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 111) (RestInside.out (n := 111) f31 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 112) (ρ' := [(0, 70), (1, 60), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300096b0) f31 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 113) (RestInside.out (n := 113) f32 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 114) (ρ' := [(0, 70), (1, 60), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300096b4) f32 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 115) (RestInside.out (n := 115) f33 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 116) (ρ' := [(0, 70), (1, 60), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 115), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300096ba) f33 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 117) (RestInside.out (n := 117) f34 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 118) (ρ' := [(0, 70), (1, 60), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300096be) f34 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 119) (RestInside.out (n := 119) f35 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 120) (ρ' := [(0, 70), (1, 119), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300096c3) f35 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 121) (RestInside.out (n := 121) f36 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 122) (ρ' := [(0, 70), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300096c6) f36 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 123) (RestInside.out (n := 123) f37 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 124) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300096ce) f37 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 125) (RestInside.out (n := 125) f38 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 126) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 125), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300096d6) f38 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 127) (RestInside.exec (n := 127) (ρ' := [(0, 123), (1, 121), (2, 97), (3, 95), (4, 4), (5, 101), (6, 125), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 113), (13, 117), (14, 105), (15, 109), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300096d9) f39 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l109618_2 code

theorem rest_l109618 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30009618 bytes_l109618) (entryMap (live .l109618))
      61 0x30009618 bytes_l109618 b_l109618 := by
  have f0 : InstrSpec 0x30009618 [0x0F, 0xB6, 0x44, 0x24, 0x08] (LoadPre 0x30009618 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (0x30009618 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30009618 5 0 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movzxR32M8Effect_footprint 0x30009618 5 0 (.sib 4 none 0 (.d8 0x8))).toInstrSpec (movzx_r32_m8_effect_step 0x30009618 0 (.sib 4 none 0 (.d8 0x8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x3000961d [0x0F, 0xB6, 0x4C, 0x24, 0x09] (LoadPre 0x3000961d (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x9)) s (0x3000961d + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x3000961d 5 1 (.sib 4 none 0 (.d8 0x9)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x3000961d 5 1 (.sib 4 none 0 (.d8 0x9))).toInstrSpec (movzx_r32_m8_effect_step 0x3000961d 1 (.sib 4 none 0 (.d8 0x9)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f2 : InstrSpec 0x30009622 [0x32, 0x45, 0x00] (LoadPre 0x30009622 (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s (0x30009622 + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x30009622 3 0 (.base 5 (.d8 0x0)))
      [.gpr 0, .gpr 5] [] [.reg 0, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30009622 3 0 (.base 5 (.d8 0x0))).toInstrSpec (xor_r8_m8_effect_step 0x30009622 0 (by decide) (.base 5 (.d8 0x0)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x30009625 [0x88, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00] (StorePre 0x30009625 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x30009625 + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x30009625 7 0 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009625 7 0 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (mov_m8_r8_effect_step 0x30009625 0 (by decide) (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f4 : InstrSpec 0x3000962c [0x32, 0x4D, 0x01] (LoadPre 0x3000962c (fun s => AddrMode.addr (.base 5 (.d8 0x1)) s (0x3000962c + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x3000962c 3 1 (.base 5 (.d8 0x1)))
      [.gpr 1, .gpr 5] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000962c 3 1 (.base 5 (.d8 0x1))).toInstrSpec (xor_r8_m8_effect_step 0x3000962c 1 (by decide) (.base 5 (.d8 0x1)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x3000962f [0x88, 0x4C, 0x24, 0x78] (StorePre 0x3000962f 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x3000962f + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000962f 4 1 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000962f 4 1 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (mov_m8_r8_effect_step 0x3000962f 1 (by decide) (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f6 : InstrSpec 0x30009633 [0x0F, 0xB6, 0x44, 0x24, 0x0A] (LoadPre 0x30009633 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xa)) s (0x30009633 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30009633 5 0 (.sib 4 none 0 (.d8 0xa)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movzxR32M8Effect_footprint 0x30009633 5 0 (.sib 4 none 0 (.d8 0xa))).toInstrSpec (movzx_r32_m8_effect_step 0x30009633 0 (.sib 4 none 0 (.d8 0xa)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f7 : InstrSpec 0x30009638 [0x32, 0x45, 0x02] (LoadPre 0x30009638 (fun s => AddrMode.addr (.base 5 (.d8 0x2)) s (0x30009638 + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x30009638 3 0 (.base 5 (.d8 0x2)))
      [.gpr 0, .gpr 5] [] [.reg 0, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30009638 3 0 (.base 5 (.d8 0x2))).toInstrSpec (xor_r8_m8_effect_step 0x30009638 0 (by decide) (.base 5 (.d8 0x2)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f8 : InstrSpec 0x3000963b [0x88, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00] (StorePre 0x3000963b 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x3000963b + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x3000963b 7 0 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000963b 7 0 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (mov_m8_r8_effect_step 0x3000963b 0 (by decide) (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f9 : InstrSpec 0x30009642 [0x0F, 0xB6, 0x44, 0x24, 0x0B] (LoadPre 0x30009642 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xb)) s (0x30009642 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30009642 5 0 (.sib 4 none 0 (.d8 0xb)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movzxR32M8Effect_footprint 0x30009642 5 0 (.sib 4 none 0 (.d8 0xb))).toInstrSpec (movzx_r32_m8_effect_step 0x30009642 0 (.sib 4 none 0 (.d8 0xb)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f10 : InstrSpec 0x30009647 [0x32, 0x45, 0x03] (LoadPre 0x30009647 (fun s => AddrMode.addr (.base 5 (.d8 0x3)) s (0x30009647 + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x30009647 3 0 (.base 5 (.d8 0x3)))
      [.gpr 0, .gpr 5] [] [.reg 0, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30009647 3 0 (.base 5 (.d8 0x3))).toInstrSpec (xor_r8_m8_effect_step 0x30009647 0 (by decide) (.base 5 (.d8 0x3)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f11 : InstrSpec 0x3000964a [0x88, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00] (StorePre 0x3000964a 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s (0x3000964a + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x3000964a 7 0 (.sib 4 none 0 (.d32 0x90)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000964a 7 0 (.sib 4 none 0 (.d32 0x90))).toInstrSpec (mov_m8_r8_effect_step 0x3000964a 0 (by decide) (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f12 : InstrSpec 0x30009651 [0x0F, 0xB6, 0x7C, 0x24, 0x0C] (LoadPre 0x30009651 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s (0x30009651 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30009651 5 7 (.sib 4 none 0 (.d8 0xc)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (movzxR32M8Effect_footprint 0x30009651 5 7 (.sib 4 none 0 (.d8 0xc))).toInstrSpec (movzx_r32_m8_effect_step 0x30009651 7 (.sib 4 none 0 (.d8 0xc)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f13 : InstrSpec 0x30009656 [0x40, 0x32, 0x7D, 0x04] (LoadPre 0x30009656 (fun s => AddrMode.addr (.base 5 (.d8 0x4)) s (0x30009656 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30009656 4 7 (.base 5 (.d8 0x4)))
      [.gpr 7, .gpr 5] [] [.reg 7, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30009656 4 7 (.base 5 (.d8 0x4))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30009656 0x40 (by decide) 7 (.base 5 (.d8 0x4)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f14 : InstrSpec 0x3000965a [0x44, 0x0F, 0xB6, 0x44, 0x24, 0x0D] (LoadPre 0x3000965a (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xd)) s (0x3000965a + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x3000965a 6 8 (.sib 4 none 0 (.d8 0xd)))
      [.gpr 4] [] [.reg 8, .rip] :=
    (movzxR32M8Effect_footprint 0x3000965a 6 8 (.sib 4 none 0 (.d8 0xd))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000965a 0x44 (by decide) 0 (.sib 4 none 0 (.d8 0xd)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f15 : InstrSpec 0x30009660 [0x44, 0x32, 0x45, 0x05] (LoadPre 0x30009660 (fun s => AddrMode.addr (.base 5 (.d8 0x5)) s (0x30009660 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30009660 4 8 (.base 5 (.d8 0x5)))
      [.gpr 8, .gpr 5] [] [.reg 8, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30009660 4 8 (.base 5 (.d8 0x5))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30009660 0x44 (by decide) 0 (.base 5 (.d8 0x5)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f16 : InstrSpec 0x30009664 [0x44, 0x0F, 0xB6, 0x4C, 0x24, 0x0E] (LoadPre 0x30009664 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xe)) s (0x30009664 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30009664 6 9 (.sib 4 none 0 (.d8 0xe)))
      [.gpr 4] [] [.reg 9, .rip] :=
    (movzxR32M8Effect_footprint 0x30009664 6 9 (.sib 4 none 0 (.d8 0xe))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30009664 0x44 (by decide) 1 (.sib 4 none 0 (.d8 0xe)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f17 : InstrSpec 0x3000966a [0x44, 0x32, 0x4D, 0x06] (LoadPre 0x3000966a (fun s => AddrMode.addr (.base 5 (.d8 0x6)) s (0x3000966a + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000966a 4 9 (.base 5 (.d8 0x6)))
      [.gpr 9, .gpr 5] [] [.reg 9, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000966a 4 9 (.base 5 (.d8 0x6))).toInstrSpec (xor_r8_m8_rex_effect_step 0x3000966a 0x44 (by decide) 1 (.base 5 (.d8 0x6)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f18 : InstrSpec 0x3000966e [0x44, 0x0F, 0xB6, 0x54, 0x24, 0x0F] (LoadPre 0x3000966e (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xf)) s (0x3000966e + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x3000966e 6 10 (.sib 4 none 0 (.d8 0xf)))
      [.gpr 4] [] [.reg 10, .rip] :=
    (movzxR32M8Effect_footprint 0x3000966e 6 10 (.sib 4 none 0 (.d8 0xf))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000966e 0x44 (by decide) 2 (.sib 4 none 0 (.d8 0xf)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f19 : InstrSpec 0x30009674 [0x44, 0x32, 0x55, 0x07] (LoadPre 0x30009674 (fun s => AddrMode.addr (.base 5 (.d8 0x7)) s (0x30009674 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30009674 4 10 (.base 5 (.d8 0x7)))
      [.gpr 10, .gpr 5] [] [.reg 10, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30009674 4 10 (.base 5 (.d8 0x7))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30009674 0x44 (by decide) 2 (.base 5 (.d8 0x7)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 53), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000961d) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 53), (1, 55), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009622) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(0, 57), (1, 55), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009625) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.exec (n := 59) (ρ' := [(0, 57), (1, 55), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000962c) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 60) (RestInside.out (n := 60) f4 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 61) (ρ' := [(0, 57), (1, 60), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000962f) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 62) (RestInside.exec (n := 62) (ρ' := [(0, 57), (1, 60), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009633) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f6 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(0, 63), (1, 60), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009638) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f7 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 65), (1, 60), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000963b) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.exec (n := 67) (ρ' := [(0, 65), (1, 60), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009642) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 68) (RestInside.out (n := 68) f9 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 69) (ρ' := [(0, 68), (1, 60), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009647) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 70) (RestInside.out (n := 70) f10 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 71) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000964a) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 72) (RestInside.exec (n := 72) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009651) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f12 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (7, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009656) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f13 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (7, 75), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000965a) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f14 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (7, 75), (8, 77), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009660) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f15 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (7, 75), (8, 79), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009664) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.out (n := 81) f16 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 82) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (7, 75), (8, 79), (9, 81), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000966a) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 83) (RestInside.out (n := 83) f17 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 84) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (7, 75), (8, 79), (9, 83), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000966e) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 85) (RestInside.out (n := 85) f18 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 86) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (7, 75), (8, 79), (9, 83), (10, 85), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009674) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 87) (RestInside.out (n := 87) f19 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 88) (ρ' := [(0, 70), (1, 60), (4, 4), (5, 5), (7, 75), (8, 79), (9, 83), (10, 87), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009678) f19 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l109618_1 code

theorem block_l109618 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l109618 :=
  Rest.liftedBlock (rest_l109618 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l109618 x hx)

theorem rest_l109739_3 [Bindings] (code : CodeMap) :
    Rest (n := 153) code lifted (codeRange 0x30009739 bytes_l109739) [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (19, 151), (22, 22), (39, 39), (50, 50), (51, 51)]
      1 0x30009861 bytes_l109739_3 b_l109739_3 := by
  exact Rest.jcc (n := 153) (jcc_rel32_effect_step 0x30009861 4 0xfa) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem rest_l109739_2 [Bindings] (code : CodeMap) :
    Rest (n := 128) code lifted (codeRange 0x30009739 bytes_l109739) [(0, 119), (1, 126), (2, 2), (3, 95), (4, 4), (5, 99), (6, 123), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]
      21 0x30009802 bytes_l109739_2 b_l109739_2 := by
  have f40 : InstrSpec 0x30009802 [0x0F, 0xB6, 0x74, 0x24, 0x78] (LoadPre 0x30009802 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x30009802 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30009802 5 6 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x30009802 5 6 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (movzx_r32_m8_effect_step 0x30009802 6 (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f41 : InstrSpec 0x30009807 [0x40, 0x88, 0x71, 0x11] (StorePre 0x30009807 4 (fun s => AddrMode.addr (.base 1 (.d8 0x11)) s (0x30009807 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30009807 4 6 (.base 1 (.d8 0x11)))
      [.gpr 6, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009807 4 6 (.base 1 (.d8 0x11))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30009807 0x40 (by decide) 6 (.base 1 (.d8 0x11)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f42 : InstrSpec 0x3000980b [0x48, 0x8B, 0x8C, 0x24, 0xD8, 0x00, 0x00, 0x00] (LoadPre 0x3000980b (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd8)) s (0x3000980b + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x3000980b 1 (.sib 4 none 0 (.d32 0xd8)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movR64M64Effect_footprint 0x3000980b 1 (.sib 4 none 0 (.d32 0xd8))).toInstrSpec (mov_r64_m64_effect_step 0x3000980b 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0xd8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f43 : InstrSpec 0x30009813 [0x0F, 0xB6, 0xB4, 0x24, 0x88, 0x00, 0x00, 0x00] (LoadPre 0x30009813 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x30009813 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30009813 8 6 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x30009813 8 6 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (movzx_r32_m8_effect_step 0x30009813 6 (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f44 : InstrSpec 0x3000981b [0x40, 0x88, 0x71, 0x12] (StorePre 0x3000981b 4 (fun s => AddrMode.addr (.base 1 (.d8 0x12)) s (0x3000981b + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000981b 4 6 (.base 1 (.d8 0x12)))
      [.gpr 6, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000981b 4 6 (.base 1 (.d8 0x12))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000981b 0x40 (by decide) 6 (.base 1 (.d8 0x12)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f45 : InstrSpec 0x3000981f [0x0F, 0xB6, 0xB4, 0x24, 0x90, 0x00, 0x00, 0x00] (LoadPre 0x3000981f (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s (0x3000981f + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x3000981f 8 6 (.sib 4 none 0 (.d32 0x90)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x3000981f 8 6 (.sib 4 none 0 (.d32 0x90))).toInstrSpec (movzx_r32_m8_effect_step 0x3000981f 6 (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f46 : InstrSpec 0x30009827 [0x40, 0x88, 0x71, 0x13] (StorePre 0x30009827 4 (fun s => AddrMode.addr (.base 1 (.d8 0x13)) s (0x30009827 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30009827 4 6 (.base 1 (.d8 0x13)))
      [.gpr 6, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009827 4 6 (.base 1 (.d8 0x13))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30009827 0x40 (by decide) 6 (.base 1 (.d8 0x13)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f47 : InstrSpec 0x3000982b [0x40, 0x88, 0x79, 0x14] (StorePre 0x3000982b 4 (fun s => AddrMode.addr (.base 1 (.d8 0x14)) s (0x3000982b + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000982b 4 7 (.base 1 (.d8 0x14)))
      [.gpr 7, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000982b 4 7 (.base 1 (.d8 0x14))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000982b 0x40 (by decide) 7 (.base 1 (.d8 0x14)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f48 : InstrSpec 0x3000982f [0x44, 0x88, 0x41, 0x15] (StorePre 0x3000982f 4 (fun s => AddrMode.addr (.base 1 (.d8 0x15)) s (0x3000982f + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000982f 4 8 (.base 1 (.d8 0x15)))
      [.gpr 8, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000982f 4 8 (.base 1 (.d8 0x15))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000982f 0x44 (by decide) 0 (.base 1 (.d8 0x15)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f49 : InstrSpec 0x30009833 [0x44, 0x88, 0x49, 0x16] (StorePre 0x30009833 4 (fun s => AddrMode.addr (.base 1 (.d8 0x16)) s (0x30009833 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30009833 4 9 (.base 1 (.d8 0x16)))
      [.gpr 9, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009833 4 9 (.base 1 (.d8 0x16))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30009833 0x44 (by decide) 1 (.base 1 (.d8 0x16)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f50 : InstrSpec 0x30009837 [0x44, 0x88, 0x51, 0x17] (StorePre 0x30009837 4 (fun s => AddrMode.addr (.base 1 (.d8 0x17)) s (0x30009837 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30009837 4 10 (.base 1 (.d8 0x17)))
      [.gpr 10, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009837 4 10 (.base 1 (.d8 0x17))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30009837 0x44 (by decide) 2 (.base 1 (.d8 0x17)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f51 : InstrSpec 0x3000983b [0x44, 0x88, 0x59, 0x18] (StorePre 0x3000983b 4 (fun s => AddrMode.addr (.base 1 (.d8 0x18)) s (0x3000983b + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000983b 4 11 (.base 1 (.d8 0x18)))
      [.gpr 11, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000983b 4 11 (.base 1 (.d8 0x18))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000983b 0x44 (by decide) 3 (.base 1 (.d8 0x18)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f52 : InstrSpec 0x3000983f [0x88, 0x59, 0x19] (StorePre 0x3000983f 3 (fun s => AddrMode.addr (.base 1 (.d8 0x19)) s (0x3000983f + BitVec.ofNat 64 3)) 1) (movM8R8Effect 0x3000983f 3 3 (.base 1 (.d8 0x19)))
      [.gpr 3, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000983f 3 3 (.base 1 (.d8 0x19))).toInstrSpec (mov_m8_r8_effect_step 0x3000983f 3 (by decide) (.base 1 (.d8 0x19)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f53 : InstrSpec 0x30009842 [0x40, 0x88, 0x69, 0x1A] (StorePre 0x30009842 4 (fun s => AddrMode.addr (.base 1 (.d8 0x1a)) s (0x30009842 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30009842 4 5 (.base 1 (.d8 0x1a)))
      [.gpr 5, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009842 4 5 (.base 1 (.d8 0x1a))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30009842 0x40 (by decide) 5 (.base 1 (.d8 0x1a)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f54 : InstrSpec 0x30009846 [0x44, 0x88, 0x71, 0x1B] (StorePre 0x30009846 4 (fun s => AddrMode.addr (.base 1 (.d8 0x1b)) s (0x30009846 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30009846 4 14 (.base 1 (.d8 0x1b)))
      [.gpr 14, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009846 4 14 (.base 1 (.d8 0x1b))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30009846 0x44 (by decide) 6 (.base 1 (.d8 0x1b)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f55 : InstrSpec 0x3000984a [0x44, 0x88, 0x79, 0x1C] (StorePre 0x3000984a 4 (fun s => AddrMode.addr (.base 1 (.d8 0x1c)) s (0x3000984a + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000984a 4 15 (.base 1 (.d8 0x1c)))
      [.gpr 15, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000984a 4 15 (.base 1 (.d8 0x1c))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000984a 0x44 (by decide) 7 (.base 1 (.d8 0x1c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f56 : InstrSpec 0x3000984e [0x44, 0x88, 0x61, 0x1D] (StorePre 0x3000984e 4 (fun s => AddrMode.addr (.base 1 (.d8 0x1d)) s (0x3000984e + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000984e 4 12 (.base 1 (.d8 0x1d)))
      [.gpr 12, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000984e 4 12 (.base 1 (.d8 0x1d))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000984e 0x44 (by decide) 4 (.base 1 (.d8 0x1d)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f57 : InstrSpec 0x30009852 [0x44, 0x88, 0x69, 0x1E] (StorePre 0x30009852 4 (fun s => AddrMode.addr (.base 1 (.d8 0x1e)) s (0x30009852 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30009852 4 13 (.base 1 (.d8 0x1e)))
      [.gpr 13, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009852 4 13 (.base 1 (.d8 0x1e))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30009852 0x44 (by decide) 5 (.base 1 (.d8 0x1e)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f58 : InstrSpec 0x30009856 [0x88, 0x41, 0x1F] (StorePre 0x30009856 3 (fun s => AddrMode.addr (.base 1 (.d8 0x1f)) s (0x30009856 + BitVec.ofNat 64 3)) 1) (movM8R8Effect 0x30009856 3 0 (.base 1 (.d8 0x1f)))
      [.gpr 0, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009856 3 0 (.base 1 (.d8 0x1f))).toInstrSpec (mov_m8_r8_effect_step 0x30009856 0 (by decide) (.base 1 (.d8 0x1f)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f59 : InstrSpec 0x30009859 [0x83, 0xBC, 0x24, 0xE8, 0x00, 0x00, 0x00, 0x02] (LoadPre 0x30009859 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe8)) s (0x30009859 + BitVec.ofNat 64 8)) 4) (cmpMImm8Effect 0x30009859 8 32 (.sib 4 none 0 (.d32 0xe8)) 0x2)
      [.gpr 4] [] [.flags, .rip] :=
    (cmpMImm8Effect32_footprint 0x30009859 8 (.sib 4 none 0 (.d32 0xe8)) 0x2).toInstrSpec (cmp_m32_imm8_effect_step 0x30009859 (.sib 4 none 0 (.d32 0xe8)) (by decide) (by decide) (by decide) 0x2) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 128) (RestInside.out (n := 128) f40 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 129) (ρ' := [(0, 119), (1, 126), (2, 2), (3, 95), (4, 4), (5, 99), (6, 128), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009807) f40 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 130) (RestInside.exec (n := 130) (ρ' := [(0, 119), (1, 126), (2, 2), (3, 95), (4, 4), (5, 99), (6, 128), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000980b) f41 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 131) (RestInside.out (n := 131) f42 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 132) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 128), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009813) f42 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 133) (RestInside.out (n := 133) f43 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 134) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 133), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000981b) f43 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 135) (RestInside.exec (n := 135) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 133), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000981f) f44 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 136) (RestInside.out (n := 136) f45 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 137) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009827) f45 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 138) (RestInside.exec (n := 138) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000982b) f46 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 139) (RestInside.exec (n := 139) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000982f) f47 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 140) (RestInside.exec (n := 140) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009833) f48 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 141) (RestInside.exec (n := 141) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009837) f49 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 142) (RestInside.exec (n := 142) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000983b) f50 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 143) (RestInside.exec (n := 143) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000983f) f51 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 144) (RestInside.exec (n := 144) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009842) f52 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 145) (RestInside.exec (n := 145) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009846) f53 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 146) (RestInside.exec (n := 146) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000984a) f54 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 147) (RestInside.exec (n := 147) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000984e) f55 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 148) (RestInside.exec (n := 148) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009852) f56 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 149) (RestInside.exec (n := 149) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009856) f57 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 150) (RestInside.exec (n := 150) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009859) f58 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 151) (RestInside.out (n := 151) f59 (.flag .ZF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 152) (ρ' := [(0, 119), (1, 131), (2, 2), (3, 95), (4, 4), (5, 99), (6, 136), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (19, 151), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009861) f59 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l109739_3 code

theorem rest_l109739_1 [Bindings] (code : CodeMap) :
    Rest (n := 89) code lifted (codeRange 0x30009739 bytes_l109739) [(1, 70), (2, 2), (4, 4), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (22, 22), (39, 39), (50, 50), (51, 51)]
      41 0x3000979b bytes_l109739_1 b_l109739_1 := by
  have f20 : InstrSpec 0x3000979b [0x44, 0x0F, 0xB6, 0x5C, 0x24, 0x20] (LoadPre 0x3000979b (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (0x3000979b + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x3000979b 6 11 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 4] [] [.reg 11, .rip] :=
    (movzxR32M8Effect_footprint 0x3000979b 6 11 (.sib 4 none 0 (.d8 0x20))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000979b 0x44 (by decide) 3 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f21 : InstrSpec 0x300097a1 [0x44, 0x32, 0x5A, 0x18] (LoadPre 0x300097a1 (fun s => AddrMode.addr (.base 2 (.d8 0x18)) s (0x300097a1 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300097a1 4 11 (.base 2 (.d8 0x18)))
      [.gpr 11, .gpr 2] [] [.reg 11, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300097a1 4 11 (.base 2 (.d8 0x18))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300097a1 0x44 (by decide) 3 (.base 2 (.d8 0x18)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f22 : InstrSpec 0x300097a5 [0x0F, 0xB6, 0x5C, 0x24, 0x21] (LoadPre 0x300097a5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x21)) s (0x300097a5 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x300097a5 5 3 (.sib 4 none 0 (.d8 0x21)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (movzxR32M8Effect_footprint 0x300097a5 5 3 (.sib 4 none 0 (.d8 0x21))).toInstrSpec (movzx_r32_m8_effect_step 0x300097a5 3 (.sib 4 none 0 (.d8 0x21)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f23 : InstrSpec 0x300097aa [0x32, 0x5A, 0x19] (LoadPre 0x300097aa (fun s => AddrMode.addr (.base 2 (.d8 0x19)) s (0x300097aa + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x300097aa 3 3 (.base 2 (.d8 0x19)))
      [.gpr 3, .gpr 2] [] [.reg 3, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300097aa 3 3 (.base 2 (.d8 0x19))).toInstrSpec (xor_r8_m8_effect_step 0x300097aa 3 (by decide) (.base 2 (.d8 0x19)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f24 : InstrSpec 0x300097ad [0x0F, 0xB6, 0x6C, 0x24, 0x22] (LoadPre 0x300097ad (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x22)) s (0x300097ad + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x300097ad 5 5 (.sib 4 none 0 (.d8 0x22)))
      [.gpr 4] [] [.reg 5, .rip] :=
    (movzxR32M8Effect_footprint 0x300097ad 5 5 (.sib 4 none 0 (.d8 0x22))).toInstrSpec (movzx_r32_m8_effect_step 0x300097ad 5 (.sib 4 none 0 (.d8 0x22)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f25 : InstrSpec 0x300097b2 [0x40, 0x32, 0x6A, 0x1A] (LoadPre 0x300097b2 (fun s => AddrMode.addr (.base 2 (.d8 0x1a)) s (0x300097b2 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300097b2 4 5 (.base 2 (.d8 0x1a)))
      [.gpr 5, .gpr 2] [] [.reg 5, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300097b2 4 5 (.base 2 (.d8 0x1a))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300097b2 0x40 (by decide) 5 (.base 2 (.d8 0x1a)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f26 : InstrSpec 0x300097b6 [0x44, 0x0F, 0xB6, 0x74, 0x24, 0x23] (LoadPre 0x300097b6 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x23)) s (0x300097b6 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300097b6 6 14 (.sib 4 none 0 (.d8 0x23)))
      [.gpr 4] [] [.reg 14, .rip] :=
    (movzxR32M8Effect_footprint 0x300097b6 6 14 (.sib 4 none 0 (.d8 0x23))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300097b6 0x44 (by decide) 6 (.sib 4 none 0 (.d8 0x23)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f27 : InstrSpec 0x300097bc [0x44, 0x32, 0x72, 0x1B] (LoadPre 0x300097bc (fun s => AddrMode.addr (.base 2 (.d8 0x1b)) s (0x300097bc + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300097bc 4 14 (.base 2 (.d8 0x1b)))
      [.gpr 14, .gpr 2] [] [.reg 14, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300097bc 4 14 (.base 2 (.d8 0x1b))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300097bc 0x44 (by decide) 6 (.base 2 (.d8 0x1b)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f28 : InstrSpec 0x300097c0 [0x44, 0x0F, 0xB6, 0x7C, 0x24, 0x24] (LoadPre 0x300097c0 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x24)) s (0x300097c0 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300097c0 6 15 (.sib 4 none 0 (.d8 0x24)))
      [.gpr 4] [] [.reg 15, .rip] :=
    (movzxR32M8Effect_footprint 0x300097c0 6 15 (.sib 4 none 0 (.d8 0x24))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300097c0 0x44 (by decide) 7 (.sib 4 none 0 (.d8 0x24)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f29 : InstrSpec 0x300097c6 [0x44, 0x32, 0x7A, 0x1C] (LoadPre 0x300097c6 (fun s => AddrMode.addr (.base 2 (.d8 0x1c)) s (0x300097c6 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300097c6 4 15 (.base 2 (.d8 0x1c)))
      [.gpr 15, .gpr 2] [] [.reg 15, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300097c6 4 15 (.base 2 (.d8 0x1c))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300097c6 0x44 (by decide) 7 (.base 2 (.d8 0x1c)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f30 : InstrSpec 0x300097ca [0x44, 0x0F, 0xB6, 0x64, 0x24, 0x25] (LoadPre 0x300097ca (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x25)) s (0x300097ca + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300097ca 6 12 (.sib 4 none 0 (.d8 0x25)))
      [.gpr 4] [] [.reg 12, .rip] :=
    (movzxR32M8Effect_footprint 0x300097ca 6 12 (.sib 4 none 0 (.d8 0x25))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300097ca 0x44 (by decide) 4 (.sib 4 none 0 (.d8 0x25)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f31 : InstrSpec 0x300097d0 [0x44, 0x32, 0x62, 0x1D] (LoadPre 0x300097d0 (fun s => AddrMode.addr (.base 2 (.d8 0x1d)) s (0x300097d0 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300097d0 4 12 (.base 2 (.d8 0x1d)))
      [.gpr 12, .gpr 2] [] [.reg 12, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300097d0 4 12 (.base 2 (.d8 0x1d))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300097d0 0x44 (by decide) 4 (.base 2 (.d8 0x1d)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f32 : InstrSpec 0x300097d4 [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x26] (LoadPre 0x300097d4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x26)) s (0x300097d4 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300097d4 6 13 (.sib 4 none 0 (.d8 0x26)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x300097d4 6 13 (.sib 4 none 0 (.d8 0x26))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300097d4 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x26)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f33 : InstrSpec 0x300097da [0x44, 0x32, 0x6A, 0x1E] (LoadPre 0x300097da (fun s => AddrMode.addr (.base 2 (.d8 0x1e)) s (0x300097da + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300097da 4 13 (.base 2 (.d8 0x1e)))
      [.gpr 13, .gpr 2] [] [.reg 13, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300097da 4 13 (.base 2 (.d8 0x1e))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300097da 0x44 (by decide) 5 (.base 2 (.d8 0x1e)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f34 : InstrSpec 0x300097de [0x0F, 0xB6, 0x44, 0x24, 0x27] (LoadPre 0x300097de (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x27)) s (0x300097de + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x300097de 5 0 (.sib 4 none 0 (.d8 0x27)))
      [.gpr 4] [] [.reg 0, .rip] :=
    (movzxR32M8Effect_footprint 0x300097de 5 0 (.sib 4 none 0 (.d8 0x27))).toInstrSpec (movzx_r32_m8_effect_step 0x300097de 0 (.sib 4 none 0 (.d8 0x27)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f35 : InstrSpec 0x300097e3 [0x32, 0x42, 0x1F] (LoadPre 0x300097e3 (fun s => AddrMode.addr (.base 2 (.d8 0x1f)) s (0x300097e3 + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x300097e3 3 0 (.base 2 (.d8 0x1f)))
      [.gpr 0, .gpr 2] [] [.reg 0, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300097e3 3 0 (.base 2 (.d8 0x1f))).toInstrSpec (xor_r8_m8_effect_step 0x300097e3 0 (by decide) (.base 2 (.d8 0x1f)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f36 : InstrSpec 0x300097e6 [0x48, 0x8B, 0x8C, 0x24, 0xD8, 0x00, 0x00, 0x00] (LoadPre 0x300097e6 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd8)) s (0x300097e6 + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x300097e6 1 (.sib 4 none 0 (.d32 0xd8)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movR64M64Effect_footprint 0x300097e6 1 (.sib 4 none 0 (.d32 0xd8))).toInstrSpec (mov_r64_m64_effect_step 0x300097e6 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0xd8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f37 : InstrSpec 0x300097ee [0x0F, 0xB6, 0xB4, 0x24, 0x80, 0x00, 0x00, 0x00] (LoadPre 0x300097ee (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x300097ee + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x300097ee 8 6 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x300097ee 8 6 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (movzx_r32_m8_effect_step 0x300097ee 6 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f38 : InstrSpec 0x300097f6 [0x40, 0x88, 0x71, 0x10] (StorePre 0x300097f6 4 (fun s => AddrMode.addr (.base 1 (.d8 0x10)) s (0x300097f6 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x300097f6 4 6 (.base 1 (.d8 0x10)))
      [.gpr 6, .gpr 1] [] [.rip] :=
    (movM8R8Effect_footprint 0x300097f6 4 6 (.base 1 (.d8 0x10))).toInstrSpec (mov_m8_r8_rex_effect_step 0x300097f6 0x40 (by decide) 6 (.base 1 (.d8 0x10)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f39 : InstrSpec 0x300097fa [0x48, 0x8B, 0x8C, 0x24, 0xD8, 0x00, 0x00, 0x00] (LoadPre 0x300097fa (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd8)) s (0x300097fa + BitVec.ofNat 64 8)) 8) (movR64M64Effect 0x300097fa 1 (.sib 4 none 0 (.d32 0xd8)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movR64M64Effect_footprint 0x300097fa 1 (.sib 4 none 0 (.d32 0xd8))).toInstrSpec (mov_r64_m64_effect_step 0x300097fa 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0xd8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 89) (RestInside.out (n := 89) f20 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 90) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 89), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300097a1) f20 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 91) (RestInside.out (n := 91) f21 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 92) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300097a5) f21 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 93) (RestInside.out (n := 93) f22 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 94) (ρ' := [(1, 70), (2, 2), (3, 93), (4, 4), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300097aa) f22 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 95) (RestInside.out (n := 95) f23 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 96) (ρ' := [(1, 70), (2, 2), (3, 95), (4, 4), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300097ad) f23 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 97) (RestInside.out (n := 97) f24 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 98) (ρ' := [(1, 70), (2, 2), (3, 95), (4, 4), (5, 97), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300097b2) f24 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 99) (RestInside.out (n := 99) f25 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 100) (ρ' := [(1, 70), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300097b6) f25 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 101) (RestInside.out (n := 101) f26 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 102) (ρ' := [(1, 70), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (14, 101), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300097bc) f26 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 103) (RestInside.out (n := 103) f27 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 104) (ρ' := [(1, 70), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (14, 103), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300097c0) f27 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 105) (RestInside.out (n := 105) f28 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 106) (ρ' := [(1, 70), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (14, 103), (15, 105), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300097c6) f28 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 107) (RestInside.out (n := 107) f29 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 108) (ρ' := [(1, 70), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300097ca) f29 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 109) (RestInside.out (n := 109) f30 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 110) (ρ' := [(1, 70), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 109), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300097d0) f30 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 111) (RestInside.out (n := 111) f31 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 112) (ρ' := [(1, 70), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300097d4) f31 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 113) (RestInside.out (n := 113) f32 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 114) (ρ' := [(1, 70), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 113), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300097da) f32 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 115) (RestInside.out (n := 115) f33 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 116) (ρ' := [(1, 70), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300097de) f33 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 117) (RestInside.out (n := 117) f34 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 118) (ρ' := [(0, 117), (1, 70), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300097e3) f34 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 119) (RestInside.out (n := 119) f35 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 120) (ρ' := [(0, 119), (1, 70), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300097e6) f35 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 121) (RestInside.out (n := 121) f36 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 122) (ρ' := [(0, 119), (1, 121), (2, 2), (3, 95), (4, 4), (5, 99), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300097ee) f36 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 123) (RestInside.out (n := 123) f37 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 124) (ρ' := [(0, 119), (1, 121), (2, 2), (3, 95), (4, 4), (5, 99), (6, 123), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300097f6) f37 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 125) (RestInside.exec (n := 125) (ρ' := [(0, 119), (1, 121), (2, 2), (3, 95), (4, 4), (5, 99), (6, 123), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300097fa) f38 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 126) (RestInside.out (n := 126) f39 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 127) (ρ' := [(0, 119), (1, 126), (2, 2), (3, 95), (4, 4), (5, 99), (6, 123), (7, 75), (8, 79), (9, 83), (10, 87), (11, 91), (12, 111), (13, 115), (14, 103), (15, 107), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009802) f39 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l109739_2 code

theorem rest_l109739 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30009739 bytes_l109739) (entryMap (live .l109739))
      61 0x30009739 bytes_l109739 b_l109739 := by
  have f0 : InstrSpec 0x30009739 [0x0F, 0xB6, 0x4C, 0x24, 0x18] (LoadPre 0x30009739 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (0x30009739 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30009739 5 1 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30009739 5 1 (.sib 4 none 0 (.d8 0x18))).toInstrSpec (movzx_r32_m8_effect_step 0x30009739 1 (.sib 4 none 0 (.d8 0x18)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x3000973e [0x0F, 0xB6, 0x74, 0x24, 0x19] (LoadPre 0x3000973e (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x19)) s (0x3000973e + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x3000973e 5 6 (.sib 4 none 0 (.d8 0x19)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x3000973e 5 6 (.sib 4 none 0 (.d8 0x19))).toInstrSpec (movzx_r32_m8_effect_step 0x3000973e 6 (.sib 4 none 0 (.d8 0x19)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f2 : InstrSpec 0x30009743 [0x32, 0x4A, 0x10] (LoadPre 0x30009743 (fun s => AddrMode.addr (.base 2 (.d8 0x10)) s (0x30009743 + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x30009743 3 1 (.base 2 (.d8 0x10)))
      [.gpr 1, .gpr 2] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30009743 3 1 (.base 2 (.d8 0x10))).toInstrSpec (xor_r8_m8_effect_step 0x30009743 1 (by decide) (.base 2 (.d8 0x10)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x30009746 [0x88, 0x8C, 0x24, 0x80, 0x00, 0x00, 0x00] (StorePre 0x30009746 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x30009746 + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x30009746 7 1 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009746 7 1 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (mov_m8_r8_effect_step 0x30009746 1 (by decide) (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f4 : InstrSpec 0x3000974d [0x40, 0x32, 0x72, 0x11] (LoadPre 0x3000974d (fun s => AddrMode.addr (.base 2 (.d8 0x11)) s (0x3000974d + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000974d 4 6 (.base 2 (.d8 0x11)))
      [.gpr 6, .gpr 2] [] [.reg 6, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000974d 4 6 (.base 2 (.d8 0x11))).toInstrSpec (xor_r8_m8_rex_effect_step 0x3000974d 0x40 (by decide) 6 (.base 2 (.d8 0x11)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x30009751 [0x40, 0x88, 0x74, 0x24, 0x78] (StorePre 0x30009751 5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x30009751 + BitVec.ofNat 64 5)) 1) (movM8R8Effect 0x30009751 5 6 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009751 5 6 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30009751 0x40 (by decide) 6 (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f6 : InstrSpec 0x30009756 [0x0F, 0xB6, 0x4C, 0x24, 0x1A] (LoadPre 0x30009756 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x1a)) s (0x30009756 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30009756 5 1 (.sib 4 none 0 (.d8 0x1a)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30009756 5 1 (.sib 4 none 0 (.d8 0x1a))).toInstrSpec (movzx_r32_m8_effect_step 0x30009756 1 (.sib 4 none 0 (.d8 0x1a)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f7 : InstrSpec 0x3000975b [0x32, 0x4A, 0x12] (LoadPre 0x3000975b (fun s => AddrMode.addr (.base 2 (.d8 0x12)) s (0x3000975b + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x3000975b 3 1 (.base 2 (.d8 0x12)))
      [.gpr 1, .gpr 2] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000975b 3 1 (.base 2 (.d8 0x12))).toInstrSpec (xor_r8_m8_effect_step 0x3000975b 1 (by decide) (.base 2 (.d8 0x12)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f8 : InstrSpec 0x3000975e [0x88, 0x8C, 0x24, 0x88, 0x00, 0x00, 0x00] (StorePre 0x3000975e 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x3000975e + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x3000975e 7 1 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000975e 7 1 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (mov_m8_r8_effect_step 0x3000975e 1 (by decide) (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f9 : InstrSpec 0x30009765 [0x0F, 0xB6, 0x4C, 0x24, 0x1B] (LoadPre 0x30009765 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x1b)) s (0x30009765 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30009765 5 1 (.sib 4 none 0 (.d8 0x1b)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30009765 5 1 (.sib 4 none 0 (.d8 0x1b))).toInstrSpec (movzx_r32_m8_effect_step 0x30009765 1 (.sib 4 none 0 (.d8 0x1b)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f10 : InstrSpec 0x3000976a [0x32, 0x4A, 0x13] (LoadPre 0x3000976a (fun s => AddrMode.addr (.base 2 (.d8 0x13)) s (0x3000976a + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x3000976a 3 1 (.base 2 (.d8 0x13)))
      [.gpr 1, .gpr 2] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000976a 3 1 (.base 2 (.d8 0x13))).toInstrSpec (xor_r8_m8_effect_step 0x3000976a 1 (by decide) (.base 2 (.d8 0x13)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f11 : InstrSpec 0x3000976d [0x88, 0x8C, 0x24, 0x90, 0x00, 0x00, 0x00] (StorePre 0x3000976d 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s (0x3000976d + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x3000976d 7 1 (.sib 4 none 0 (.d32 0x90)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000976d 7 1 (.sib 4 none 0 (.d32 0x90))).toInstrSpec (mov_m8_r8_effect_step 0x3000976d 1 (by decide) (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f12 : InstrSpec 0x30009774 [0x0F, 0xB6, 0x7C, 0x24, 0x1C] (LoadPre 0x30009774 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x1c)) s (0x30009774 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30009774 5 7 (.sib 4 none 0 (.d8 0x1c)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (movzxR32M8Effect_footprint 0x30009774 5 7 (.sib 4 none 0 (.d8 0x1c))).toInstrSpec (movzx_r32_m8_effect_step 0x30009774 7 (.sib 4 none 0 (.d8 0x1c)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f13 : InstrSpec 0x30009779 [0x40, 0x32, 0x7A, 0x14] (LoadPre 0x30009779 (fun s => AddrMode.addr (.base 2 (.d8 0x14)) s (0x30009779 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30009779 4 7 (.base 2 (.d8 0x14)))
      [.gpr 7, .gpr 2] [] [.reg 7, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30009779 4 7 (.base 2 (.d8 0x14))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30009779 0x40 (by decide) 7 (.base 2 (.d8 0x14)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f14 : InstrSpec 0x3000977d [0x44, 0x0F, 0xB6, 0x44, 0x24, 0x1D] (LoadPre 0x3000977d (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x1d)) s (0x3000977d + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x3000977d 6 8 (.sib 4 none 0 (.d8 0x1d)))
      [.gpr 4] [] [.reg 8, .rip] :=
    (movzxR32M8Effect_footprint 0x3000977d 6 8 (.sib 4 none 0 (.d8 0x1d))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x3000977d 0x44 (by decide) 0 (.sib 4 none 0 (.d8 0x1d)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f15 : InstrSpec 0x30009783 [0x44, 0x32, 0x42, 0x15] (LoadPre 0x30009783 (fun s => AddrMode.addr (.base 2 (.d8 0x15)) s (0x30009783 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30009783 4 8 (.base 2 (.d8 0x15)))
      [.gpr 8, .gpr 2] [] [.reg 8, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30009783 4 8 (.base 2 (.d8 0x15))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30009783 0x44 (by decide) 0 (.base 2 (.d8 0x15)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f16 : InstrSpec 0x30009787 [0x44, 0x0F, 0xB6, 0x4C, 0x24, 0x1E] (LoadPre 0x30009787 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x1e)) s (0x30009787 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30009787 6 9 (.sib 4 none 0 (.d8 0x1e)))
      [.gpr 4] [] [.reg 9, .rip] :=
    (movzxR32M8Effect_footprint 0x30009787 6 9 (.sib 4 none 0 (.d8 0x1e))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30009787 0x44 (by decide) 1 (.sib 4 none 0 (.d8 0x1e)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f17 : InstrSpec 0x3000978d [0x44, 0x32, 0x4A, 0x16] (LoadPre 0x3000978d (fun s => AddrMode.addr (.base 2 (.d8 0x16)) s (0x3000978d + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000978d 4 9 (.base 2 (.d8 0x16)))
      [.gpr 9, .gpr 2] [] [.reg 9, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000978d 4 9 (.base 2 (.d8 0x16))).toInstrSpec (xor_r8_m8_rex_effect_step 0x3000978d 0x44 (by decide) 1 (.base 2 (.d8 0x16)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f18 : InstrSpec 0x30009791 [0x44, 0x0F, 0xB6, 0x54, 0x24, 0x1F] (LoadPre 0x30009791 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x1f)) s (0x30009791 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x30009791 6 10 (.sib 4 none 0 (.d8 0x1f)))
      [.gpr 4] [] [.reg 10, .rip] :=
    (movzxR32M8Effect_footprint 0x30009791 6 10 (.sib 4 none 0 (.d8 0x1f))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x30009791 0x44 (by decide) 2 (.sib 4 none 0 (.d8 0x1f)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f19 : InstrSpec 0x30009797 [0x44, 0x32, 0x52, 0x17] (LoadPre 0x30009797 (fun s => AddrMode.addr (.base 2 (.d8 0x17)) s (0x30009797 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30009797 4 10 (.base 2 (.d8 0x17)))
      [.gpr 10, .gpr 2] [] [.reg 10, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30009797 4 10 (.base 2 (.d8 0x17))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30009797 0x44 (by decide) 2 (.base 2 (.d8 0x17)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(1, 53), (2, 2), (4, 4), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000973e) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(1, 53), (2, 2), (4, 4), (6, 55), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009743) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(1, 57), (2, 2), (4, 4), (6, 55), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009746) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.exec (n := 59) (ρ' := [(1, 57), (2, 2), (4, 4), (6, 55), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000974d) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 60) (RestInside.out (n := 60) f4 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 61) (ρ' := [(1, 57), (2, 2), (4, 4), (6, 60), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009751) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 62) (RestInside.exec (n := 62) (ρ' := [(1, 57), (2, 2), (4, 4), (6, 60), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009756) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f6 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(1, 63), (2, 2), (4, 4), (6, 60), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000975b) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f7 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(1, 65), (2, 2), (4, 4), (6, 60), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000975e) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.exec (n := 67) (ρ' := [(1, 65), (2, 2), (4, 4), (6, 60), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009765) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 68) (RestInside.out (n := 68) f9 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 69) (ρ' := [(1, 68), (2, 2), (4, 4), (6, 60), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000976a) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 70) (RestInside.out (n := 70) f10 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 71) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000976d) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 72) (RestInside.exec (n := 72) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009774) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f12 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (7, 73), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009779) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f13 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (7, 75), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000977d) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f14 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (7, 75), (8, 77), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009783) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f15 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (7, 75), (8, 79), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009787) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.out (n := 81) f16 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 82) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (7, 75), (8, 79), (9, 81), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000978d) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 83) (RestInside.out (n := 83) f17 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 84) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (7, 75), (8, 79), (9, 83), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009791) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 85) (RestInside.out (n := 85) f18 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 86) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (7, 75), (8, 79), (9, 83), (10, 85), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009797) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 87) (RestInside.out (n := 87) f19 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 88) (ρ' := [(1, 70), (2, 2), (4, 4), (6, 60), (7, 75), (8, 79), (9, 83), (10, 87), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000979b) f19 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l109739_1 code

theorem block_l109739 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l109739 :=
  Rest.liftedBlock (rest_l109739 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l109739 x hx)

theorem rest_l109867_2 [Bindings] (code : CodeMap) :
    Rest (n := 128) code lifted (codeRange 0x30009867 bytes_l109867) [(0, 55), (1, 120), (2, 125), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]
      15 0x30009924 bytes_l109867_2 b_l109867_2 := by
  have f40 : InstrSpec 0x30009924 [0x0F, 0xB6, 0x94, 0x24, 0x88, 0x00, 0x00, 0x00] (LoadPre 0x30009924 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x30009924 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30009924 8 2 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 4] [] [.reg 2, .rip] :=
    (movzxR32M8Effect_footprint 0x30009924 8 2 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (movzx_r32_m8_effect_step 0x30009924 2 (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f41 : InstrSpec 0x3000992c [0x88, 0x50, 0x22] (StorePre 0x3000992c 3 (fun s => AddrMode.addr (.base 0 (.d8 0x22)) s (0x3000992c + BitVec.ofNat 64 3)) 1) (movM8R8Effect 0x3000992c 3 2 (.base 0 (.d8 0x22)))
      [.gpr 2, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000992c 3 2 (.base 0 (.d8 0x22))).toInstrSpec (mov_m8_r8_effect_step 0x3000992c 2 (by decide) (.base 0 (.d8 0x22)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f42 : InstrSpec 0x3000992f [0x40, 0x88, 0x70, 0x23] (StorePre 0x3000992f 4 (fun s => AddrMode.addr (.base 0 (.d8 0x23)) s (0x3000992f + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000992f 4 6 (.base 0 (.d8 0x23)))
      [.gpr 6, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000992f 4 6 (.base 0 (.d8 0x23))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000992f 0x40 (by decide) 6 (.base 0 (.d8 0x23)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f43 : InstrSpec 0x30009933 [0x40, 0x88, 0x78, 0x24] (StorePre 0x30009933 4 (fun s => AddrMode.addr (.base 0 (.d8 0x24)) s (0x30009933 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30009933 4 7 (.base 0 (.d8 0x24)))
      [.gpr 7, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009933 4 7 (.base 0 (.d8 0x24))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30009933 0x40 (by decide) 7 (.base 0 (.d8 0x24)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f44 : InstrSpec 0x30009937 [0x44, 0x88, 0x40, 0x25] (StorePre 0x30009937 4 (fun s => AddrMode.addr (.base 0 (.d8 0x25)) s (0x30009937 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30009937 4 8 (.base 0 (.d8 0x25)))
      [.gpr 8, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009937 4 8 (.base 0 (.d8 0x25))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30009937 0x44 (by decide) 0 (.base 0 (.d8 0x25)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f45 : InstrSpec 0x3000993b [0x44, 0x88, 0x48, 0x26] (StorePre 0x3000993b 4 (fun s => AddrMode.addr (.base 0 (.d8 0x26)) s (0x3000993b + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000993b 4 9 (.base 0 (.d8 0x26)))
      [.gpr 9, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000993b 4 9 (.base 0 (.d8 0x26))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000993b 0x44 (by decide) 1 (.base 0 (.d8 0x26)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f46 : InstrSpec 0x3000993f [0x44, 0x88, 0x50, 0x27] (StorePre 0x3000993f 4 (fun s => AddrMode.addr (.base 0 (.d8 0x27)) s (0x3000993f + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000993f 4 10 (.base 0 (.d8 0x27)))
      [.gpr 10, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000993f 4 10 (.base 0 (.d8 0x27))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000993f 0x44 (by decide) 2 (.base 0 (.d8 0x27)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f47 : InstrSpec 0x30009943 [0x44, 0x88, 0x58, 0x28] (StorePre 0x30009943 4 (fun s => AddrMode.addr (.base 0 (.d8 0x28)) s (0x30009943 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30009943 4 11 (.base 0 (.d8 0x28)))
      [.gpr 11, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009943 4 11 (.base 0 (.d8 0x28))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30009943 0x44 (by decide) 3 (.base 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f48 : InstrSpec 0x30009947 [0x88, 0x58, 0x29] (StorePre 0x30009947 3 (fun s => AddrMode.addr (.base 0 (.d8 0x29)) s (0x30009947 + BitVec.ofNat 64 3)) 1) (movM8R8Effect 0x30009947 3 3 (.base 0 (.d8 0x29)))
      [.gpr 3, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009947 3 3 (.base 0 (.d8 0x29))).toInstrSpec (mov_m8_r8_effect_step 0x30009947 3 (by decide) (.base 0 (.d8 0x29)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f49 : InstrSpec 0x3000994a [0x40, 0x88, 0x68, 0x2A] (StorePre 0x3000994a 4 (fun s => AddrMode.addr (.base 0 (.d8 0x2a)) s (0x3000994a + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000994a 4 5 (.base 0 (.d8 0x2a)))
      [.gpr 5, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000994a 4 5 (.base 0 (.d8 0x2a))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000994a 0x40 (by decide) 5 (.base 0 (.d8 0x2a)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f50 : InstrSpec 0x3000994e [0x44, 0x88, 0x70, 0x2B] (StorePre 0x3000994e 4 (fun s => AddrMode.addr (.base 0 (.d8 0x2b)) s (0x3000994e + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000994e 4 14 (.base 0 (.d8 0x2b)))
      [.gpr 14, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000994e 4 14 (.base 0 (.d8 0x2b))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000994e 0x44 (by decide) 6 (.base 0 (.d8 0x2b)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f51 : InstrSpec 0x30009952 [0x44, 0x88, 0x78, 0x2C] (StorePre 0x30009952 4 (fun s => AddrMode.addr (.base 0 (.d8 0x2c)) s (0x30009952 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30009952 4 15 (.base 0 (.d8 0x2c)))
      [.gpr 15, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009952 4 15 (.base 0 (.d8 0x2c))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30009952 0x44 (by decide) 7 (.base 0 (.d8 0x2c)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f52 : InstrSpec 0x30009956 [0x44, 0x88, 0x60, 0x2D] (StorePre 0x30009956 4 (fun s => AddrMode.addr (.base 0 (.d8 0x2d)) s (0x30009956 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30009956 4 12 (.base 0 (.d8 0x2d)))
      [.gpr 12, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009956 4 12 (.base 0 (.d8 0x2d))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30009956 0x44 (by decide) 4 (.base 0 (.d8 0x2d)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f53 : InstrSpec 0x3000995a [0x44, 0x88, 0x68, 0x2E] (StorePre 0x3000995a 4 (fun s => AddrMode.addr (.base 0 (.d8 0x2e)) s (0x3000995a + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x3000995a 4 13 (.base 0 (.d8 0x2e)))
      [.gpr 13, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000995a 4 13 (.base 0 (.d8 0x2e))).toInstrSpec (mov_m8_r8_rex_effect_step 0x3000995a 0x44 (by decide) 5 (.base 0 (.d8 0x2e)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f54 : InstrSpec 0x3000995e [0x88, 0x48, 0x2F] (StorePre 0x3000995e 3 (fun s => AddrMode.addr (.base 0 (.d8 0x2f)) s (0x3000995e + BitVec.ofNat 64 3)) 1) (movM8R8Effect 0x3000995e 3 1 (.base 0 (.d8 0x2f)))
      [.gpr 1, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000995e 3 1 (.base 0 (.d8 0x2f))).toInstrSpec (mov_m8_r8_effect_step 0x3000995e 1 (by decide) (.base 0 (.d8 0x2f)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 128) (RestInside.out (n := 128) f40 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 129) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000992c) f40 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 130) (RestInside.exec (n := 130) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000992f) f41 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 131) (RestInside.exec (n := 131) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009933) f42 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 132) (RestInside.exec (n := 132) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009937) f43 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 133) (RestInside.exec (n := 133) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000993b) f44 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 134) (RestInside.exec (n := 134) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000993f) f45 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 135) (RestInside.exec (n := 135) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009943) f46 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 136) (RestInside.exec (n := 136) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009947) f47 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 137) (RestInside.exec (n := 137) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000994a) f48 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 138) (RestInside.exec (n := 138) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000994e) f49 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 139) (RestInside.exec (n := 139) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009952) f50 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 140) (RestInside.exec (n := 140) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009956) f51 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 141) (RestInside.exec (n := 141) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000995a) f52 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 142) (RestInside.exec (n := 142) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000995e) f53 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 143) (RestInside.exec (n := 143) (ρ' := [(0, 55), (1, 120), (2, 128), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009961) f54 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact Rest.br (n := 144) (by decide) rfl

theorem rest_l109867_1 [Bindings] (code : CodeMap) :
    Rest (n := 90) code lifted (codeRange 0x30009867 bytes_l109867) [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (22, 22), (39, 39), (50, 50), (51, 51)]
      35 0x300098c6 bytes_l109867_1 b_l109867_1 := by
  have f20 : InstrSpec 0x300098c6 [0x44, 0x0F, 0xB6, 0x5C, 0x24, 0x30] (LoadPre 0x300098c6 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (0x300098c6 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300098c6 6 11 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 4] [] [.reg 11, .rip] :=
    (movzxR32M8Effect_footprint 0x300098c6 6 11 (.sib 4 none 0 (.d8 0x30))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300098c6 0x44 (by decide) 3 (.sib 4 none 0 (.d8 0x30)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f21 : InstrSpec 0x300098cc [0x44, 0x32, 0x5A, 0x28] (LoadPre 0x300098cc (fun s => AddrMode.addr (.base 2 (.d8 0x28)) s (0x300098cc + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300098cc 4 11 (.base 2 (.d8 0x28)))
      [.gpr 11, .gpr 2] [] [.reg 11, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300098cc 4 11 (.base 2 (.d8 0x28))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300098cc 0x44 (by decide) 3 (.base 2 (.d8 0x28)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f22 : InstrSpec 0x300098d0 [0x0F, 0xB6, 0x5C, 0x24, 0x31] (LoadPre 0x300098d0 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x31)) s (0x300098d0 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x300098d0 5 3 (.sib 4 none 0 (.d8 0x31)))
      [.gpr 4] [] [.reg 3, .rip] :=
    (movzxR32M8Effect_footprint 0x300098d0 5 3 (.sib 4 none 0 (.d8 0x31))).toInstrSpec (movzx_r32_m8_effect_step 0x300098d0 3 (.sib 4 none 0 (.d8 0x31)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f23 : InstrSpec 0x300098d5 [0x32, 0x5A, 0x29] (LoadPre 0x300098d5 (fun s => AddrMode.addr (.base 2 (.d8 0x29)) s (0x300098d5 + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x300098d5 3 3 (.base 2 (.d8 0x29)))
      [.gpr 3, .gpr 2] [] [.reg 3, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300098d5 3 3 (.base 2 (.d8 0x29))).toInstrSpec (xor_r8_m8_effect_step 0x300098d5 3 (by decide) (.base 2 (.d8 0x29)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f24 : InstrSpec 0x300098d8 [0x0F, 0xB6, 0x6C, 0x24, 0x32] (LoadPre 0x300098d8 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x32)) s (0x300098d8 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x300098d8 5 5 (.sib 4 none 0 (.d8 0x32)))
      [.gpr 4] [] [.reg 5, .rip] :=
    (movzxR32M8Effect_footprint 0x300098d8 5 5 (.sib 4 none 0 (.d8 0x32))).toInstrSpec (movzx_r32_m8_effect_step 0x300098d8 5 (.sib 4 none 0 (.d8 0x32)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f25 : InstrSpec 0x300098dd [0x40, 0x32, 0x6A, 0x2A] (LoadPre 0x300098dd (fun s => AddrMode.addr (.base 2 (.d8 0x2a)) s (0x300098dd + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300098dd 4 5 (.base 2 (.d8 0x2a)))
      [.gpr 5, .gpr 2] [] [.reg 5, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300098dd 4 5 (.base 2 (.d8 0x2a))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300098dd 0x40 (by decide) 5 (.base 2 (.d8 0x2a)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f26 : InstrSpec 0x300098e1 [0x44, 0x0F, 0xB6, 0x74, 0x24, 0x33] (LoadPre 0x300098e1 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x33)) s (0x300098e1 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300098e1 6 14 (.sib 4 none 0 (.d8 0x33)))
      [.gpr 4] [] [.reg 14, .rip] :=
    (movzxR32M8Effect_footprint 0x300098e1 6 14 (.sib 4 none 0 (.d8 0x33))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300098e1 0x44 (by decide) 6 (.sib 4 none 0 (.d8 0x33)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f27 : InstrSpec 0x300098e7 [0x44, 0x32, 0x72, 0x2B] (LoadPre 0x300098e7 (fun s => AddrMode.addr (.base 2 (.d8 0x2b)) s (0x300098e7 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300098e7 4 14 (.base 2 (.d8 0x2b)))
      [.gpr 14, .gpr 2] [] [.reg 14, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300098e7 4 14 (.base 2 (.d8 0x2b))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300098e7 0x44 (by decide) 6 (.base 2 (.d8 0x2b)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f28 : InstrSpec 0x300098eb [0x44, 0x0F, 0xB6, 0x7C, 0x24, 0x34] (LoadPre 0x300098eb (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x34)) s (0x300098eb + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300098eb 6 15 (.sib 4 none 0 (.d8 0x34)))
      [.gpr 4] [] [.reg 15, .rip] :=
    (movzxR32M8Effect_footprint 0x300098eb 6 15 (.sib 4 none 0 (.d8 0x34))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300098eb 0x44 (by decide) 7 (.sib 4 none 0 (.d8 0x34)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f29 : InstrSpec 0x300098f1 [0x44, 0x32, 0x7A, 0x2C] (LoadPre 0x300098f1 (fun s => AddrMode.addr (.base 2 (.d8 0x2c)) s (0x300098f1 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300098f1 4 15 (.base 2 (.d8 0x2c)))
      [.gpr 15, .gpr 2] [] [.reg 15, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300098f1 4 15 (.base 2 (.d8 0x2c))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300098f1 0x44 (by decide) 7 (.base 2 (.d8 0x2c)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f30 : InstrSpec 0x300098f5 [0x44, 0x0F, 0xB6, 0x64, 0x24, 0x35] (LoadPre 0x300098f5 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x35)) s (0x300098f5 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300098f5 6 12 (.sib 4 none 0 (.d8 0x35)))
      [.gpr 4] [] [.reg 12, .rip] :=
    (movzxR32M8Effect_footprint 0x300098f5 6 12 (.sib 4 none 0 (.d8 0x35))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300098f5 0x44 (by decide) 4 (.sib 4 none 0 (.d8 0x35)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f31 : InstrSpec 0x300098fb [0x44, 0x32, 0x62, 0x2D] (LoadPre 0x300098fb (fun s => AddrMode.addr (.base 2 (.d8 0x2d)) s (0x300098fb + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300098fb 4 12 (.base 2 (.d8 0x2d)))
      [.gpr 12, .gpr 2] [] [.reg 12, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300098fb 4 12 (.base 2 (.d8 0x2d))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300098fb 0x44 (by decide) 4 (.base 2 (.d8 0x2d)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f32 : InstrSpec 0x300098ff [0x44, 0x0F, 0xB6, 0x6C, 0x24, 0x36] (LoadPre 0x300098ff (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x36)) s (0x300098ff + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300098ff 6 13 (.sib 4 none 0 (.d8 0x36)))
      [.gpr 4] [] [.reg 13, .rip] :=
    (movzxR32M8Effect_footprint 0x300098ff 6 13 (.sib 4 none 0 (.d8 0x36))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300098ff 0x44 (by decide) 5 (.sib 4 none 0 (.d8 0x36)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f33 : InstrSpec 0x30009905 [0x44, 0x32, 0x6A, 0x2E] (LoadPre 0x30009905 (fun s => AddrMode.addr (.base 2 (.d8 0x2e)) s (0x30009905 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30009905 4 13 (.base 2 (.d8 0x2e)))
      [.gpr 13, .gpr 2] [] [.reg 13, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30009905 4 13 (.base 2 (.d8 0x2e))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30009905 0x44 (by decide) 5 (.base 2 (.d8 0x2e)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f34 : InstrSpec 0x30009909 [0x0F, 0xB6, 0x4C, 0x24, 0x37] (LoadPre 0x30009909 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x37)) s (0x30009909 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30009909 5 1 (.sib 4 none 0 (.d8 0x37)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30009909 5 1 (.sib 4 none 0 (.d8 0x37))).toInstrSpec (movzx_r32_m8_effect_step 0x30009909 1 (.sib 4 none 0 (.d8 0x37)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f35 : InstrSpec 0x3000990e [0x32, 0x4A, 0x2F] (LoadPre 0x3000990e (fun s => AddrMode.addr (.base 2 (.d8 0x2f)) s (0x3000990e + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x3000990e 3 1 (.base 2 (.d8 0x2f)))
      [.gpr 1, .gpr 2] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000990e 3 1 (.base 2 (.d8 0x2f))).toInstrSpec (xor_r8_m8_effect_step 0x3000990e 1 (by decide) (.base 2 (.d8 0x2f)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f36 : InstrSpec 0x30009911 [0x0F, 0xB6, 0x94, 0x24, 0x80, 0x00, 0x00, 0x00] (LoadPre 0x30009911 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x30009911 + BitVec.ofNat 64 8)) 1) (movzxR32M8Effect 0x30009911 8 2 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 4] [] [.reg 2, .rip] :=
    (movzxR32M8Effect_footprint 0x30009911 8 2 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (movzx_r32_m8_effect_step 0x30009911 2 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f37 : InstrSpec 0x30009919 [0x88, 0x50, 0x20] (StorePre 0x30009919 3 (fun s => AddrMode.addr (.base 0 (.d8 0x20)) s (0x30009919 + BitVec.ofNat 64 3)) 1) (movM8R8Effect 0x30009919 3 2 (.base 0 (.d8 0x20)))
      [.gpr 2, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009919 3 2 (.base 0 (.d8 0x20))).toInstrSpec (mov_m8_r8_effect_step 0x30009919 2 (by decide) (.base 0 (.d8 0x20)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f38 : InstrSpec 0x3000991c [0x0F, 0xB6, 0x54, 0x24, 0x78] (LoadPre 0x3000991c (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x3000991c + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x3000991c 5 2 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 4] [] [.reg 2, .rip] :=
    (movzxR32M8Effect_footprint 0x3000991c 5 2 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (movzx_r32_m8_effect_step 0x3000991c 2 (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f39 : InstrSpec 0x30009921 [0x88, 0x50, 0x21] (StorePre 0x30009921 3 (fun s => AddrMode.addr (.base 0 (.d8 0x21)) s (0x30009921 + BitVec.ofNat 64 3)) 1) (movM8R8Effect 0x30009921 3 2 (.base 0 (.d8 0x21)))
      [.gpr 2, .gpr 0] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009921 3 2 (.base 0 (.d8 0x21))).toInstrSpec (mov_m8_r8_effect_step 0x30009921 2 (by decide) (.base 0 (.d8 0x21)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  refine Rest.ofInside (n := 90) (RestInside.out (n := 90) f20 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 91) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 90), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300098cc) f20 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 92) (RestInside.out (n := 92) f21 (.reg (.gpr 11)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 93) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300098d0) f21 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 94) (RestInside.out (n := 94) f22 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 95) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 94), (4, 4), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300098d5) f22 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 96) (RestInside.out (n := 96) f23 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 97) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 96), (4, 4), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300098d8) f23 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 98) (RestInside.out (n := 98) f24 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 99) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 96), (4, 4), (5, 98), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300098dd) f24 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 100) (RestInside.out (n := 100) f25 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 101) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300098e1) f25 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 102) (RestInside.out (n := 102) f26 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 103) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (14, 102), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300098e7) f26 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 104) (RestInside.out (n := 104) f27 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 105) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (14, 104), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300098eb) f27 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 106) (RestInside.out (n := 106) f28 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 107) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (14, 104), (15, 106), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300098f1) f28 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 108) (RestInside.out (n := 108) f29 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 109) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300098f5) f29 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 110) (RestInside.out (n := 110) f30 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 111) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 110), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300098fb) f30 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 112) (RestInside.out (n := 112) f31 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 113) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300098ff) f31 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 114) (RestInside.out (n := 114) f32 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 115) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 114), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009905) f32 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 116) (RestInside.out (n := 116) f33 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 117) (ρ' := [(0, 55), (1, 67), (2, 2), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009909) f33 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 118) (RestInside.out (n := 118) f34 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 119) (ρ' := [(0, 55), (1, 118), (2, 2), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000990e) f34 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 120) (RestInside.out (n := 120) f35 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 121) (ρ' := [(0, 55), (1, 120), (2, 2), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009911) f35 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 122) (RestInside.out (n := 122) f36 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 123) (ρ' := [(0, 55), (1, 120), (2, 122), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009919) f36 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 124) (RestInside.exec (n := 124) (ρ' := [(0, 55), (1, 120), (2, 122), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000991c) f37 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 125) (RestInside.out (n := 125) f38 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 126) (ρ' := [(0, 55), (1, 120), (2, 125), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009921) f38 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 127) (RestInside.exec (n := 127) (ρ' := [(0, 55), (1, 120), (2, 125), (3, 96), (4, 4), (5, 100), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (11, 92), (12, 112), (13, 116), (14, 104), (15, 108), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009924) f39 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact rest_l109867_2 code

theorem rest_l109867 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30009867 bytes_l109867) (entryMap (live .l109867))
      55 0x30009867 bytes_l109867 b_l109867 := by
  have f0 : InstrSpec 0x30009867 [0x0F, 0xB6, 0x74, 0x24, 0x28] (LoadPre 0x30009867 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (0x30009867 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30009867 5 6 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x30009867 5 6 (.sib 4 none 0 (.d8 0x28))).toInstrSpec (movzx_r32_m8_effect_step 0x30009867 6 (.sib 4 none 0 (.d8 0x28)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x3000986c [0x48, 0x89, 0xC8] (fun s => s.RIP = 0x3000986c) (movR64R64Effect 0x3000986c 0 1)
      [.gpr 1] [] [.reg 0, .rip] :=
    (movR64R64Effect_footprint 0x3000986c 0 1).toInstrSpec (mov_r64_r64_effect_step 0x3000986c 0x48 0xc8 (by decide) (by decide)) pre_rip
  have f2 : InstrSpec 0x3000986f [0x0F, 0xB6, 0x4C, 0x24, 0x29] (LoadPre 0x3000986f (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x29)) s (0x3000986f + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x3000986f 5 1 (.sib 4 none 0 (.d8 0x29)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x3000986f 5 1 (.sib 4 none 0 (.d8 0x29))).toInstrSpec (movzx_r32_m8_effect_step 0x3000986f 1 (.sib 4 none 0 (.d8 0x29)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f3 : InstrSpec 0x30009874 [0x40, 0x32, 0x72, 0x20] (LoadPre 0x30009874 (fun s => AddrMode.addr (.base 2 (.d8 0x20)) s (0x30009874 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x30009874 4 6 (.base 2 (.d8 0x20)))
      [.gpr 6, .gpr 2] [] [.reg 6, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30009874 4 6 (.base 2 (.d8 0x20))).toInstrSpec (xor_r8_m8_rex_effect_step 0x30009874 0x40 (by decide) 6 (.base 2 (.d8 0x20)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f4 : InstrSpec 0x30009878 [0x40, 0x88, 0xB4, 0x24, 0x80, 0x00, 0x00, 0x00] (StorePre 0x30009878 8 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s (0x30009878 + BitVec.ofNat 64 8)) 1) (movM8R8Effect 0x30009878 8 6 (.sib 4 none 0 (.d32 0x80)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009878 8 6 (.sib 4 none 0 (.d32 0x80))).toInstrSpec (mov_m8_r8_rex_effect_step 0x30009878 0x40 (by decide) 6 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f5 : InstrSpec 0x30009880 [0x32, 0x4A, 0x21] (LoadPre 0x30009880 (fun s => AddrMode.addr (.base 2 (.d8 0x21)) s (0x30009880 + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x30009880 3 1 (.base 2 (.d8 0x21)))
      [.gpr 1, .gpr 2] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x30009880 3 1 (.base 2 (.d8 0x21))).toInstrSpec (xor_r8_m8_effect_step 0x30009880 1 (by decide) (.base 2 (.d8 0x21)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f6 : InstrSpec 0x30009883 [0x88, 0x4C, 0x24, 0x78] (StorePre 0x30009883 4 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s (0x30009883 + BitVec.ofNat 64 4)) 1) (movM8R8Effect 0x30009883 4 1 (.sib 4 none 0 (.d8 0x78)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x30009883 4 1 (.sib 4 none 0 (.d8 0x78))).toInstrSpec (mov_m8_r8_effect_step 0x30009883 1 (by decide) (.sib 4 none 0 (.d8 0x78)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f7 : InstrSpec 0x30009887 [0x0F, 0xB6, 0x4C, 0x24, 0x2A] (LoadPre 0x30009887 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2a)) s (0x30009887 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30009887 5 1 (.sib 4 none 0 (.d8 0x2a)))
      [.gpr 4] [] [.reg 1, .rip] :=
    (movzxR32M8Effect_footprint 0x30009887 5 1 (.sib 4 none 0 (.d8 0x2a))).toInstrSpec (movzx_r32_m8_effect_step 0x30009887 1 (.sib 4 none 0 (.d8 0x2a)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f8 : InstrSpec 0x3000988c [0x32, 0x4A, 0x22] (LoadPre 0x3000988c (fun s => AddrMode.addr (.base 2 (.d8 0x22)) s (0x3000988c + BitVec.ofNat 64 3)) 1) (xorR8M8Effect 0x3000988c 3 1 (.base 2 (.d8 0x22)))
      [.gpr 1, .gpr 2] [] [.reg 1, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000988c 3 1 (.base 2 (.d8 0x22))).toInstrSpec (xor_r8_m8_effect_step 0x3000988c 1 (by decide) (.base 2 (.d8 0x22)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f9 : InstrSpec 0x3000988f [0x88, 0x8C, 0x24, 0x88, 0x00, 0x00, 0x00] (StorePre 0x3000988f 7 (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (0x3000988f + BitVec.ofNat 64 7)) 1) (movM8R8Effect 0x3000988f 7 1 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    (movM8R8Effect_footprint 0x3000988f 7 1 (.sib 4 none 0 (.d32 0x88))).toInstrSpec (mov_m8_r8_effect_step 0x3000988f 1 (by decide) (.sib 4 none 0 (.d32 0x88)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f10 : InstrSpec 0x30009896 [0x0F, 0xB6, 0x74, 0x24, 0x2B] (LoadPre 0x30009896 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2b)) s (0x30009896 + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x30009896 5 6 (.sib 4 none 0 (.d8 0x2b)))
      [.gpr 4] [] [.reg 6, .rip] :=
    (movzxR32M8Effect_footprint 0x30009896 5 6 (.sib 4 none 0 (.d8 0x2b))).toInstrSpec (movzx_r32_m8_effect_step 0x30009896 6 (.sib 4 none 0 (.d8 0x2b)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f11 : InstrSpec 0x3000989b [0x40, 0x32, 0x72, 0x23] (LoadPre 0x3000989b (fun s => AddrMode.addr (.base 2 (.d8 0x23)) s (0x3000989b + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x3000989b 4 6 (.base 2 (.d8 0x23)))
      [.gpr 6, .gpr 2] [] [.reg 6, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x3000989b 4 6 (.base 2 (.d8 0x23))).toInstrSpec (xor_r8_m8_rex_effect_step 0x3000989b 0x40 (by decide) 6 (.base 2 (.d8 0x23)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f12 : InstrSpec 0x3000989f [0x0F, 0xB6, 0x7C, 0x24, 0x2C] (LoadPre 0x3000989f (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s (0x3000989f + BitVec.ofNat 64 5)) 1) (movzxR32M8Effect 0x3000989f 5 7 (.sib 4 none 0 (.d8 0x2c)))
      [.gpr 4] [] [.reg 7, .rip] :=
    (movzxR32M8Effect_footprint 0x3000989f 5 7 (.sib 4 none 0 (.d8 0x2c))).toInstrSpec (movzx_r32_m8_effect_step 0x3000989f 7 (.sib 4 none 0 (.d8 0x2c)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f13 : InstrSpec 0x300098a4 [0x40, 0x32, 0x7A, 0x24] (LoadPre 0x300098a4 (fun s => AddrMode.addr (.base 2 (.d8 0x24)) s (0x300098a4 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300098a4 4 7 (.base 2 (.d8 0x24)))
      [.gpr 7, .gpr 2] [] [.reg 7, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300098a4 4 7 (.base 2 (.d8 0x24))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300098a4 0x40 (by decide) 7 (.base 2 (.d8 0x24)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f14 : InstrSpec 0x300098a8 [0x44, 0x0F, 0xB6, 0x44, 0x24, 0x2D] (LoadPre 0x300098a8 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2d)) s (0x300098a8 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300098a8 6 8 (.sib 4 none 0 (.d8 0x2d)))
      [.gpr 4] [] [.reg 8, .rip] :=
    (movzxR32M8Effect_footprint 0x300098a8 6 8 (.sib 4 none 0 (.d8 0x2d))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300098a8 0x44 (by decide) 0 (.sib 4 none 0 (.d8 0x2d)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f15 : InstrSpec 0x300098ae [0x44, 0x32, 0x42, 0x25] (LoadPre 0x300098ae (fun s => AddrMode.addr (.base 2 (.d8 0x25)) s (0x300098ae + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300098ae 4 8 (.base 2 (.d8 0x25)))
      [.gpr 8, .gpr 2] [] [.reg 8, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300098ae 4 8 (.base 2 (.d8 0x25))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300098ae 0x44 (by decide) 0 (.base 2 (.d8 0x25)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f16 : InstrSpec 0x300098b2 [0x44, 0x0F, 0xB6, 0x4C, 0x24, 0x2E] (LoadPre 0x300098b2 (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2e)) s (0x300098b2 + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300098b2 6 9 (.sib 4 none 0 (.d8 0x2e)))
      [.gpr 4] [] [.reg 9, .rip] :=
    (movzxR32M8Effect_footprint 0x300098b2 6 9 (.sib 4 none 0 (.d8 0x2e))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300098b2 0x44 (by decide) 1 (.sib 4 none 0 (.d8 0x2e)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f17 : InstrSpec 0x300098b8 [0x44, 0x32, 0x4A, 0x26] (LoadPre 0x300098b8 (fun s => AddrMode.addr (.base 2 (.d8 0x26)) s (0x300098b8 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300098b8 4 9 (.base 2 (.d8 0x26)))
      [.gpr 9, .gpr 2] [] [.reg 9, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300098b8 4 9 (.base 2 (.d8 0x26))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300098b8 0x44 (by decide) 1 (.base 2 (.d8 0x26)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f18 : InstrSpec 0x300098bc [0x44, 0x0F, 0xB6, 0x54, 0x24, 0x2F] (LoadPre 0x300098bc (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2f)) s (0x300098bc + BitVec.ofNat 64 6)) 1) (movzxR32M8Effect 0x300098bc 6 10 (.sib 4 none 0 (.d8 0x2f)))
      [.gpr 4] [] [.reg 10, .rip] :=
    (movzxR32M8Effect_footprint 0x300098bc 6 10 (.sib 4 none 0 (.d8 0x2f))).toInstrSpec (movzx_r32_m8_rex_effect_step 0x300098bc 0x44 (by decide) 2 (.sib 4 none 0 (.d8 0x2f)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f19 : InstrSpec 0x300098c2 [0x44, 0x32, 0x52, 0x27] (LoadPre 0x300098c2 (fun s => AddrMode.addr (.base 2 (.d8 0x27)) s (0x300098c2 + BitVec.ofNat 64 4)) 1) (xorR8M8Effect 0x300098c2 4 10 (.base 2 (.d8 0x27)))
      [.gpr 10, .gpr 2] [] [.reg 10, .flags, .rip] :=
    (xorR8M8Effect_footprint 0x300098c2 4 10 (.base 2 (.d8 0x27))).toInstrSpec (xor_r8_m8_rex_effect_step 0x300098c2 0x44 (by decide) 2 (.base 2 (.d8 0x27)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(1, 1), (2, 2), (4, 4), (6, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000986c) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 55), (1, 1), (2, 2), (4, 4), (6, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000986f) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(0, 55), (1, 57), (2, 2), (4, 4), (6, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009874) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 55), (1, 57), (2, 2), (4, 4), (6, 59), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009878) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.exec (n := 61) (ρ' := [(0, 55), (1, 57), (2, 2), (4, 4), (6, 59), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009880) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 62) (RestInside.out (n := 62) f5 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 63) (ρ' := [(0, 55), (1, 62), (2, 2), (4, 4), (6, 59), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009883) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 64) (RestInside.exec (n := 64) (ρ' := [(0, 55), (1, 62), (2, 2), (4, 4), (6, 59), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009887) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f7 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 55), (1, 65), (2, 2), (4, 4), (6, 59), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000988c) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f8 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 68) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 59), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000988f) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 69) (RestInside.exec (n := 69) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 59), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009896) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 70) (RestInside.out (n := 70) f10 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 71) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 70), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000989b) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 72) (RestInside.out (n := 72) f11 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 73) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000989f) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 74) (RestInside.out (n := 74) f12 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 75) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (7, 74), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300098a4) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 76) (RestInside.out (n := 76) f13 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 77) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (7, 76), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300098a8) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 78) (RestInside.out (n := 78) f14 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 79) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (7, 76), (8, 78), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300098ae) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 80) (RestInside.out (n := 80) f15 (.reg (.gpr 8)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 81) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (7, 76), (8, 80), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300098b2) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 82) (RestInside.out (n := 82) f16 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 83) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (7, 76), (8, 80), (9, 82), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300098b8) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 84) (RestInside.out (n := 84) f17 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 85) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (7, 76), (8, 80), (9, 84), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300098bc) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 86) (RestInside.out (n := 86) f18 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 87) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (7, 76), (8, 80), (9, 84), (10, 86), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300098c2) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 88) (RestInside.out (n := 88) f19 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 89) (ρ' := [(0, 55), (1, 67), (2, 2), (4, 4), (6, 72), (7, 76), (8, 80), (9, 84), (10, 88), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300098c6) f19 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l109867_1 code

theorem block_l109867 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l109867 :=
  Rest.liftedBlock (rest_l109867 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l109867 x hx)

theorem rest_l109961 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30009961 bytes_l109961) (entryMap (live .l109961))
      8 0x30009961 bytes_l109961 b_l109961 := by
  have f0 : InstrSpec 0x30009961 [0x48, 0x81, 0xC4, 0xD8, 0x08, 0x00, 0x00] (fun s => s.RIP = 0x30009961) (addR64Imm32Effect 0x30009961 4 0x8d8)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    (addR64Imm32Effect_footprint 0x30009961 4 0x8d8).toInstrSpec (add_r64_imm32_effect_step 0x30009961 0x48 0xc4 0x8d8 (by decide) (by decide) (by decide)) pre_rip
  have f1 : InstrSpec 0x30009968 [0x5B] (PopPre 0x30009968) (popR64Effect 0x30009968 1 3)
      [.gpr 4] [] [.reg 3, .reg 4, .rip] :=
    (popR64Effect_footprint 0x30009968 1 3).toInstrSpec (pop_r64_effect_step 0x30009968 0x5b (by decide) (by decide)) (LoadPre.of_stateOf (by aes_lift_reads))
  have f2 : InstrSpec 0x30009969 [0x41, 0x5C] (PopPre 0x30009969) (popR64Effect 0x30009969 2 12)
      [.gpr 4] [] [.reg 12, .reg 4, .rip] :=
    (popR64Effect_footprint 0x30009969 2 12).toInstrSpec (pop_r64_rex_effect_step 0x30009969 0x41 0x5c (by decide) (by decide) (by decide)) (LoadPre.of_stateOf (by aes_lift_reads))
  have f3 : InstrSpec 0x3000996b [0x41, 0x5D] (PopPre 0x3000996b) (popR64Effect 0x3000996b 2 13)
      [.gpr 4] [] [.reg 13, .reg 4, .rip] :=
    (popR64Effect_footprint 0x3000996b 2 13).toInstrSpec (pop_r64_rex_effect_step 0x3000996b 0x41 0x5d (by decide) (by decide) (by decide)) (LoadPre.of_stateOf (by aes_lift_reads))
  have f4 : InstrSpec 0x3000996d [0x41, 0x5E] (PopPre 0x3000996d) (popR64Effect 0x3000996d 2 14)
      [.gpr 4] [] [.reg 14, .reg 4, .rip] :=
    (popR64Effect_footprint 0x3000996d 2 14).toInstrSpec (pop_r64_rex_effect_step 0x3000996d 0x41 0x5e (by decide) (by decide) (by decide)) (LoadPre.of_stateOf (by aes_lift_reads))
  have f5 : InstrSpec 0x3000996f [0x41, 0x5F] (PopPre 0x3000996f) (popR64Effect 0x3000996f 2 15)
      [.gpr 4] [] [.reg 15, .reg 4, .rip] :=
    (popR64Effect_footprint 0x3000996f 2 15).toInstrSpec (pop_r64_rex_effect_step 0x3000996f 0x41 0x5f (by decide) (by decide) (by decide)) (LoadPre.of_stateOf (by aes_lift_reads))
  have f6 : InstrSpec 0x30009971 [0x5D] (PopPre 0x30009971) (popR64Effect 0x30009971 1 5)
      [.gpr 4] [] [.reg 5, .reg 4, .rip] :=
    (popR64Effect_footprint 0x30009971 1 5).toInstrSpec (pop_r64_effect_step 0x30009971 0x5d (by decide) (by decide)) (LoadPre.of_stateOf (by aes_lift_reads))
  have f7 : InstrSpec 0x30009972 [0xC3] (RetPre 0x30009972) (retEffect)
      [.gpr 4] [] [.reg 4, .rip] :=
    (retEffect_footprint 0x30009972).toInstrSpec (ret_effect_step 0x30009972) (RetPre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 0), (1, 1), (2, 2), (4, 53), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009968) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 3)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.out (n := 56) f1 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_
  refine RestInside.exec (n := 57) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 55), (4, 56), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009969) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 58) (RestInside.out (n := 58) f2 (.reg (.gpr 12)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.out (n := 59) f2 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_
  refine RestInside.exec (n := 60) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 55), (4, 59), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 58), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000996b) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f3 (.reg (.gpr 13)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.out (n := 62) f3 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_
  refine RestInside.exec (n := 63) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 55), (4, 62), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 58), (13, 61), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000996d) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 64) (RestInside.out (n := 64) f4 (.reg (.gpr 14)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.out (n := 65) f4 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_
  refine RestInside.exec (n := 66) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 55), (4, 65), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 58), (13, 61), (14, 64), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000996f) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f5 (.reg (.gpr 15)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.out (n := 68) f5 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_
  refine RestInside.exec (n := 69) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 55), (4, 68), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 58), (13, 61), (14, 64), (15, 67), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009971) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 70) (RestInside.out (n := 70) f6 (.reg (.gpr 5)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.out (n := 71) f6 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_
  refine RestInside.exec (n := 72) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 55), (4, 71), (5, 70), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 58), (13, 61), (14, 64), (15, 67), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30009972) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f7 (.target) trivial (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.out (n := 74) f7 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_
  exact RestInside.ret (n := 75) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 55), (4, 74), (5, 70), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 58), (13, 61), (14, 64), (15, 67), (22, 22), (39, 39), (50, 50), (51, 51)]) f7 (by decide) rfl rfl rfl (by decide)

theorem block_l109961 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l109961 :=
  Rest.liftedBlock (rest_l109961 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l109961 x hx)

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
