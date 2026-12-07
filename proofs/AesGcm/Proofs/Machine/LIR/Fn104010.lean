import AesGcm.Proofs.Machine.Instructions.Memory16
import AesGcm.Proofs.Machine.Instructions.HighByteStore
import AesGcm.Proofs.Machine.LIR.Program
import X86Proofs.Instructions.Branch.Triple
import AesGcm.Proofs.CFG.Lift.Generated.Values

namespace AesGcm.Proofs.Machine.LIR

open AesGcm.Proofs.Machine.Instructions
open X86 X86.Machine X86.UserProcess _root_.AesGcm.CFG AesGcm.CFG.CFG AesGcm.CFG.Lift _root_.X86Proofs

theorem rest_l104010 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30004010 bytes_l104010) (entryMap (live .l104010))
      5 0x30004010 bytes_l104010 b_l104010 := by
  have f0 : InstrSpec 0x30004010 [0x50] (PushPre 0x30004010 1) (pushR64Effect 0x30004010 1 0)
      [.gpr 4, .gpr 0] [] [.reg 4, .rip] :=
    (pushR64Effect_footprint 0x30004010 1 0).toInstrSpec (push_r64_effect_step 0x30004010 0x50 (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  have f1 : InstrSpec 0x30004011 [0x49, 0x89, 0xD1] (fun s => s.RIP = 0x30004011) (movR64R64Effect 0x30004011 9 2)
      [.gpr 2] [] [.reg 9, .rip] :=
    (movR64R64Effect_footprint 0x30004011 9 2).toInstrSpec (mov_r64_r64_effect_step 0x30004011 0x49 0xd1 (by decide) (by decide)) pre_rip
  have f2 : InstrSpec 0x30004014 [0x49, 0x29, 0xC9] (fun s => s.RIP = 0x30004014) (subR64R64Effect 0x30004014 9 1)
      [.gpr 9, .gpr 1] [] [.reg 9, .flags, .rip] :=
    (subR64R64Effect_footprint 0x30004014 9 1).toInstrSpec (sub_r64_r64_effect_step 0x30004014 0x49 0xc9 (by decide) (by decide)) pre_rip
  have f3 : InstrSpec 0x30004017 [0x49, 0x39, 0xF1] (fun s => s.RIP = 0x30004017) (cmpR64R64Effect 0x30004017 9 6)
      [.gpr 9, .gpr 6] [] [.flags, .rip] :=
    (cmpR64R64Effect_footprint 0x30004017 9 6).toInstrSpec (cmp_r64_r64_effect_step 0x30004017 0x49 0xf1 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 53), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004011) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 53), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004014) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 53), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004017) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.flag .CF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 53), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000401a) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jcc (n := 61) (jcc_rel32_effect_step 0x3000401a 3 0x32d) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem block_l104010 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l104010 :=
  Rest.liftedBlock (rest_l104010 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l104010 x hx)

theorem rest_l104020 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30004020 bytes_l104020) (entryMap (live .l104020))
      2 0x30004020 bytes_l104020 b_l104020 := by
  have f0 : InstrSpec 0x30004020 [0x48, 0x39, 0xF2] (fun s => s.RIP = 0x30004020) (cmpR64R64Effect 0x30004020 2 6)
      [.gpr 2, .gpr 6] [] [.flags, .rip] :=
    (cmpR64R64Effect_footprint 0x30004020 2 6).toInstrSpec (cmp_r64_r64_effect_step 0x30004020 0x48 0xf2 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.flag .CF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004023) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jcc (n := 55) (jcc_rel32_effect_step 0x30004023 3 0x333) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem block_l104020 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l104020 :=
  Rest.liftedBlock (rest_l104020 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l104020 x hx)

theorem rest_l104029_1 [Bindings] (code : CodeMap) :
    Rest (n := 92) code lifted (codeRange 0x30004029 bytes_l104029) [(0, 53), (1, 84), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 88), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 90), (22, 22), (39, 39), (50, 50), (51, 51)]
      1 0x30004085 bytes_l104029_1 b_l104029_1 := by
  exact Rest.jcc (n := 92) (jcc_rel32_effect_step 0x30004085 3 0x2c2) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem rest_l104029 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30004029 bytes_l104029) (entryMap (live .l104029))
      21 0x30004029 bytes_l104029 b_l104029 := by
  have f0 : InstrSpec 0x30004029 [0x48, 0x89, 0xC8] (fun s => s.RIP = 0x30004029) (movR64R64Effect 0x30004029 0 1)
      [.gpr 1] [] [.reg 0, .rip] :=
    (movR64R64Effect_footprint 0x30004029 0 1).toInstrSpec (mov_r64_r64_effect_step 0x30004029 0x48 0xc8 (by decide) (by decide)) pre_rip
  have f1 : InstrSpec 0x3000402c [0x44, 0x0F, 0xB7, 0x14, 0x57] (LoadPre 0x3000402c (fun s => AddrMode.addr (.sib 7 (some 2) 1 .none) s (0x3000402c + BitVec.ofNat 64 5)) 2) (movzxR32M16Effect 0x3000402c 5 10 (.sib 7 (some 2) 1 .none))
      [.gpr 7, .gpr 2] [] [.reg 10, .rip] :=
    (movzxR32M16Effect_footprint 0x3000402c 5 10 (.sib 7 (some 2) 1 .none)).toInstrSpec (movzx_r32_m16_rex_effect_step 0x3000402c 0x44 (by decide) 2 (.sib 7 (some 2) 1 .none) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f2 : InstrSpec 0x30004031 [0x44, 0x89, 0xC1] (fun s => s.RIP = 0x30004031) (movR32R32Effect 0x30004031 3 1 8)
      [.gpr 8] [] [.reg 1, .rip] :=
    (movR32R32Effect_footprint 0x30004031 3 1 8).toInstrSpec (mov_r32_r32_rex_effect_step 0x30004031 0x44 0xc1 (by decide) (by decide)) pre_rip
  have f3 : InstrSpec 0x30004034 [0x66, 0x41, 0xD3, 0xCA] (fun s => s.RIP = 0x30004034) (rorR16ClEffect 0x30004034 4 10)
      [.gpr 10, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    (rorR16ClEffect_footprint 0x30004034 4 10).toInstrSpec (ror_r16_cl_rex_effect_step 0x30004034 0x41 0xca (by decide) (by decide) (by decide)) pre_rip
  have f4 : InstrSpec 0x30004038 [0x41, 0x81, 0xE2, 0x11, 0x11, 0x00, 0x00] (fun s => s.RIP = 0x30004038) (andR32Imm32Effect 0x30004038 7 10 0x1111)
      [.gpr 10] [] [.reg 10, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x30004038 7 10 0x1111).toInstrSpec (and_r32_imm32_rex_effect_step 0x30004038 0x41 0xe2 0x1111 (by decide) (by decide) (by decide)) pre_rip
  have f5 : InstrSpec 0x3000403f [0x66, 0x46, 0x33, 0x14, 0x4F] (LoadPre 0x3000403f (fun s => AddrMode.addr (.sib 7 (some 9) 1 .none) s (0x3000403f + BitVec.ofNat 64 5)) 2) (xorR16M16Effect 0x3000403f 5 10 (.sib 7 (some 9) 1 .none))
      [.gpr 10, .gpr 7, .gpr 9] [] [.reg 10, .flags, .rip] :=
    (xorR16M16Effect_footprint 0x3000403f 5 10 (.sib 7 (some 9) 1 .none)).toInstrSpec (xor_r16_m16_rex_effect_step 0x3000403f 0x46 (by decide) 2 (.sib 7 (some 9) 1 .none) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f6 : InstrSpec 0x30004044 [0x43, 0x8D, 0x0C, 0x12] (fun s => s.RIP = 0x30004044) (leaR32Effect 0x30004044 4 1 (.sib 10 (some 10) 0 .none))
      [.gpr 10, .gpr 10] [] [.reg 1, .rip] :=
    (leaR32Effect_footprint 0x30004044 4 1 (.sib 10 (some 10) 0 .none)).toInstrSpec (lea_r32_rex_effect_step 0x30004044 0x43 (by decide) 1 (.sib 10 (some 10) 0 .none) (by decide) (by decide) (by decide)) pre_rip
  have f7 : InstrSpec 0x30004048 [0x81, 0xE1, 0xEE, 0xEE, 0xFF, 0xFF] (fun s => s.RIP = 0x30004048) (andR32Imm32Effect 0x30004048 6 1 0xffffeeee)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x30004048 6 1 0xffffeeee).toInstrSpec (and_r32_imm32_effect_step 0x30004048 0xe1 0xffffeeee (by decide) (by decide)) pre_rip
  have f8 : InstrSpec 0x3000404e [0x46, 0x8D, 0x0C, 0x95, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x3000404e) (leaR32Effect 0x3000404e 8 9 (.abs (some 10) 2 0x0))
      [.gpr 10] [] [.reg 9, .rip] :=
    (leaR32Effect_footprint 0x3000404e 8 9 (.abs (some 10) 2 0x0)).toInstrSpec (lea_r32_rex_effect_step 0x3000404e 0x46 (by decide) 1 (.abs (some 10) 2 0x0) (by decide) (by decide) (by decide)) pre_rip
  have f9 : InstrSpec 0x30004056 [0x41, 0x81, 0xE1, 0xCC, 0xCC, 0xFF, 0xFF] (fun s => s.RIP = 0x30004056) (andR32Imm32Effect 0x30004056 7 9 0xffffcccc)
      [.gpr 9] [] [.reg 9, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x30004056 7 9 0xffffcccc).toInstrSpec (and_r32_imm32_rex_effect_step 0x30004056 0x41 0xe1 0xffffcccc (by decide) (by decide) (by decide)) pre_rip
  have f10 : InstrSpec 0x3000405d [0x41, 0x31, 0xC9] (fun s => s.RIP = 0x3000405d) (xorR32R32Effect 0x3000405d 3 9 1)
      [.gpr 9, .gpr 1] [] [.reg 9, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x3000405d 3 9 1).toInstrSpec (xor_r32_r32_rex_effect_step 0x3000405d 0x41 0xc9 (by decide) (by decide)) pre_rip
  have f11 : InstrSpec 0x30004060 [0x42, 0x8D, 0x0C, 0xD5, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30004060) (leaR32Effect 0x30004060 8 1 (.abs (some 10) 3 0x0))
      [.gpr 10] [] [.reg 1, .rip] :=
    (leaR32Effect_footprint 0x30004060 8 1 (.abs (some 10) 3 0x0)).toInstrSpec (lea_r32_rex_effect_step 0x30004060 0x42 (by decide) 1 (.abs (some 10) 3 0x0) (by decide) (by decide) (by decide)) pre_rip
  have f12 : InstrSpec 0x30004068 [0x81, 0xE1, 0x88, 0x88, 0xFF, 0xFF] (fun s => s.RIP = 0x30004068) (andR32Imm32Effect 0x30004068 6 1 0xffff8888)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x30004068 6 1 0xffff8888).toInstrSpec (and_r32_imm32_effect_step 0x30004068 0xe1 0xffff8888 (by decide) (by decide)) pre_rip
  have f13 : InstrSpec 0x3000406e [0x44, 0x31, 0xD1] (fun s => s.RIP = 0x3000406e) (xorR32R32Effect 0x3000406e 3 1 10)
      [.gpr 1, .gpr 10] [] [.reg 1, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x3000406e 3 1 10).toInstrSpec (xor_r32_r32_rex_effect_step 0x3000406e 0x44 0xd1 (by decide) (by decide)) pre_rip
  have f14 : InstrSpec 0x30004071 [0x44, 0x31, 0xC9] (fun s => s.RIP = 0x30004071) (xorR32R32Effect 0x30004071 3 1 9)
      [.gpr 1, .gpr 9] [] [.reg 1, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x30004071 3 1 9).toInstrSpec (xor_r32_r32_rex_effect_step 0x30004071 0x44 0xc9 (by decide) (by decide)) pre_rip
  have f15 : InstrSpec 0x30004074 [0x66, 0x89, 0x0C, 0x57] (StorePre 0x30004074 4 (fun s => AddrMode.addr (.sib 7 (some 2) 1 .none) s (0x30004074 + BitVec.ofNat 64 4)) 2) (movM16R16Effect 0x30004074 4 1 (.sib 7 (some 2) 1 .none))
      [.gpr 1, .gpr 7, .gpr 2] [] [.rip] :=
    (movM16R16Effect_footprint 0x30004074 4 1 (.sib 7 (some 2) 1 .none)).toInstrSpec (mov_m16_r16_effect_step 0x30004074 1 (.sib 7 (some 2) 1 .none) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f16 : InstrSpec 0x30004078 [0x48, 0x8D, 0x4A, 0x01] (fun s => s.RIP = 0x30004078) (leaR64Effect 0x30004078 1 (.base 2 (.d8 0x1)))
      [.gpr 2] [] [.reg 1, .rip] :=
    (leaR64Effect_footprint 0x30004078 1 (.base 2 (.d8 0x1))).toInstrSpec (lea_r64_effect_step 0x30004078 0x48 (by decide) 1 (.base 2 (.d8 0x1)) (by decide) (by decide) (by decide)) pre_rip
  have f17 : InstrSpec 0x3000407c [0x49, 0x89, 0xC9] (fun s => s.RIP = 0x3000407c) (movR64R64Effect 0x3000407c 9 1)
      [.gpr 1] [] [.reg 9, .rip] :=
    (movR64R64Effect_footprint 0x3000407c 9 1).toInstrSpec (mov_r64_r64_effect_step 0x3000407c 0x49 0xc9 (by decide) (by decide)) pre_rip
  have f18 : InstrSpec 0x3000407f [0x49, 0x29, 0xC1] (fun s => s.RIP = 0x3000407f) (subR64R64Effect 0x3000407f 9 0)
      [.gpr 9, .gpr 0] [] [.reg 9, .flags, .rip] :=
    (subR64R64Effect_footprint 0x3000407f 9 0).toInstrSpec (sub_r64_r64_effect_step 0x3000407f 0x49 0xc1 (by decide) (by decide)) pre_rip
  have f19 : InstrSpec 0x30004082 [0x49, 0x39, 0xF1] (fun s => s.RIP = 0x30004082) (cmpR64R64Effect 0x30004082 9 6)
      [.gpr 9, .gpr 6] [] [.flags, .rip] :=
    (cmpR64R64Effect_footprint 0x30004082 9 6).toInstrSpec (cmp_r64_r64_effect_step 0x30004082 0x49 0xf1 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 53), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000402c) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 53), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004031) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(0, 53), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004034) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 53), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004038) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(0, 53), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000403f) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(0, 53), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004044) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f6 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 53), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004048) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f7 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 68) (ρ' := [(0, 53), (1, 67), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000404e) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 69) (RestInside.out (n := 69) f8 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 70) (ρ' := [(0, 53), (1, 67), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004056) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f9 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 53), (1, 67), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000405d) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f10 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(0, 53), (1, 67), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 73), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004060) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f11 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(0, 53), (1, 75), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 73), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004068) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f12 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 53), (1, 77), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 73), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000406e) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f13 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 53), (1, 79), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 73), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004071) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.out (n := 81) f14 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 82) (ρ' := [(0, 53), (1, 81), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 73), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004074) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 83) (RestInside.exec (n := 83) (ρ' := [(0, 53), (1, 81), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 73), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004078) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 84) (RestInside.out (n := 84) f16 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 85) (ρ' := [(0, 53), (1, 84), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 73), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000407c) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 86) (RestInside.out (n := 86) f17 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 87) (ρ' := [(0, 53), (1, 84), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 86), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000407f) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 88) (RestInside.out (n := 88) f18 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 89) (ρ' := [(0, 53), (1, 84), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 88), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004082) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 90) (RestInside.out (n := 90) f19 (.flag .CF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 91) (ρ' := [(0, 53), (1, 84), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 88), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 90), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004085) f19 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact rest_l104029_1 code

theorem block_l104029 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l104029 :=
  Rest.liftedBlock (rest_l104029 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l104029 x hx)

theorem rest_l10408b [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x3000408b bytes_l10408b) (entryMap (live .l10408b))
      2 0x3000408b bytes_l10408b b_l10408b := by
  have f0 : InstrSpec 0x3000408b [0x48, 0x39, 0xF1] (fun s => s.RIP = 0x3000408b) (cmpR64R64Effect 0x3000408b 1 6)
      [.gpr 1, .gpr 6] [] [.flags, .rip] :=
    (cmpR64R64Effect_footprint 0x3000408b 1 6).toInstrSpec (cmp_r64_r64_effect_step 0x3000408b 0x48 0xf1 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.flag .CF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000408e) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jcc (n := 55) (jcc_rel32_effect_step 0x3000408e 3 0x2cb) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem block_l10408b [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l10408b :=
  Rest.liftedBlock (rest_l10408b code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l10408b x hx)

theorem rest_l104094 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30004094 bytes_l104094) (entryMap (live .l104094))
      20 0x30004094 bytes_l104094 b_l104094 := by
  have f0 : InstrSpec 0x30004094 [0x44, 0x0F, 0xB7, 0x54, 0x57, 0x02] (LoadPre 0x30004094 (fun s => AddrMode.addr (.sib 7 (some 2) 1 (.d8 0x2)) s (0x30004094 + BitVec.ofNat 64 6)) 2) (movzxR32M16Effect 0x30004094 6 10 (.sib 7 (some 2) 1 (.d8 0x2)))
      [.gpr 7, .gpr 2] [] [.reg 10, .rip] :=
    (movzxR32M16Effect_footprint 0x30004094 6 10 (.sib 7 (some 2) 1 (.d8 0x2))).toInstrSpec (movzx_r32_m16_rex_effect_step 0x30004094 0x44 (by decide) 2 (.sib 7 (some 2) 1 (.d8 0x2)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x3000409a [0x44, 0x89, 0xC1] (fun s => s.RIP = 0x3000409a) (movR32R32Effect 0x3000409a 3 1 8)
      [.gpr 8] [] [.reg 1, .rip] :=
    (movR32R32Effect_footprint 0x3000409a 3 1 8).toInstrSpec (mov_r32_r32_rex_effect_step 0x3000409a 0x44 0xc1 (by decide) (by decide)) pre_rip
  have f2 : InstrSpec 0x3000409d [0x66, 0x41, 0xD3, 0xCA] (fun s => s.RIP = 0x3000409d) (rorR16ClEffect 0x3000409d 4 10)
      [.gpr 10, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    (rorR16ClEffect_footprint 0x3000409d 4 10).toInstrSpec (ror_r16_cl_rex_effect_step 0x3000409d 0x41 0xca (by decide) (by decide) (by decide)) pre_rip
  have f3 : InstrSpec 0x300040a1 [0x41, 0x81, 0xE2, 0x11, 0x11, 0x00, 0x00] (fun s => s.RIP = 0x300040a1) (andR32Imm32Effect 0x300040a1 7 10 0x1111)
      [.gpr 10] [] [.reg 10, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x300040a1 7 10 0x1111).toInstrSpec (and_r32_imm32_rex_effect_step 0x300040a1 0x41 0xe2 0x1111 (by decide) (by decide) (by decide)) pre_rip
  have f4 : InstrSpec 0x300040a8 [0x66, 0x46, 0x33, 0x14, 0x4F] (LoadPre 0x300040a8 (fun s => AddrMode.addr (.sib 7 (some 9) 1 .none) s (0x300040a8 + BitVec.ofNat 64 5)) 2) (xorR16M16Effect 0x300040a8 5 10 (.sib 7 (some 9) 1 .none))
      [.gpr 10, .gpr 7, .gpr 9] [] [.reg 10, .flags, .rip] :=
    (xorR16M16Effect_footprint 0x300040a8 5 10 (.sib 7 (some 9) 1 .none)).toInstrSpec (xor_r16_m16_rex_effect_step 0x300040a8 0x46 (by decide) 2 (.sib 7 (some 9) 1 .none) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x300040ad [0x43, 0x8D, 0x0C, 0x12] (fun s => s.RIP = 0x300040ad) (leaR32Effect 0x300040ad 4 1 (.sib 10 (some 10) 0 .none))
      [.gpr 10, .gpr 10] [] [.reg 1, .rip] :=
    (leaR32Effect_footprint 0x300040ad 4 1 (.sib 10 (some 10) 0 .none)).toInstrSpec (lea_r32_rex_effect_step 0x300040ad 0x43 (by decide) 1 (.sib 10 (some 10) 0 .none) (by decide) (by decide) (by decide)) pre_rip
  have f6 : InstrSpec 0x300040b1 [0x81, 0xE1, 0xEE, 0xEE, 0xFF, 0xFF] (fun s => s.RIP = 0x300040b1) (andR32Imm32Effect 0x300040b1 6 1 0xffffeeee)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x300040b1 6 1 0xffffeeee).toInstrSpec (and_r32_imm32_effect_step 0x300040b1 0xe1 0xffffeeee (by decide) (by decide)) pre_rip
  have f7 : InstrSpec 0x300040b7 [0x46, 0x8D, 0x0C, 0x95, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x300040b7) (leaR32Effect 0x300040b7 8 9 (.abs (some 10) 2 0x0))
      [.gpr 10] [] [.reg 9, .rip] :=
    (leaR32Effect_footprint 0x300040b7 8 9 (.abs (some 10) 2 0x0)).toInstrSpec (lea_r32_rex_effect_step 0x300040b7 0x46 (by decide) 1 (.abs (some 10) 2 0x0) (by decide) (by decide) (by decide)) pre_rip
  have f8 : InstrSpec 0x300040bf [0x41, 0x81, 0xE1, 0xCC, 0xCC, 0xFF, 0xFF] (fun s => s.RIP = 0x300040bf) (andR32Imm32Effect 0x300040bf 7 9 0xffffcccc)
      [.gpr 9] [] [.reg 9, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x300040bf 7 9 0xffffcccc).toInstrSpec (and_r32_imm32_rex_effect_step 0x300040bf 0x41 0xe1 0xffffcccc (by decide) (by decide) (by decide)) pre_rip
  have f9 : InstrSpec 0x300040c6 [0x41, 0x31, 0xC9] (fun s => s.RIP = 0x300040c6) (xorR32R32Effect 0x300040c6 3 9 1)
      [.gpr 9, .gpr 1] [] [.reg 9, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x300040c6 3 9 1).toInstrSpec (xor_r32_r32_rex_effect_step 0x300040c6 0x41 0xc9 (by decide) (by decide)) pre_rip
  have f10 : InstrSpec 0x300040c9 [0x42, 0x8D, 0x0C, 0xD5, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x300040c9) (leaR32Effect 0x300040c9 8 1 (.abs (some 10) 3 0x0))
      [.gpr 10] [] [.reg 1, .rip] :=
    (leaR32Effect_footprint 0x300040c9 8 1 (.abs (some 10) 3 0x0)).toInstrSpec (lea_r32_rex_effect_step 0x300040c9 0x42 (by decide) 1 (.abs (some 10) 3 0x0) (by decide) (by decide) (by decide)) pre_rip
  have f11 : InstrSpec 0x300040d1 [0x81, 0xE1, 0x88, 0x88, 0xFF, 0xFF] (fun s => s.RIP = 0x300040d1) (andR32Imm32Effect 0x300040d1 6 1 0xffff8888)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x300040d1 6 1 0xffff8888).toInstrSpec (and_r32_imm32_effect_step 0x300040d1 0xe1 0xffff8888 (by decide) (by decide)) pre_rip
  have f12 : InstrSpec 0x300040d7 [0x44, 0x31, 0xD1] (fun s => s.RIP = 0x300040d7) (xorR32R32Effect 0x300040d7 3 1 10)
      [.gpr 1, .gpr 10] [] [.reg 1, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x300040d7 3 1 10).toInstrSpec (xor_r32_r32_rex_effect_step 0x300040d7 0x44 0xd1 (by decide) (by decide)) pre_rip
  have f13 : InstrSpec 0x300040da [0x44, 0x31, 0xC9] (fun s => s.RIP = 0x300040da) (xorR32R32Effect 0x300040da 3 1 9)
      [.gpr 1, .gpr 9] [] [.reg 1, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x300040da 3 1 9).toInstrSpec (xor_r32_r32_rex_effect_step 0x300040da 0x44 0xc9 (by decide) (by decide)) pre_rip
  have f14 : InstrSpec 0x300040dd [0x66, 0x89, 0x4C, 0x57, 0x02] (StorePre 0x300040dd 5 (fun s => AddrMode.addr (.sib 7 (some 2) 1 (.d8 0x2)) s (0x300040dd + BitVec.ofNat 64 5)) 2) (movM16R16Effect 0x300040dd 5 1 (.sib 7 (some 2) 1 (.d8 0x2)))
      [.gpr 1, .gpr 7, .gpr 2] [] [.rip] :=
    (movM16R16Effect_footprint 0x300040dd 5 1 (.sib 7 (some 2) 1 (.d8 0x2))).toInstrSpec (mov_m16_r16_effect_step 0x300040dd 1 (.sib 7 (some 2) 1 (.d8 0x2)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f15 : InstrSpec 0x300040e2 [0x48, 0x8D, 0x4A, 0x02] (fun s => s.RIP = 0x300040e2) (leaR64Effect 0x300040e2 1 (.base 2 (.d8 0x2)))
      [.gpr 2] [] [.reg 1, .rip] :=
    (leaR64Effect_footprint 0x300040e2 1 (.base 2 (.d8 0x2))).toInstrSpec (lea_r64_effect_step 0x300040e2 0x48 (by decide) 1 (.base 2 (.d8 0x2)) (by decide) (by decide) (by decide)) pre_rip
  have f16 : InstrSpec 0x300040e6 [0x49, 0x89, 0xC9] (fun s => s.RIP = 0x300040e6) (movR64R64Effect 0x300040e6 9 1)
      [.gpr 1] [] [.reg 9, .rip] :=
    (movR64R64Effect_footprint 0x300040e6 9 1).toInstrSpec (mov_r64_r64_effect_step 0x300040e6 0x49 0xc9 (by decide) (by decide)) pre_rip
  have f17 : InstrSpec 0x300040e9 [0x49, 0x29, 0xC1] (fun s => s.RIP = 0x300040e9) (subR64R64Effect 0x300040e9 9 0)
      [.gpr 9, .gpr 0] [] [.reg 9, .flags, .rip] :=
    (subR64R64Effect_footprint 0x300040e9 9 0).toInstrSpec (sub_r64_r64_effect_step 0x300040e9 0x49 0xc1 (by decide) (by decide)) pre_rip
  have f18 : InstrSpec 0x300040ec [0x49, 0x39, 0xF1] (fun s => s.RIP = 0x300040ec) (cmpR64R64Effect 0x300040ec 9 6)
      [.gpr 9, .gpr 6] [] [.flags, .rip] :=
    (cmpR64R64Effect_footprint 0x300040ec 9 6).toInstrSpec (cmp_r64_r64_effect_step 0x300040ec 0x49 0xf1 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000409a) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000409d) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300040a1) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300040a8) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300040ad) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(0, 0), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300040b1) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f6 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300040b7) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f7 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 68) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300040bf) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 69) (RestInside.out (n := 69) f8 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 70) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300040c6) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f9 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300040c9) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f10 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(0, 0), (1, 73), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300040d1) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f11 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(0, 0), (1, 75), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300040d7) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f12 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 0), (1, 77), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300040da) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f13 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 0), (1, 79), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300040dd) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.exec (n := 81) (ρ' := [(0, 0), (1, 79), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300040e2) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 82) (RestInside.out (n := 82) f15 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 83) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300040e6) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 84) (RestInside.out (n := 84) f16 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 85) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 84), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300040e9) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 86) (RestInside.out (n := 86) f17 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 87) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 86), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300040ec) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 88) (RestInside.out (n := 88) f18 (.flag .CF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 89) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 86), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 88), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300040ef) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jcc (n := 90) (jcc_rel32_effect_step 0x300040ef 3 0x258) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem block_l104094 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l104094 :=
  Rest.liftedBlock (rest_l104094 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l104094 x hx)

theorem rest_l1040f5 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x300040f5 bytes_l1040f5) (entryMap (live .l1040f5))
      2 0x300040f5 bytes_l1040f5 b_l1040f5 := by
  have f0 : InstrSpec 0x300040f5 [0x48, 0x39, 0xF1] (fun s => s.RIP = 0x300040f5) (cmpR64R64Effect 0x300040f5 1 6)
      [.gpr 1, .gpr 6] [] [.flags, .rip] :=
    (cmpR64R64Effect_footprint 0x300040f5 1 6).toInstrSpec (cmp_r64_r64_effect_step 0x300040f5 0x48 0xf1 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.flag .CF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300040f8) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jcc (n := 55) (jcc_rel32_effect_step 0x300040f8 3 0x261) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem block_l1040f5 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l1040f5 :=
  Rest.liftedBlock (rest_l1040f5 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l1040f5 x hx)

theorem rest_l1040fe [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x300040fe bytes_l1040fe) (entryMap (live .l1040fe))
      20 0x300040fe bytes_l1040fe b_l1040fe := by
  have f0 : InstrSpec 0x300040fe [0x44, 0x0F, 0xB7, 0x54, 0x57, 0x04] (LoadPre 0x300040fe (fun s => AddrMode.addr (.sib 7 (some 2) 1 (.d8 0x4)) s (0x300040fe + BitVec.ofNat 64 6)) 2) (movzxR32M16Effect 0x300040fe 6 10 (.sib 7 (some 2) 1 (.d8 0x4)))
      [.gpr 7, .gpr 2] [] [.reg 10, .rip] :=
    (movzxR32M16Effect_footprint 0x300040fe 6 10 (.sib 7 (some 2) 1 (.d8 0x4))).toInstrSpec (movzx_r32_m16_rex_effect_step 0x300040fe 0x44 (by decide) 2 (.sib 7 (some 2) 1 (.d8 0x4)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x30004104 [0x44, 0x89, 0xC1] (fun s => s.RIP = 0x30004104) (movR32R32Effect 0x30004104 3 1 8)
      [.gpr 8] [] [.reg 1, .rip] :=
    (movR32R32Effect_footprint 0x30004104 3 1 8).toInstrSpec (mov_r32_r32_rex_effect_step 0x30004104 0x44 0xc1 (by decide) (by decide)) pre_rip
  have f2 : InstrSpec 0x30004107 [0x66, 0x41, 0xD3, 0xCA] (fun s => s.RIP = 0x30004107) (rorR16ClEffect 0x30004107 4 10)
      [.gpr 10, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    (rorR16ClEffect_footprint 0x30004107 4 10).toInstrSpec (ror_r16_cl_rex_effect_step 0x30004107 0x41 0xca (by decide) (by decide) (by decide)) pre_rip
  have f3 : InstrSpec 0x3000410b [0x41, 0x81, 0xE2, 0x11, 0x11, 0x00, 0x00] (fun s => s.RIP = 0x3000410b) (andR32Imm32Effect 0x3000410b 7 10 0x1111)
      [.gpr 10] [] [.reg 10, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x3000410b 7 10 0x1111).toInstrSpec (and_r32_imm32_rex_effect_step 0x3000410b 0x41 0xe2 0x1111 (by decide) (by decide) (by decide)) pre_rip
  have f4 : InstrSpec 0x30004112 [0x66, 0x46, 0x33, 0x14, 0x4F] (LoadPre 0x30004112 (fun s => AddrMode.addr (.sib 7 (some 9) 1 .none) s (0x30004112 + BitVec.ofNat 64 5)) 2) (xorR16M16Effect 0x30004112 5 10 (.sib 7 (some 9) 1 .none))
      [.gpr 10, .gpr 7, .gpr 9] [] [.reg 10, .flags, .rip] :=
    (xorR16M16Effect_footprint 0x30004112 5 10 (.sib 7 (some 9) 1 .none)).toInstrSpec (xor_r16_m16_rex_effect_step 0x30004112 0x46 (by decide) 2 (.sib 7 (some 9) 1 .none) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x30004117 [0x43, 0x8D, 0x0C, 0x12] (fun s => s.RIP = 0x30004117) (leaR32Effect 0x30004117 4 1 (.sib 10 (some 10) 0 .none))
      [.gpr 10, .gpr 10] [] [.reg 1, .rip] :=
    (leaR32Effect_footprint 0x30004117 4 1 (.sib 10 (some 10) 0 .none)).toInstrSpec (lea_r32_rex_effect_step 0x30004117 0x43 (by decide) 1 (.sib 10 (some 10) 0 .none) (by decide) (by decide) (by decide)) pre_rip
  have f6 : InstrSpec 0x3000411b [0x81, 0xE1, 0xEE, 0xEE, 0xFF, 0xFF] (fun s => s.RIP = 0x3000411b) (andR32Imm32Effect 0x3000411b 6 1 0xffffeeee)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x3000411b 6 1 0xffffeeee).toInstrSpec (and_r32_imm32_effect_step 0x3000411b 0xe1 0xffffeeee (by decide) (by decide)) pre_rip
  have f7 : InstrSpec 0x30004121 [0x46, 0x8D, 0x0C, 0x95, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30004121) (leaR32Effect 0x30004121 8 9 (.abs (some 10) 2 0x0))
      [.gpr 10] [] [.reg 9, .rip] :=
    (leaR32Effect_footprint 0x30004121 8 9 (.abs (some 10) 2 0x0)).toInstrSpec (lea_r32_rex_effect_step 0x30004121 0x46 (by decide) 1 (.abs (some 10) 2 0x0) (by decide) (by decide) (by decide)) pre_rip
  have f8 : InstrSpec 0x30004129 [0x41, 0x81, 0xE1, 0xCC, 0xCC, 0xFF, 0xFF] (fun s => s.RIP = 0x30004129) (andR32Imm32Effect 0x30004129 7 9 0xffffcccc)
      [.gpr 9] [] [.reg 9, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x30004129 7 9 0xffffcccc).toInstrSpec (and_r32_imm32_rex_effect_step 0x30004129 0x41 0xe1 0xffffcccc (by decide) (by decide) (by decide)) pre_rip
  have f9 : InstrSpec 0x30004130 [0x41, 0x31, 0xC9] (fun s => s.RIP = 0x30004130) (xorR32R32Effect 0x30004130 3 9 1)
      [.gpr 9, .gpr 1] [] [.reg 9, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x30004130 3 9 1).toInstrSpec (xor_r32_r32_rex_effect_step 0x30004130 0x41 0xc9 (by decide) (by decide)) pre_rip
  have f10 : InstrSpec 0x30004133 [0x42, 0x8D, 0x0C, 0xD5, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30004133) (leaR32Effect 0x30004133 8 1 (.abs (some 10) 3 0x0))
      [.gpr 10] [] [.reg 1, .rip] :=
    (leaR32Effect_footprint 0x30004133 8 1 (.abs (some 10) 3 0x0)).toInstrSpec (lea_r32_rex_effect_step 0x30004133 0x42 (by decide) 1 (.abs (some 10) 3 0x0) (by decide) (by decide) (by decide)) pre_rip
  have f11 : InstrSpec 0x3000413b [0x81, 0xE1, 0x88, 0x88, 0xFF, 0xFF] (fun s => s.RIP = 0x3000413b) (andR32Imm32Effect 0x3000413b 6 1 0xffff8888)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x3000413b 6 1 0xffff8888).toInstrSpec (and_r32_imm32_effect_step 0x3000413b 0xe1 0xffff8888 (by decide) (by decide)) pre_rip
  have f12 : InstrSpec 0x30004141 [0x44, 0x31, 0xD1] (fun s => s.RIP = 0x30004141) (xorR32R32Effect 0x30004141 3 1 10)
      [.gpr 1, .gpr 10] [] [.reg 1, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x30004141 3 1 10).toInstrSpec (xor_r32_r32_rex_effect_step 0x30004141 0x44 0xd1 (by decide) (by decide)) pre_rip
  have f13 : InstrSpec 0x30004144 [0x44, 0x31, 0xC9] (fun s => s.RIP = 0x30004144) (xorR32R32Effect 0x30004144 3 1 9)
      [.gpr 1, .gpr 9] [] [.reg 1, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x30004144 3 1 9).toInstrSpec (xor_r32_r32_rex_effect_step 0x30004144 0x44 0xc9 (by decide) (by decide)) pre_rip
  have f14 : InstrSpec 0x30004147 [0x66, 0x89, 0x4C, 0x57, 0x04] (StorePre 0x30004147 5 (fun s => AddrMode.addr (.sib 7 (some 2) 1 (.d8 0x4)) s (0x30004147 + BitVec.ofNat 64 5)) 2) (movM16R16Effect 0x30004147 5 1 (.sib 7 (some 2) 1 (.d8 0x4)))
      [.gpr 1, .gpr 7, .gpr 2] [] [.rip] :=
    (movM16R16Effect_footprint 0x30004147 5 1 (.sib 7 (some 2) 1 (.d8 0x4))).toInstrSpec (mov_m16_r16_effect_step 0x30004147 1 (.sib 7 (some 2) 1 (.d8 0x4)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f15 : InstrSpec 0x3000414c [0x48, 0x8D, 0x4A, 0x03] (fun s => s.RIP = 0x3000414c) (leaR64Effect 0x3000414c 1 (.base 2 (.d8 0x3)))
      [.gpr 2] [] [.reg 1, .rip] :=
    (leaR64Effect_footprint 0x3000414c 1 (.base 2 (.d8 0x3))).toInstrSpec (lea_r64_effect_step 0x3000414c 0x48 (by decide) 1 (.base 2 (.d8 0x3)) (by decide) (by decide) (by decide)) pre_rip
  have f16 : InstrSpec 0x30004150 [0x49, 0x89, 0xC9] (fun s => s.RIP = 0x30004150) (movR64R64Effect 0x30004150 9 1)
      [.gpr 1] [] [.reg 9, .rip] :=
    (movR64R64Effect_footprint 0x30004150 9 1).toInstrSpec (mov_r64_r64_effect_step 0x30004150 0x49 0xc9 (by decide) (by decide)) pre_rip
  have f17 : InstrSpec 0x30004153 [0x49, 0x29, 0xC1] (fun s => s.RIP = 0x30004153) (subR64R64Effect 0x30004153 9 0)
      [.gpr 9, .gpr 0] [] [.reg 9, .flags, .rip] :=
    (subR64R64Effect_footprint 0x30004153 9 0).toInstrSpec (sub_r64_r64_effect_step 0x30004153 0x49 0xc1 (by decide) (by decide)) pre_rip
  have f18 : InstrSpec 0x30004156 [0x49, 0x39, 0xF1] (fun s => s.RIP = 0x30004156) (cmpR64R64Effect 0x30004156 9 6)
      [.gpr 9, .gpr 6] [] [.flags, .rip] :=
    (cmpR64R64Effect_footprint 0x30004156 9 6).toInstrSpec (cmp_r64_r64_effect_step 0x30004156 0x49 0xf1 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004104) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004107) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000410b) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004112) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004117) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(0, 0), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000411b) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f6 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004121) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f7 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 68) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004129) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 69) (RestInside.out (n := 69) f8 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 70) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004130) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f9 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004133) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f10 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(0, 0), (1, 73), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000413b) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f11 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(0, 0), (1, 75), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004141) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f12 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 0), (1, 77), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004144) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f13 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 0), (1, 79), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004147) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.exec (n := 81) (ρ' := [(0, 0), (1, 79), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000414c) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 82) (RestInside.out (n := 82) f15 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 83) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004150) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 84) (RestInside.out (n := 84) f16 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 85) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 84), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004153) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 86) (RestInside.out (n := 86) f17 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 87) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 86), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004156) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 88) (RestInside.out (n := 88) f18 (.flag .CF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 89) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 86), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 88), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004159) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jcc (n := 90) (jcc_rel32_effect_step 0x30004159 3 0x1ee) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem block_l1040fe [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l1040fe :=
  Rest.liftedBlock (rest_l1040fe code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l1040fe x hx)

theorem rest_l10415f [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x3000415f bytes_l10415f) (entryMap (live .l10415f))
      2 0x3000415f bytes_l10415f b_l10415f := by
  have f0 : InstrSpec 0x3000415f [0x48, 0x39, 0xF1] (fun s => s.RIP = 0x3000415f) (cmpR64R64Effect 0x3000415f 1 6)
      [.gpr 1, .gpr 6] [] [.flags, .rip] :=
    (cmpR64R64Effect_footprint 0x3000415f 1 6).toInstrSpec (cmp_r64_r64_effect_step 0x3000415f 0x48 0xf1 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.flag .CF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004162) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jcc (n := 55) (jcc_rel32_effect_step 0x30004162 3 0x1f7) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem block_l10415f [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l10415f :=
  Rest.liftedBlock (rest_l10415f code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l10415f x hx)

theorem rest_l104168 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30004168 bytes_l104168) (entryMap (live .l104168))
      20 0x30004168 bytes_l104168 b_l104168 := by
  have f0 : InstrSpec 0x30004168 [0x44, 0x0F, 0xB7, 0x54, 0x57, 0x06] (LoadPre 0x30004168 (fun s => AddrMode.addr (.sib 7 (some 2) 1 (.d8 0x6)) s (0x30004168 + BitVec.ofNat 64 6)) 2) (movzxR32M16Effect 0x30004168 6 10 (.sib 7 (some 2) 1 (.d8 0x6)))
      [.gpr 7, .gpr 2] [] [.reg 10, .rip] :=
    (movzxR32M16Effect_footprint 0x30004168 6 10 (.sib 7 (some 2) 1 (.d8 0x6))).toInstrSpec (movzx_r32_m16_rex_effect_step 0x30004168 0x44 (by decide) 2 (.sib 7 (some 2) 1 (.d8 0x6)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x3000416e [0x44, 0x89, 0xC1] (fun s => s.RIP = 0x3000416e) (movR32R32Effect 0x3000416e 3 1 8)
      [.gpr 8] [] [.reg 1, .rip] :=
    (movR32R32Effect_footprint 0x3000416e 3 1 8).toInstrSpec (mov_r32_r32_rex_effect_step 0x3000416e 0x44 0xc1 (by decide) (by decide)) pre_rip
  have f2 : InstrSpec 0x30004171 [0x66, 0x41, 0xD3, 0xCA] (fun s => s.RIP = 0x30004171) (rorR16ClEffect 0x30004171 4 10)
      [.gpr 10, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    (rorR16ClEffect_footprint 0x30004171 4 10).toInstrSpec (ror_r16_cl_rex_effect_step 0x30004171 0x41 0xca (by decide) (by decide) (by decide)) pre_rip
  have f3 : InstrSpec 0x30004175 [0x41, 0x81, 0xE2, 0x11, 0x11, 0x00, 0x00] (fun s => s.RIP = 0x30004175) (andR32Imm32Effect 0x30004175 7 10 0x1111)
      [.gpr 10] [] [.reg 10, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x30004175 7 10 0x1111).toInstrSpec (and_r32_imm32_rex_effect_step 0x30004175 0x41 0xe2 0x1111 (by decide) (by decide) (by decide)) pre_rip
  have f4 : InstrSpec 0x3000417c [0x66, 0x46, 0x33, 0x14, 0x4F] (LoadPre 0x3000417c (fun s => AddrMode.addr (.sib 7 (some 9) 1 .none) s (0x3000417c + BitVec.ofNat 64 5)) 2) (xorR16M16Effect 0x3000417c 5 10 (.sib 7 (some 9) 1 .none))
      [.gpr 10, .gpr 7, .gpr 9] [] [.reg 10, .flags, .rip] :=
    (xorR16M16Effect_footprint 0x3000417c 5 10 (.sib 7 (some 9) 1 .none)).toInstrSpec (xor_r16_m16_rex_effect_step 0x3000417c 0x46 (by decide) 2 (.sib 7 (some 9) 1 .none) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x30004181 [0x43, 0x8D, 0x0C, 0x12] (fun s => s.RIP = 0x30004181) (leaR32Effect 0x30004181 4 1 (.sib 10 (some 10) 0 .none))
      [.gpr 10, .gpr 10] [] [.reg 1, .rip] :=
    (leaR32Effect_footprint 0x30004181 4 1 (.sib 10 (some 10) 0 .none)).toInstrSpec (lea_r32_rex_effect_step 0x30004181 0x43 (by decide) 1 (.sib 10 (some 10) 0 .none) (by decide) (by decide) (by decide)) pre_rip
  have f6 : InstrSpec 0x30004185 [0x81, 0xE1, 0xEE, 0xEE, 0xFF, 0xFF] (fun s => s.RIP = 0x30004185) (andR32Imm32Effect 0x30004185 6 1 0xffffeeee)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x30004185 6 1 0xffffeeee).toInstrSpec (and_r32_imm32_effect_step 0x30004185 0xe1 0xffffeeee (by decide) (by decide)) pre_rip
  have f7 : InstrSpec 0x3000418b [0x46, 0x8D, 0x0C, 0x95, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x3000418b) (leaR32Effect 0x3000418b 8 9 (.abs (some 10) 2 0x0))
      [.gpr 10] [] [.reg 9, .rip] :=
    (leaR32Effect_footprint 0x3000418b 8 9 (.abs (some 10) 2 0x0)).toInstrSpec (lea_r32_rex_effect_step 0x3000418b 0x46 (by decide) 1 (.abs (some 10) 2 0x0) (by decide) (by decide) (by decide)) pre_rip
  have f8 : InstrSpec 0x30004193 [0x41, 0x81, 0xE1, 0xCC, 0xCC, 0xFF, 0xFF] (fun s => s.RIP = 0x30004193) (andR32Imm32Effect 0x30004193 7 9 0xffffcccc)
      [.gpr 9] [] [.reg 9, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x30004193 7 9 0xffffcccc).toInstrSpec (and_r32_imm32_rex_effect_step 0x30004193 0x41 0xe1 0xffffcccc (by decide) (by decide) (by decide)) pre_rip
  have f9 : InstrSpec 0x3000419a [0x41, 0x31, 0xC9] (fun s => s.RIP = 0x3000419a) (xorR32R32Effect 0x3000419a 3 9 1)
      [.gpr 9, .gpr 1] [] [.reg 9, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x3000419a 3 9 1).toInstrSpec (xor_r32_r32_rex_effect_step 0x3000419a 0x41 0xc9 (by decide) (by decide)) pre_rip
  have f10 : InstrSpec 0x3000419d [0x42, 0x8D, 0x0C, 0xD5, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x3000419d) (leaR32Effect 0x3000419d 8 1 (.abs (some 10) 3 0x0))
      [.gpr 10] [] [.reg 1, .rip] :=
    (leaR32Effect_footprint 0x3000419d 8 1 (.abs (some 10) 3 0x0)).toInstrSpec (lea_r32_rex_effect_step 0x3000419d 0x42 (by decide) 1 (.abs (some 10) 3 0x0) (by decide) (by decide) (by decide)) pre_rip
  have f11 : InstrSpec 0x300041a5 [0x81, 0xE1, 0x88, 0x88, 0xFF, 0xFF] (fun s => s.RIP = 0x300041a5) (andR32Imm32Effect 0x300041a5 6 1 0xffff8888)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x300041a5 6 1 0xffff8888).toInstrSpec (and_r32_imm32_effect_step 0x300041a5 0xe1 0xffff8888 (by decide) (by decide)) pre_rip
  have f12 : InstrSpec 0x300041ab [0x44, 0x31, 0xD1] (fun s => s.RIP = 0x300041ab) (xorR32R32Effect 0x300041ab 3 1 10)
      [.gpr 1, .gpr 10] [] [.reg 1, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x300041ab 3 1 10).toInstrSpec (xor_r32_r32_rex_effect_step 0x300041ab 0x44 0xd1 (by decide) (by decide)) pre_rip
  have f13 : InstrSpec 0x300041ae [0x44, 0x31, 0xC9] (fun s => s.RIP = 0x300041ae) (xorR32R32Effect 0x300041ae 3 1 9)
      [.gpr 1, .gpr 9] [] [.reg 1, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x300041ae 3 1 9).toInstrSpec (xor_r32_r32_rex_effect_step 0x300041ae 0x44 0xc9 (by decide) (by decide)) pre_rip
  have f14 : InstrSpec 0x300041b1 [0x66, 0x89, 0x4C, 0x57, 0x06] (StorePre 0x300041b1 5 (fun s => AddrMode.addr (.sib 7 (some 2) 1 (.d8 0x6)) s (0x300041b1 + BitVec.ofNat 64 5)) 2) (movM16R16Effect 0x300041b1 5 1 (.sib 7 (some 2) 1 (.d8 0x6)))
      [.gpr 1, .gpr 7, .gpr 2] [] [.rip] :=
    (movM16R16Effect_footprint 0x300041b1 5 1 (.sib 7 (some 2) 1 (.d8 0x6))).toInstrSpec (mov_m16_r16_effect_step 0x300041b1 1 (.sib 7 (some 2) 1 (.d8 0x6)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f15 : InstrSpec 0x300041b6 [0x48, 0x8D, 0x4A, 0x04] (fun s => s.RIP = 0x300041b6) (leaR64Effect 0x300041b6 1 (.base 2 (.d8 0x4)))
      [.gpr 2] [] [.reg 1, .rip] :=
    (leaR64Effect_footprint 0x300041b6 1 (.base 2 (.d8 0x4))).toInstrSpec (lea_r64_effect_step 0x300041b6 0x48 (by decide) 1 (.base 2 (.d8 0x4)) (by decide) (by decide) (by decide)) pre_rip
  have f16 : InstrSpec 0x300041ba [0x49, 0x89, 0xC9] (fun s => s.RIP = 0x300041ba) (movR64R64Effect 0x300041ba 9 1)
      [.gpr 1] [] [.reg 9, .rip] :=
    (movR64R64Effect_footprint 0x300041ba 9 1).toInstrSpec (mov_r64_r64_effect_step 0x300041ba 0x49 0xc9 (by decide) (by decide)) pre_rip
  have f17 : InstrSpec 0x300041bd [0x49, 0x29, 0xC1] (fun s => s.RIP = 0x300041bd) (subR64R64Effect 0x300041bd 9 0)
      [.gpr 9, .gpr 0] [] [.reg 9, .flags, .rip] :=
    (subR64R64Effect_footprint 0x300041bd 9 0).toInstrSpec (sub_r64_r64_effect_step 0x300041bd 0x49 0xc1 (by decide) (by decide)) pre_rip
  have f18 : InstrSpec 0x300041c0 [0x49, 0x39, 0xF1] (fun s => s.RIP = 0x300041c0) (cmpR64R64Effect 0x300041c0 9 6)
      [.gpr 9, .gpr 6] [] [.flags, .rip] :=
    (cmpR64R64Effect_footprint 0x300041c0 9 6).toInstrSpec (cmp_r64_r64_effect_step 0x300041c0 0x49 0xf1 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000416e) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004171) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004175) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000417c) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004181) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(0, 0), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004185) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f6 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000418b) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f7 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 68) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004193) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 69) (RestInside.out (n := 69) f8 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 70) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000419a) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f9 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000419d) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f10 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(0, 0), (1, 73), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300041a5) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f11 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(0, 0), (1, 75), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300041ab) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f12 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 0), (1, 77), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300041ae) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f13 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 0), (1, 79), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300041b1) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.exec (n := 81) (ρ' := [(0, 0), (1, 79), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300041b6) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 82) (RestInside.out (n := 82) f15 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 83) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300041ba) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 84) (RestInside.out (n := 84) f16 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 85) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 84), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300041bd) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 86) (RestInside.out (n := 86) f17 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 87) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 86), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300041c0) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 88) (RestInside.out (n := 88) f18 (.flag .CF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 89) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 86), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 88), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300041c3) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jcc (n := 90) (jcc_rel32_effect_step 0x300041c3 3 0x184) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem block_l104168 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l104168 :=
  Rest.liftedBlock (rest_l104168 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l104168 x hx)

theorem rest_l1041c9 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x300041c9 bytes_l1041c9) (entryMap (live .l1041c9))
      2 0x300041c9 bytes_l1041c9 b_l1041c9 := by
  have f0 : InstrSpec 0x300041c9 [0x48, 0x39, 0xF1] (fun s => s.RIP = 0x300041c9) (cmpR64R64Effect 0x300041c9 1 6)
      [.gpr 1, .gpr 6] [] [.flags, .rip] :=
    (cmpR64R64Effect_footprint 0x300041c9 1 6).toInstrSpec (cmp_r64_r64_effect_step 0x300041c9 0x48 0xf1 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.flag .CF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300041cc) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jcc (n := 55) (jcc_rel32_effect_step 0x300041cc 3 0x18d) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem block_l1041c9 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l1041c9 :=
  Rest.liftedBlock (rest_l1041c9 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l1041c9 x hx)

theorem rest_l1041d2 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x300041d2 bytes_l1041d2) (entryMap (live .l1041d2))
      20 0x300041d2 bytes_l1041d2 b_l1041d2 := by
  have f0 : InstrSpec 0x300041d2 [0x44, 0x0F, 0xB7, 0x54, 0x57, 0x08] (LoadPre 0x300041d2 (fun s => AddrMode.addr (.sib 7 (some 2) 1 (.d8 0x8)) s (0x300041d2 + BitVec.ofNat 64 6)) 2) (movzxR32M16Effect 0x300041d2 6 10 (.sib 7 (some 2) 1 (.d8 0x8)))
      [.gpr 7, .gpr 2] [] [.reg 10, .rip] :=
    (movzxR32M16Effect_footprint 0x300041d2 6 10 (.sib 7 (some 2) 1 (.d8 0x8))).toInstrSpec (movzx_r32_m16_rex_effect_step 0x300041d2 0x44 (by decide) 2 (.sib 7 (some 2) 1 (.d8 0x8)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x300041d8 [0x44, 0x89, 0xC1] (fun s => s.RIP = 0x300041d8) (movR32R32Effect 0x300041d8 3 1 8)
      [.gpr 8] [] [.reg 1, .rip] :=
    (movR32R32Effect_footprint 0x300041d8 3 1 8).toInstrSpec (mov_r32_r32_rex_effect_step 0x300041d8 0x44 0xc1 (by decide) (by decide)) pre_rip
  have f2 : InstrSpec 0x300041db [0x66, 0x41, 0xD3, 0xCA] (fun s => s.RIP = 0x300041db) (rorR16ClEffect 0x300041db 4 10)
      [.gpr 10, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    (rorR16ClEffect_footprint 0x300041db 4 10).toInstrSpec (ror_r16_cl_rex_effect_step 0x300041db 0x41 0xca (by decide) (by decide) (by decide)) pre_rip
  have f3 : InstrSpec 0x300041df [0x41, 0x81, 0xE2, 0x11, 0x11, 0x00, 0x00] (fun s => s.RIP = 0x300041df) (andR32Imm32Effect 0x300041df 7 10 0x1111)
      [.gpr 10] [] [.reg 10, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x300041df 7 10 0x1111).toInstrSpec (and_r32_imm32_rex_effect_step 0x300041df 0x41 0xe2 0x1111 (by decide) (by decide) (by decide)) pre_rip
  have f4 : InstrSpec 0x300041e6 [0x66, 0x46, 0x33, 0x14, 0x4F] (LoadPre 0x300041e6 (fun s => AddrMode.addr (.sib 7 (some 9) 1 .none) s (0x300041e6 + BitVec.ofNat 64 5)) 2) (xorR16M16Effect 0x300041e6 5 10 (.sib 7 (some 9) 1 .none))
      [.gpr 10, .gpr 7, .gpr 9] [] [.reg 10, .flags, .rip] :=
    (xorR16M16Effect_footprint 0x300041e6 5 10 (.sib 7 (some 9) 1 .none)).toInstrSpec (xor_r16_m16_rex_effect_step 0x300041e6 0x46 (by decide) 2 (.sib 7 (some 9) 1 .none) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x300041eb [0x43, 0x8D, 0x0C, 0x12] (fun s => s.RIP = 0x300041eb) (leaR32Effect 0x300041eb 4 1 (.sib 10 (some 10) 0 .none))
      [.gpr 10, .gpr 10] [] [.reg 1, .rip] :=
    (leaR32Effect_footprint 0x300041eb 4 1 (.sib 10 (some 10) 0 .none)).toInstrSpec (lea_r32_rex_effect_step 0x300041eb 0x43 (by decide) 1 (.sib 10 (some 10) 0 .none) (by decide) (by decide) (by decide)) pre_rip
  have f6 : InstrSpec 0x300041ef [0x81, 0xE1, 0xEE, 0xEE, 0xFF, 0xFF] (fun s => s.RIP = 0x300041ef) (andR32Imm32Effect 0x300041ef 6 1 0xffffeeee)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x300041ef 6 1 0xffffeeee).toInstrSpec (and_r32_imm32_effect_step 0x300041ef 0xe1 0xffffeeee (by decide) (by decide)) pre_rip
  have f7 : InstrSpec 0x300041f5 [0x46, 0x8D, 0x0C, 0x95, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x300041f5) (leaR32Effect 0x300041f5 8 9 (.abs (some 10) 2 0x0))
      [.gpr 10] [] [.reg 9, .rip] :=
    (leaR32Effect_footprint 0x300041f5 8 9 (.abs (some 10) 2 0x0)).toInstrSpec (lea_r32_rex_effect_step 0x300041f5 0x46 (by decide) 1 (.abs (some 10) 2 0x0) (by decide) (by decide) (by decide)) pre_rip
  have f8 : InstrSpec 0x300041fd [0x41, 0x81, 0xE1, 0xCC, 0xCC, 0xFF, 0xFF] (fun s => s.RIP = 0x300041fd) (andR32Imm32Effect 0x300041fd 7 9 0xffffcccc)
      [.gpr 9] [] [.reg 9, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x300041fd 7 9 0xffffcccc).toInstrSpec (and_r32_imm32_rex_effect_step 0x300041fd 0x41 0xe1 0xffffcccc (by decide) (by decide) (by decide)) pre_rip
  have f9 : InstrSpec 0x30004204 [0x41, 0x31, 0xC9] (fun s => s.RIP = 0x30004204) (xorR32R32Effect 0x30004204 3 9 1)
      [.gpr 9, .gpr 1] [] [.reg 9, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x30004204 3 9 1).toInstrSpec (xor_r32_r32_rex_effect_step 0x30004204 0x41 0xc9 (by decide) (by decide)) pre_rip
  have f10 : InstrSpec 0x30004207 [0x42, 0x8D, 0x0C, 0xD5, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30004207) (leaR32Effect 0x30004207 8 1 (.abs (some 10) 3 0x0))
      [.gpr 10] [] [.reg 1, .rip] :=
    (leaR32Effect_footprint 0x30004207 8 1 (.abs (some 10) 3 0x0)).toInstrSpec (lea_r32_rex_effect_step 0x30004207 0x42 (by decide) 1 (.abs (some 10) 3 0x0) (by decide) (by decide) (by decide)) pre_rip
  have f11 : InstrSpec 0x3000420f [0x81, 0xE1, 0x88, 0x88, 0xFF, 0xFF] (fun s => s.RIP = 0x3000420f) (andR32Imm32Effect 0x3000420f 6 1 0xffff8888)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x3000420f 6 1 0xffff8888).toInstrSpec (and_r32_imm32_effect_step 0x3000420f 0xe1 0xffff8888 (by decide) (by decide)) pre_rip
  have f12 : InstrSpec 0x30004215 [0x44, 0x31, 0xD1] (fun s => s.RIP = 0x30004215) (xorR32R32Effect 0x30004215 3 1 10)
      [.gpr 1, .gpr 10] [] [.reg 1, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x30004215 3 1 10).toInstrSpec (xor_r32_r32_rex_effect_step 0x30004215 0x44 0xd1 (by decide) (by decide)) pre_rip
  have f13 : InstrSpec 0x30004218 [0x44, 0x31, 0xC9] (fun s => s.RIP = 0x30004218) (xorR32R32Effect 0x30004218 3 1 9)
      [.gpr 1, .gpr 9] [] [.reg 1, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x30004218 3 1 9).toInstrSpec (xor_r32_r32_rex_effect_step 0x30004218 0x44 0xc9 (by decide) (by decide)) pre_rip
  have f14 : InstrSpec 0x3000421b [0x66, 0x89, 0x4C, 0x57, 0x08] (StorePre 0x3000421b 5 (fun s => AddrMode.addr (.sib 7 (some 2) 1 (.d8 0x8)) s (0x3000421b + BitVec.ofNat 64 5)) 2) (movM16R16Effect 0x3000421b 5 1 (.sib 7 (some 2) 1 (.d8 0x8)))
      [.gpr 1, .gpr 7, .gpr 2] [] [.rip] :=
    (movM16R16Effect_footprint 0x3000421b 5 1 (.sib 7 (some 2) 1 (.d8 0x8))).toInstrSpec (mov_m16_r16_effect_step 0x3000421b 1 (.sib 7 (some 2) 1 (.d8 0x8)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f15 : InstrSpec 0x30004220 [0x48, 0x8D, 0x4A, 0x05] (fun s => s.RIP = 0x30004220) (leaR64Effect 0x30004220 1 (.base 2 (.d8 0x5)))
      [.gpr 2] [] [.reg 1, .rip] :=
    (leaR64Effect_footprint 0x30004220 1 (.base 2 (.d8 0x5))).toInstrSpec (lea_r64_effect_step 0x30004220 0x48 (by decide) 1 (.base 2 (.d8 0x5)) (by decide) (by decide) (by decide)) pre_rip
  have f16 : InstrSpec 0x30004224 [0x49, 0x89, 0xC9] (fun s => s.RIP = 0x30004224) (movR64R64Effect 0x30004224 9 1)
      [.gpr 1] [] [.reg 9, .rip] :=
    (movR64R64Effect_footprint 0x30004224 9 1).toInstrSpec (mov_r64_r64_effect_step 0x30004224 0x49 0xc9 (by decide) (by decide)) pre_rip
  have f17 : InstrSpec 0x30004227 [0x49, 0x29, 0xC1] (fun s => s.RIP = 0x30004227) (subR64R64Effect 0x30004227 9 0)
      [.gpr 9, .gpr 0] [] [.reg 9, .flags, .rip] :=
    (subR64R64Effect_footprint 0x30004227 9 0).toInstrSpec (sub_r64_r64_effect_step 0x30004227 0x49 0xc1 (by decide) (by decide)) pre_rip
  have f18 : InstrSpec 0x3000422a [0x49, 0x39, 0xF1] (fun s => s.RIP = 0x3000422a) (cmpR64R64Effect 0x3000422a 9 6)
      [.gpr 9, .gpr 6] [] [.flags, .rip] :=
    (cmpR64R64Effect_footprint 0x3000422a 9 6).toInstrSpec (cmp_r64_r64_effect_step 0x3000422a 0x49 0xf1 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300041d8) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300041db) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300041df) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300041e6) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300041eb) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(0, 0), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300041ef) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f6 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300041f5) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f7 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 68) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300041fd) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 69) (RestInside.out (n := 69) f8 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 70) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004204) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f9 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004207) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f10 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(0, 0), (1, 73), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000420f) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f11 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(0, 0), (1, 75), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004215) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f12 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 0), (1, 77), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004218) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f13 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 0), (1, 79), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000421b) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.exec (n := 81) (ρ' := [(0, 0), (1, 79), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004220) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 82) (RestInside.out (n := 82) f15 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 83) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004224) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 84) (RestInside.out (n := 84) f16 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 85) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 84), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004227) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 86) (RestInside.out (n := 86) f17 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 87) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 86), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000422a) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 88) (RestInside.out (n := 88) f18 (.flag .CF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 89) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 86), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 88), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000422d) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jcc (n := 90) (jcc_rel32_effect_step 0x3000422d 3 0x11a) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem block_l1041d2 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l1041d2 :=
  Rest.liftedBlock (rest_l1041d2 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l1041d2 x hx)

theorem rest_l104233 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30004233 bytes_l104233) (entryMap (live .l104233))
      2 0x30004233 bytes_l104233 b_l104233 := by
  have f0 : InstrSpec 0x30004233 [0x48, 0x39, 0xF1] (fun s => s.RIP = 0x30004233) (cmpR64R64Effect 0x30004233 1 6)
      [.gpr 1, .gpr 6] [] [.flags, .rip] :=
    (cmpR64R64Effect_footprint 0x30004233 1 6).toInstrSpec (cmp_r64_r64_effect_step 0x30004233 0x48 0xf1 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.flag .CF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004236) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jcc (n := 55) (jcc_rel32_effect_step 0x30004236 3 0x123) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem block_l104233 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l104233 :=
  Rest.liftedBlock (rest_l104233 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l104233 x hx)

theorem rest_l10423c [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x3000423c bytes_l10423c) (entryMap (live .l10423c))
      20 0x3000423c bytes_l10423c b_l10423c := by
  have f0 : InstrSpec 0x3000423c [0x44, 0x0F, 0xB7, 0x54, 0x57, 0x0A] (LoadPre 0x3000423c (fun s => AddrMode.addr (.sib 7 (some 2) 1 (.d8 0xa)) s (0x3000423c + BitVec.ofNat 64 6)) 2) (movzxR32M16Effect 0x3000423c 6 10 (.sib 7 (some 2) 1 (.d8 0xa)))
      [.gpr 7, .gpr 2] [] [.reg 10, .rip] :=
    (movzxR32M16Effect_footprint 0x3000423c 6 10 (.sib 7 (some 2) 1 (.d8 0xa))).toInstrSpec (movzx_r32_m16_rex_effect_step 0x3000423c 0x44 (by decide) 2 (.sib 7 (some 2) 1 (.d8 0xa)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x30004242 [0x44, 0x89, 0xC1] (fun s => s.RIP = 0x30004242) (movR32R32Effect 0x30004242 3 1 8)
      [.gpr 8] [] [.reg 1, .rip] :=
    (movR32R32Effect_footprint 0x30004242 3 1 8).toInstrSpec (mov_r32_r32_rex_effect_step 0x30004242 0x44 0xc1 (by decide) (by decide)) pre_rip
  have f2 : InstrSpec 0x30004245 [0x66, 0x41, 0xD3, 0xCA] (fun s => s.RIP = 0x30004245) (rorR16ClEffect 0x30004245 4 10)
      [.gpr 10, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    (rorR16ClEffect_footprint 0x30004245 4 10).toInstrSpec (ror_r16_cl_rex_effect_step 0x30004245 0x41 0xca (by decide) (by decide) (by decide)) pre_rip
  have f3 : InstrSpec 0x30004249 [0x41, 0x81, 0xE2, 0x11, 0x11, 0x00, 0x00] (fun s => s.RIP = 0x30004249) (andR32Imm32Effect 0x30004249 7 10 0x1111)
      [.gpr 10] [] [.reg 10, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x30004249 7 10 0x1111).toInstrSpec (and_r32_imm32_rex_effect_step 0x30004249 0x41 0xe2 0x1111 (by decide) (by decide) (by decide)) pre_rip
  have f4 : InstrSpec 0x30004250 [0x66, 0x46, 0x33, 0x14, 0x4F] (LoadPre 0x30004250 (fun s => AddrMode.addr (.sib 7 (some 9) 1 .none) s (0x30004250 + BitVec.ofNat 64 5)) 2) (xorR16M16Effect 0x30004250 5 10 (.sib 7 (some 9) 1 .none))
      [.gpr 10, .gpr 7, .gpr 9] [] [.reg 10, .flags, .rip] :=
    (xorR16M16Effect_footprint 0x30004250 5 10 (.sib 7 (some 9) 1 .none)).toInstrSpec (xor_r16_m16_rex_effect_step 0x30004250 0x46 (by decide) 2 (.sib 7 (some 9) 1 .none) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x30004255 [0x43, 0x8D, 0x0C, 0x12] (fun s => s.RIP = 0x30004255) (leaR32Effect 0x30004255 4 1 (.sib 10 (some 10) 0 .none))
      [.gpr 10, .gpr 10] [] [.reg 1, .rip] :=
    (leaR32Effect_footprint 0x30004255 4 1 (.sib 10 (some 10) 0 .none)).toInstrSpec (lea_r32_rex_effect_step 0x30004255 0x43 (by decide) 1 (.sib 10 (some 10) 0 .none) (by decide) (by decide) (by decide)) pre_rip
  have f6 : InstrSpec 0x30004259 [0x81, 0xE1, 0xEE, 0xEE, 0xFF, 0xFF] (fun s => s.RIP = 0x30004259) (andR32Imm32Effect 0x30004259 6 1 0xffffeeee)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x30004259 6 1 0xffffeeee).toInstrSpec (and_r32_imm32_effect_step 0x30004259 0xe1 0xffffeeee (by decide) (by decide)) pre_rip
  have f7 : InstrSpec 0x3000425f [0x46, 0x8D, 0x0C, 0x95, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x3000425f) (leaR32Effect 0x3000425f 8 9 (.abs (some 10) 2 0x0))
      [.gpr 10] [] [.reg 9, .rip] :=
    (leaR32Effect_footprint 0x3000425f 8 9 (.abs (some 10) 2 0x0)).toInstrSpec (lea_r32_rex_effect_step 0x3000425f 0x46 (by decide) 1 (.abs (some 10) 2 0x0) (by decide) (by decide) (by decide)) pre_rip
  have f8 : InstrSpec 0x30004267 [0x41, 0x81, 0xE1, 0xCC, 0xCC, 0xFF, 0xFF] (fun s => s.RIP = 0x30004267) (andR32Imm32Effect 0x30004267 7 9 0xffffcccc)
      [.gpr 9] [] [.reg 9, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x30004267 7 9 0xffffcccc).toInstrSpec (and_r32_imm32_rex_effect_step 0x30004267 0x41 0xe1 0xffffcccc (by decide) (by decide) (by decide)) pre_rip
  have f9 : InstrSpec 0x3000426e [0x41, 0x31, 0xC9] (fun s => s.RIP = 0x3000426e) (xorR32R32Effect 0x3000426e 3 9 1)
      [.gpr 9, .gpr 1] [] [.reg 9, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x3000426e 3 9 1).toInstrSpec (xor_r32_r32_rex_effect_step 0x3000426e 0x41 0xc9 (by decide) (by decide)) pre_rip
  have f10 : InstrSpec 0x30004271 [0x42, 0x8D, 0x0C, 0xD5, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30004271) (leaR32Effect 0x30004271 8 1 (.abs (some 10) 3 0x0))
      [.gpr 10] [] [.reg 1, .rip] :=
    (leaR32Effect_footprint 0x30004271 8 1 (.abs (some 10) 3 0x0)).toInstrSpec (lea_r32_rex_effect_step 0x30004271 0x42 (by decide) 1 (.abs (some 10) 3 0x0) (by decide) (by decide) (by decide)) pre_rip
  have f11 : InstrSpec 0x30004279 [0x81, 0xE1, 0x88, 0x88, 0xFF, 0xFF] (fun s => s.RIP = 0x30004279) (andR32Imm32Effect 0x30004279 6 1 0xffff8888)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x30004279 6 1 0xffff8888).toInstrSpec (and_r32_imm32_effect_step 0x30004279 0xe1 0xffff8888 (by decide) (by decide)) pre_rip
  have f12 : InstrSpec 0x3000427f [0x44, 0x31, 0xD1] (fun s => s.RIP = 0x3000427f) (xorR32R32Effect 0x3000427f 3 1 10)
      [.gpr 1, .gpr 10] [] [.reg 1, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x3000427f 3 1 10).toInstrSpec (xor_r32_r32_rex_effect_step 0x3000427f 0x44 0xd1 (by decide) (by decide)) pre_rip
  have f13 : InstrSpec 0x30004282 [0x44, 0x31, 0xC9] (fun s => s.RIP = 0x30004282) (xorR32R32Effect 0x30004282 3 1 9)
      [.gpr 1, .gpr 9] [] [.reg 1, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x30004282 3 1 9).toInstrSpec (xor_r32_r32_rex_effect_step 0x30004282 0x44 0xc9 (by decide) (by decide)) pre_rip
  have f14 : InstrSpec 0x30004285 [0x66, 0x89, 0x4C, 0x57, 0x0A] (StorePre 0x30004285 5 (fun s => AddrMode.addr (.sib 7 (some 2) 1 (.d8 0xa)) s (0x30004285 + BitVec.ofNat 64 5)) 2) (movM16R16Effect 0x30004285 5 1 (.sib 7 (some 2) 1 (.d8 0xa)))
      [.gpr 1, .gpr 7, .gpr 2] [] [.rip] :=
    (movM16R16Effect_footprint 0x30004285 5 1 (.sib 7 (some 2) 1 (.d8 0xa))).toInstrSpec (mov_m16_r16_effect_step 0x30004285 1 (.sib 7 (some 2) 1 (.d8 0xa)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f15 : InstrSpec 0x3000428a [0x48, 0x8D, 0x4A, 0x06] (fun s => s.RIP = 0x3000428a) (leaR64Effect 0x3000428a 1 (.base 2 (.d8 0x6)))
      [.gpr 2] [] [.reg 1, .rip] :=
    (leaR64Effect_footprint 0x3000428a 1 (.base 2 (.d8 0x6))).toInstrSpec (lea_r64_effect_step 0x3000428a 0x48 (by decide) 1 (.base 2 (.d8 0x6)) (by decide) (by decide) (by decide)) pre_rip
  have f16 : InstrSpec 0x3000428e [0x49, 0x89, 0xC9] (fun s => s.RIP = 0x3000428e) (movR64R64Effect 0x3000428e 9 1)
      [.gpr 1] [] [.reg 9, .rip] :=
    (movR64R64Effect_footprint 0x3000428e 9 1).toInstrSpec (mov_r64_r64_effect_step 0x3000428e 0x49 0xc9 (by decide) (by decide)) pre_rip
  have f17 : InstrSpec 0x30004291 [0x49, 0x29, 0xC1] (fun s => s.RIP = 0x30004291) (subR64R64Effect 0x30004291 9 0)
      [.gpr 9, .gpr 0] [] [.reg 9, .flags, .rip] :=
    (subR64R64Effect_footprint 0x30004291 9 0).toInstrSpec (sub_r64_r64_effect_step 0x30004291 0x49 0xc1 (by decide) (by decide)) pre_rip
  have f18 : InstrSpec 0x30004294 [0x49, 0x39, 0xF1] (fun s => s.RIP = 0x30004294) (cmpR64R64Effect 0x30004294 9 6)
      [.gpr 9, .gpr 6] [] [.flags, .rip] :=
    (cmpR64R64Effect_footprint 0x30004294 9 6).toInstrSpec (cmp_r64_r64_effect_step 0x30004294 0x49 0xf1 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004242) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004245) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004249) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004250) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004255) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(0, 0), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004259) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f6 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000425f) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f7 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 68) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004267) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 69) (RestInside.out (n := 69) f8 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 70) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000426e) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f9 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004271) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f10 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(0, 0), (1, 73), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004279) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f11 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(0, 0), (1, 75), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000427f) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f12 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 0), (1, 77), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004282) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f13 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 0), (1, 79), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004285) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.exec (n := 81) (ρ' := [(0, 0), (1, 79), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000428a) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 82) (RestInside.out (n := 82) f15 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 83) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000428e) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 84) (RestInside.out (n := 84) f16 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 85) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 84), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004291) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 86) (RestInside.out (n := 86) f17 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 87) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 86), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004294) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 88) (RestInside.out (n := 88) f18 (.flag .CF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 89) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 86), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 88), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004297) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jcc (n := 90) (jcc_rel32_effect_step 0x30004297 3 0xb0) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem block_l10423c [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l10423c :=
  Rest.liftedBlock (rest_l10423c code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l10423c x hx)

theorem rest_l10429d [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x3000429d bytes_l10429d) (entryMap (live .l10429d))
      2 0x3000429d bytes_l10429d b_l10429d := by
  have f0 : InstrSpec 0x3000429d [0x48, 0x39, 0xF1] (fun s => s.RIP = 0x3000429d) (cmpR64R64Effect 0x3000429d 1 6)
      [.gpr 1, .gpr 6] [] [.flags, .rip] :=
    (cmpR64R64Effect_footprint 0x3000429d 1 6).toInstrSpec (cmp_r64_r64_effect_step 0x3000429d 0x48 0xf1 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.flag .CF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300042a0) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jcc (n := 55) (jcc_rel32_effect_step 0x300042a0 3 0xb9) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem block_l10429d [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l10429d :=
  Rest.liftedBlock (rest_l10429d code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l10429d x hx)

theorem rest_l1042a6 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x300042a6 bytes_l1042a6) (entryMap (live .l1042a6))
      20 0x300042a6 bytes_l1042a6 b_l1042a6 := by
  have f0 : InstrSpec 0x300042a6 [0x44, 0x0F, 0xB7, 0x54, 0x57, 0x0C] (LoadPre 0x300042a6 (fun s => AddrMode.addr (.sib 7 (some 2) 1 (.d8 0xc)) s (0x300042a6 + BitVec.ofNat 64 6)) 2) (movzxR32M16Effect 0x300042a6 6 10 (.sib 7 (some 2) 1 (.d8 0xc)))
      [.gpr 7, .gpr 2] [] [.reg 10, .rip] :=
    (movzxR32M16Effect_footprint 0x300042a6 6 10 (.sib 7 (some 2) 1 (.d8 0xc))).toInstrSpec (movzx_r32_m16_rex_effect_step 0x300042a6 0x44 (by decide) 2 (.sib 7 (some 2) 1 (.d8 0xc)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x300042ac [0x44, 0x89, 0xC1] (fun s => s.RIP = 0x300042ac) (movR32R32Effect 0x300042ac 3 1 8)
      [.gpr 8] [] [.reg 1, .rip] :=
    (movR32R32Effect_footprint 0x300042ac 3 1 8).toInstrSpec (mov_r32_r32_rex_effect_step 0x300042ac 0x44 0xc1 (by decide) (by decide)) pre_rip
  have f2 : InstrSpec 0x300042af [0x66, 0x41, 0xD3, 0xCA] (fun s => s.RIP = 0x300042af) (rorR16ClEffect 0x300042af 4 10)
      [.gpr 10, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    (rorR16ClEffect_footprint 0x300042af 4 10).toInstrSpec (ror_r16_cl_rex_effect_step 0x300042af 0x41 0xca (by decide) (by decide) (by decide)) pre_rip
  have f3 : InstrSpec 0x300042b3 [0x41, 0x81, 0xE2, 0x11, 0x11, 0x00, 0x00] (fun s => s.RIP = 0x300042b3) (andR32Imm32Effect 0x300042b3 7 10 0x1111)
      [.gpr 10] [] [.reg 10, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x300042b3 7 10 0x1111).toInstrSpec (and_r32_imm32_rex_effect_step 0x300042b3 0x41 0xe2 0x1111 (by decide) (by decide) (by decide)) pre_rip
  have f4 : InstrSpec 0x300042ba [0x66, 0x46, 0x33, 0x14, 0x4F] (LoadPre 0x300042ba (fun s => AddrMode.addr (.sib 7 (some 9) 1 .none) s (0x300042ba + BitVec.ofNat 64 5)) 2) (xorR16M16Effect 0x300042ba 5 10 (.sib 7 (some 9) 1 .none))
      [.gpr 10, .gpr 7, .gpr 9] [] [.reg 10, .flags, .rip] :=
    (xorR16M16Effect_footprint 0x300042ba 5 10 (.sib 7 (some 9) 1 .none)).toInstrSpec (xor_r16_m16_rex_effect_step 0x300042ba 0x46 (by decide) 2 (.sib 7 (some 9) 1 .none) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x300042bf [0x43, 0x8D, 0x0C, 0x12] (fun s => s.RIP = 0x300042bf) (leaR32Effect 0x300042bf 4 1 (.sib 10 (some 10) 0 .none))
      [.gpr 10, .gpr 10] [] [.reg 1, .rip] :=
    (leaR32Effect_footprint 0x300042bf 4 1 (.sib 10 (some 10) 0 .none)).toInstrSpec (lea_r32_rex_effect_step 0x300042bf 0x43 (by decide) 1 (.sib 10 (some 10) 0 .none) (by decide) (by decide) (by decide)) pre_rip
  have f6 : InstrSpec 0x300042c3 [0x81, 0xE1, 0xEE, 0xEE, 0xFF, 0xFF] (fun s => s.RIP = 0x300042c3) (andR32Imm32Effect 0x300042c3 6 1 0xffffeeee)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x300042c3 6 1 0xffffeeee).toInstrSpec (and_r32_imm32_effect_step 0x300042c3 0xe1 0xffffeeee (by decide) (by decide)) pre_rip
  have f7 : InstrSpec 0x300042c9 [0x46, 0x8D, 0x0C, 0x95, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x300042c9) (leaR32Effect 0x300042c9 8 9 (.abs (some 10) 2 0x0))
      [.gpr 10] [] [.reg 9, .rip] :=
    (leaR32Effect_footprint 0x300042c9 8 9 (.abs (some 10) 2 0x0)).toInstrSpec (lea_r32_rex_effect_step 0x300042c9 0x46 (by decide) 1 (.abs (some 10) 2 0x0) (by decide) (by decide) (by decide)) pre_rip
  have f8 : InstrSpec 0x300042d1 [0x41, 0x81, 0xE1, 0xCC, 0xCC, 0xFF, 0xFF] (fun s => s.RIP = 0x300042d1) (andR32Imm32Effect 0x300042d1 7 9 0xffffcccc)
      [.gpr 9] [] [.reg 9, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x300042d1 7 9 0xffffcccc).toInstrSpec (and_r32_imm32_rex_effect_step 0x300042d1 0x41 0xe1 0xffffcccc (by decide) (by decide) (by decide)) pre_rip
  have f9 : InstrSpec 0x300042d8 [0x41, 0x31, 0xC9] (fun s => s.RIP = 0x300042d8) (xorR32R32Effect 0x300042d8 3 9 1)
      [.gpr 9, .gpr 1] [] [.reg 9, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x300042d8 3 9 1).toInstrSpec (xor_r32_r32_rex_effect_step 0x300042d8 0x41 0xc9 (by decide) (by decide)) pre_rip
  have f10 : InstrSpec 0x300042db [0x42, 0x8D, 0x0C, 0xD5, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x300042db) (leaR32Effect 0x300042db 8 1 (.abs (some 10) 3 0x0))
      [.gpr 10] [] [.reg 1, .rip] :=
    (leaR32Effect_footprint 0x300042db 8 1 (.abs (some 10) 3 0x0)).toInstrSpec (lea_r32_rex_effect_step 0x300042db 0x42 (by decide) 1 (.abs (some 10) 3 0x0) (by decide) (by decide) (by decide)) pre_rip
  have f11 : InstrSpec 0x300042e3 [0x81, 0xE1, 0x88, 0x88, 0xFF, 0xFF] (fun s => s.RIP = 0x300042e3) (andR32Imm32Effect 0x300042e3 6 1 0xffff8888)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x300042e3 6 1 0xffff8888).toInstrSpec (and_r32_imm32_effect_step 0x300042e3 0xe1 0xffff8888 (by decide) (by decide)) pre_rip
  have f12 : InstrSpec 0x300042e9 [0x44, 0x31, 0xD1] (fun s => s.RIP = 0x300042e9) (xorR32R32Effect 0x300042e9 3 1 10)
      [.gpr 1, .gpr 10] [] [.reg 1, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x300042e9 3 1 10).toInstrSpec (xor_r32_r32_rex_effect_step 0x300042e9 0x44 0xd1 (by decide) (by decide)) pre_rip
  have f13 : InstrSpec 0x300042ec [0x44, 0x31, 0xC9] (fun s => s.RIP = 0x300042ec) (xorR32R32Effect 0x300042ec 3 1 9)
      [.gpr 1, .gpr 9] [] [.reg 1, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x300042ec 3 1 9).toInstrSpec (xor_r32_r32_rex_effect_step 0x300042ec 0x44 0xc9 (by decide) (by decide)) pre_rip
  have f14 : InstrSpec 0x300042ef [0x66, 0x89, 0x4C, 0x57, 0x0C] (StorePre 0x300042ef 5 (fun s => AddrMode.addr (.sib 7 (some 2) 1 (.d8 0xc)) s (0x300042ef + BitVec.ofNat 64 5)) 2) (movM16R16Effect 0x300042ef 5 1 (.sib 7 (some 2) 1 (.d8 0xc)))
      [.gpr 1, .gpr 7, .gpr 2] [] [.rip] :=
    (movM16R16Effect_footprint 0x300042ef 5 1 (.sib 7 (some 2) 1 (.d8 0xc))).toInstrSpec (mov_m16_r16_effect_step 0x300042ef 1 (.sib 7 (some 2) 1 (.d8 0xc)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f15 : InstrSpec 0x300042f4 [0x48, 0x8D, 0x4A, 0x07] (fun s => s.RIP = 0x300042f4) (leaR64Effect 0x300042f4 1 (.base 2 (.d8 0x7)))
      [.gpr 2] [] [.reg 1, .rip] :=
    (leaR64Effect_footprint 0x300042f4 1 (.base 2 (.d8 0x7))).toInstrSpec (lea_r64_effect_step 0x300042f4 0x48 (by decide) 1 (.base 2 (.d8 0x7)) (by decide) (by decide) (by decide)) pre_rip
  have f16 : InstrSpec 0x300042f8 [0x49, 0x89, 0xC9] (fun s => s.RIP = 0x300042f8) (movR64R64Effect 0x300042f8 9 1)
      [.gpr 1] [] [.reg 9, .rip] :=
    (movR64R64Effect_footprint 0x300042f8 9 1).toInstrSpec (mov_r64_r64_effect_step 0x300042f8 0x49 0xc9 (by decide) (by decide)) pre_rip
  have f17 : InstrSpec 0x300042fb [0x49, 0x29, 0xC1] (fun s => s.RIP = 0x300042fb) (subR64R64Effect 0x300042fb 9 0)
      [.gpr 9, .gpr 0] [] [.reg 9, .flags, .rip] :=
    (subR64R64Effect_footprint 0x300042fb 9 0).toInstrSpec (sub_r64_r64_effect_step 0x300042fb 0x49 0xc1 (by decide) (by decide)) pre_rip
  have f18 : InstrSpec 0x300042fe [0x49, 0x39, 0xF1] (fun s => s.RIP = 0x300042fe) (cmpR64R64Effect 0x300042fe 9 6)
      [.gpr 9, .gpr 6] [] [.flags, .rip] :=
    (cmpR64R64Effect_footprint 0x300042fe 9 6).toInstrSpec (cmp_r64_r64_effect_step 0x300042fe 0x49 0xf1 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300042ac) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 53), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300042af) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300042b3) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300042ba) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 10)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300042bf) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(0, 0), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300042c3) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f6 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300042c9) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f7 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 68) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300042d1) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 69) (RestInside.out (n := 69) f8 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 70) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300042d8) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f9 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 0), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300042db) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f10 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(0, 0), (1, 73), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300042e3) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f11 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(0, 0), (1, 75), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300042e9) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f12 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 0), (1, 77), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300042ec) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f13 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 0), (1, 79), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300042ef) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.exec (n := 81) (ρ' := [(0, 0), (1, 79), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300042f4) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 82) (RestInside.out (n := 82) f15 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 83) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300042f8) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 84) (RestInside.out (n := 84) f16 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 85) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 84), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300042fb) f16 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 86) (RestInside.out (n := 86) f17 (.reg (.gpr 9)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 87) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 86), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x300042fe) f17 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 88) (RestInside.out (n := 88) f18 (.flag .CF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 89) (ρ' := [(0, 0), (1, 82), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 86), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 88), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004301) f18 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jcc (n := 90) (jcc_rel8_effect_step 0x30004301 3 0x4a) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem block_l1042a6 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l1042a6 :=
  Rest.liftedBlock (rest_l1042a6 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l1042a6 x hx)

theorem rest_l104303 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30004303 bytes_l104303) (entryMap (live .l104303))
      2 0x30004303 bytes_l104303 b_l104303 := by
  have f0 : InstrSpec 0x30004303 [0x48, 0x39, 0xF1] (fun s => s.RIP = 0x30004303) (cmpR64R64Effect 0x30004303 1 6)
      [.gpr 1, .gpr 6] [] [.flags, .rip] :=
    (cmpR64R64Effect_footprint 0x30004303 1 6).toInstrSpec (cmp_r64_r64_effect_step 0x30004303 0x48 0xf1 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.flag .CF) (fun _ => rfl) (fun _ _ _ => rfl) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 53), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004306) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.jcc (n := 55) (jcc_rel8_effect_step 0x30004306 3 0x57) (List.cons_ne_nil _ _) (by decide) rfl (by decide) (by decide) rfl rfl

theorem block_l104303 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l104303 :=
  Rest.liftedBlock (rest_l104303 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l104303 x hx)

theorem rest_l104308 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x30004308 bytes_l104308) (entryMap (live .l104308))
      17 0x30004308 bytes_l104308 b_l104308 := by
  have f0 : InstrSpec 0x30004308 [0x0F, 0xB7, 0x44, 0x57, 0x0E] (LoadPre 0x30004308 (fun s => AddrMode.addr (.sib 7 (some 2) 1 (.d8 0xe)) s (0x30004308 + BitVec.ofNat 64 5)) 2) (movzxR32M16Effect 0x30004308 5 0 (.sib 7 (some 2) 1 (.d8 0xe)))
      [.gpr 7, .gpr 2] [] [.reg 0, .rip] :=
    (movzxR32M16Effect_footprint 0x30004308 5 0 (.sib 7 (some 2) 1 (.d8 0xe))).toInstrSpec (movzx_r32_m16_effect_step 0x30004308 0 (.sib 7 (some 2) 1 (.d8 0xe)) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f1 : InstrSpec 0x3000430d [0x44, 0x89, 0xC1] (fun s => s.RIP = 0x3000430d) (movR32R32Effect 0x3000430d 3 1 8)
      [.gpr 8] [] [.reg 1, .rip] :=
    (movR32R32Effect_footprint 0x3000430d 3 1 8).toInstrSpec (mov_r32_r32_rex_effect_step 0x3000430d 0x44 0xc1 (by decide) (by decide)) pre_rip
  have f2 : InstrSpec 0x30004310 [0x66, 0xD3, 0xC8] (fun s => s.RIP = 0x30004310) (rorR16ClEffect 0x30004310 3 0)
      [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    (rorR16ClEffect_footprint 0x30004310 3 0).toInstrSpec (ror_r16_cl_effect_step 0x30004310 0xc8 (by decide) (by decide)) pre_rip
  have f3 : InstrSpec 0x30004313 [0x25, 0x11, 0x11, 0x00, 0x00] (fun s => s.RIP = 0x30004313) (andEaxImm32Effect 0x30004313 0x1111)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    (andEaxImm32Effect_footprint 0x30004313 0x1111).toInstrSpec (and_eax_imm32_effect_step 0x30004313 0x1111) pre_rip
  have f4 : InstrSpec 0x30004318 [0x66, 0x42, 0x33, 0x04, 0x4F] (LoadPre 0x30004318 (fun s => AddrMode.addr (.sib 7 (some 9) 1 .none) s (0x30004318 + BitVec.ofNat 64 5)) 2) (xorR16M16Effect 0x30004318 5 0 (.sib 7 (some 9) 1 .none))
      [.gpr 0, .gpr 7, .gpr 9] [] [.reg 0, .flags, .rip] :=
    (xorR16M16Effect_footprint 0x30004318 5 0 (.sib 7 (some 9) 1 .none)).toInstrSpec (xor_r16_m16_rex_effect_step 0x30004318 0x42 (by decide) 0 (.sib 7 (some 9) 1 .none) (by decide) (by decide) (by decide)) (LoadPre.of_addr rfl)
  have f5 : InstrSpec 0x3000431d [0x8D, 0x0C, 0x00] (fun s => s.RIP = 0x3000431d) (leaR32Effect 0x3000431d 3 1 (.sib 0 (some 0) 0 .none))
      [.gpr 0, .gpr 0] [] [.reg 1, .rip] :=
    (leaR32Effect_footprint 0x3000431d 3 1 (.sib 0 (some 0) 0 .none)).toInstrSpec (lea_r32_effect_step 0x3000431d 1 (.sib 0 (some 0) 0 .none) (by decide) (by decide) (by decide)) pre_rip
  have f6 : InstrSpec 0x30004320 [0x81, 0xE1, 0xEE, 0xEE, 0xFF, 0xFF] (fun s => s.RIP = 0x30004320) (andR32Imm32Effect 0x30004320 6 1 0xffffeeee)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x30004320 6 1 0xffffeeee).toInstrSpec (and_r32_imm32_effect_step 0x30004320 0xe1 0xffffeeee (by decide) (by decide)) pre_rip
  have f7 : InstrSpec 0x30004326 [0x8D, 0x34, 0x85, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30004326) (leaR32Effect 0x30004326 7 6 (.abs (some 0) 2 0x0))
      [.gpr 0] [] [.reg 6, .rip] :=
    (leaR32Effect_footprint 0x30004326 7 6 (.abs (some 0) 2 0x0)).toInstrSpec (lea_r32_effect_step 0x30004326 6 (.abs (some 0) 2 0x0) (by decide) (by decide) (by decide)) pre_rip
  have f8 : InstrSpec 0x3000432d [0x81, 0xE6, 0xCC, 0xCC, 0xFF, 0xFF] (fun s => s.RIP = 0x3000432d) (andR32Imm32Effect 0x3000432d 6 6 0xffffcccc)
      [.gpr 6] [] [.reg 6, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x3000432d 6 6 0xffffcccc).toInstrSpec (and_r32_imm32_effect_step 0x3000432d 0xe6 0xffffcccc (by decide) (by decide)) pre_rip
  have f9 : InstrSpec 0x30004333 [0x31, 0xCE] (fun s => s.RIP = 0x30004333) (xorR32R32Effect 0x30004333 2 6 1)
      [.gpr 6, .gpr 1] [] [.reg 6, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x30004333 2 6 1).toInstrSpec (xor_r32_r32_effect_step 0x30004333 0xce (by decide)) pre_rip
  have f10 : InstrSpec 0x30004335 [0x8D, 0x0C, 0xC5, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = 0x30004335) (leaR32Effect 0x30004335 7 1 (.abs (some 0) 3 0x0))
      [.gpr 0] [] [.reg 1, .rip] :=
    (leaR32Effect_footprint 0x30004335 7 1 (.abs (some 0) 3 0x0)).toInstrSpec (lea_r32_effect_step 0x30004335 1 (.abs (some 0) 3 0x0) (by decide) (by decide) (by decide)) pre_rip
  have f11 : InstrSpec 0x3000433c [0x81, 0xE1, 0x88, 0x88, 0xFF, 0xFF] (fun s => s.RIP = 0x3000433c) (andR32Imm32Effect 0x3000433c 6 1 0xffff8888)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    (andR32Imm32Effect_footprint 0x3000433c 6 1 0xffff8888).toInstrSpec (and_r32_imm32_effect_step 0x3000433c 0xe1 0xffff8888 (by decide) (by decide)) pre_rip
  have f12 : InstrSpec 0x30004342 [0x31, 0xC1] (fun s => s.RIP = 0x30004342) (xorR32R32Effect 0x30004342 2 1 0)
      [.gpr 1, .gpr 0] [] [.reg 1, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x30004342 2 1 0).toInstrSpec (xor_r32_r32_effect_step 0x30004342 0xc1 (by decide)) pre_rip
  have f13 : InstrSpec 0x30004344 [0x31, 0xF1] (fun s => s.RIP = 0x30004344) (xorR32R32Effect 0x30004344 2 1 6)
      [.gpr 1, .gpr 6] [] [.reg 1, .flags, .rip] :=
    (xorR32R32Effect_footprint 0x30004344 2 1 6).toInstrSpec (xor_r32_r32_effect_step 0x30004344 0xf1 (by decide)) pre_rip
  have f14 : InstrSpec 0x30004346 [0x66, 0x89, 0x4C, 0x57, 0x0E] (StorePre 0x30004346 5 (fun s => AddrMode.addr (.sib 7 (some 2) 1 (.d8 0xe)) s (0x30004346 + BitVec.ofNat 64 5)) 2) (movM16R16Effect 0x30004346 5 1 (.sib 7 (some 2) 1 (.d8 0xe)))
      [.gpr 1, .gpr 7, .gpr 2] [] [.rip] :=
    (movM16R16Effect_footprint 0x30004346 5 1 (.sib 7 (some 2) 1 (.d8 0xe))).toInstrSpec (mov_m16_r16_effect_step 0x30004346 1 (.sib 7 (some 2) 1 (.d8 0xe)) (by decide) (by decide) (by decide)) (StorePre.of_addr rfl)
  have f15 : InstrSpec 0x3000434b [0x58] (PopPre 0x3000434b) (popR64Effect 0x3000434b 1 0)
      [.gpr 4] [] [.reg 0, .reg 4, .rip] :=
    (popR64Effect_footprint 0x3000434b 1 0).toInstrSpec (pop_r64_effect_step 0x3000434b 0x58 (by decide) (by decide)) (LoadPre.of_stateOf (by aes_lift_reads))
  have f16 : InstrSpec 0x3000434c [0xC3] (RetPre 0x3000434c) (retEffect)
      [.gpr 4] [] [.reg 4, .rip] :=
    (retEffect_footprint 0x3000434c).toInstrSpec (ret_effect_step 0x3000434c) (RetPre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(0, 53), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000430d) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(0, 53), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004310) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(0, 57), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004313) f2 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 59) (RestInside.out (n := 59) f3 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 60) (ρ' := [(0, 59), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004318) f3 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 61) (RestInside.out (n := 61) f4 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 62) (ρ' := [(0, 61), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000431d) f4 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 63) (RestInside.out (n := 63) f5 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 64) (ρ' := [(0, 61), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004320) f5 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 65) (RestInside.out (n := 65) f6 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 66) (ρ' := [(0, 61), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004326) f6 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 67) (RestInside.out (n := 67) f7 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 68) (ρ' := [(0, 61), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 67), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000432d) f7 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 69) (RestInside.out (n := 69) f8 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 70) (ρ' := [(0, 61), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 69), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004333) f8 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 71) (RestInside.out (n := 71) f9 (.reg (.gpr 6)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 72) (ρ' := [(0, 61), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004335) f9 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 73) (RestInside.out (n := 73) f10 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 74) (ρ' := [(0, 61), (1, 73), (2, 2), (3, 3), (4, 4), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000433c) f10 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 75) (RestInside.out (n := 75) f11 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 76) (ρ' := [(0, 61), (1, 75), (2, 2), (3, 3), (4, 4), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004342) f11 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 77) (RestInside.out (n := 77) f12 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 78) (ρ' := [(0, 61), (1, 77), (2, 2), (3, 3), (4, 4), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004344) f12 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 79) (RestInside.out (n := 79) f13 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 80) (ρ' := [(0, 61), (1, 79), (2, 2), (3, 3), (4, 4), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004346) f13 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 81) (RestInside.exec (n := 81) (ρ' := [(0, 61), (1, 79), (2, 2), (3, 3), (4, 4), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000434b) f14 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  refine Rest.ofInside (n := 82) (RestInside.out (n := 82) f15 (.reg (.gpr 0)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.out (n := 83) f15 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_
  refine RestInside.exec (n := 84) (ρ' := [(0, 82), (1, 79), (2, 2), (3, 3), (4, 83), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x3000434c) f15 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 85) (RestInside.out (n := 85) f16 (.target) trivial (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.out (n := 86) f16 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_
  exact RestInside.ret (n := 87) (ρ' := [(0, 82), (1, 79), (2, 2), (3, 3), (4, 86), (5, 5), (6, 71), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) f16 (by decide) rfl rfl rfl (by decide)

theorem block_l104308 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l104308 :=
  Rest.liftedBlock (rest_l104308 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l104308 x hx)

theorem rest_l10434d [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x3000434d bytes_l10434d) (entryMap (live .l10434d))
      3 0x3000434d bytes_l10434d b_l10434d := by
  have f0 : InstrSpec 0x3000434d [0x4C, 0x89, 0xCF] (fun s => s.RIP = 0x3000434d) (movR64R64Effect 0x3000434d 7 9)
      [.gpr 9] [] [.reg 7, .rip] :=
    (movR64R64Effect_footprint 0x3000434d 7 9).toInstrSpec (mov_r64_r64_effect_step 0x3000434d 0x4c 0xcf (by decide) (by decide)) pre_rip
  have f1 : InstrSpec 0x30004350 [0x48, 0xC7, 0xC2, 0x28, 0x10, 0x0, 0x31] (fun s => s.RIP = 0x30004350) (movR64Imm32Effect 0x30004350 2 0x31001028)
      [] [] [.reg 2, .rip] :=
    (movR64Imm32Effect_footprint 0x30004350 2 0x31001028).toInstrSpec (mov_r64_imm32_effect_step 0x30004350 0x48 0xc2 (by decide) (by decide) (by decide) 0x31001028) pre_rip
  have f2 : InstrSpec 0x30004357 [0xE8, 0xDB, 0xF4, 0xFF, 0xFF] (PushPre 0x30004357 5) (callEffect (fun _ => 0x30003837) 0x3000435c)
      [.gpr 4] [] [.reg 4, .rip] :=
    (callEffect_footprint 0x30004357 0x30003837 0x3000435c).toInstrSpec (call_rel32_effect_step 0x30004357 0xfffff4db (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(4, 4), (5, 5), (6, 6), (7, 53), (9, 9)]) (p' := 0x30004350) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(2, 55), (4, 4), (5, 5), (6, 6), (7, 53), (9, 9)]) (p' := 0x30004357) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(2, 55), (4, 57), (5, 5), (6, 6), (7, 53), (9, 9)]) (p' := 0x30003837) f2 (fun _ _ => rfl) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 59) (by decide) (by decide) rfl rfl

theorem block_l10434d [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l10434d :=
  Rest.liftedBlock (rest_l10434d code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l10434d x hx)

theorem rest_l10435c [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x3000435c bytes_l10435c) (entryMap (live .l10435c))
      1 0x3000435c bytes_l10435c b_l10435c := by
  have f0 : InstrSpec 0x3000435c [0x48, 0x89, 0xD1] (fun s => s.RIP = 0x3000435c) (movR64R64Effect 0x3000435c 1 2)
      [.gpr 2] [] [.reg 1, .rip] :=
    (movR64R64Effect_footprint 0x3000435c 1 2).toInstrSpec (mov_r64_r64_effect_step 0x3000435c 0x48 0xd1 (by decide) (by decide)) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 1)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(1, 53), (2, 2), (4, 4), (5, 5), (6, 6)]) (p' := 0x3000435f) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  exact Rest.br (n := 55) (by decide) rfl

theorem block_l10435c [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l10435c :=
  Rest.liftedBlock (rest_l10435c code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l10435c x hx)

theorem rest_l10435f [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x3000435f bytes_l10435f) (entryMap (live .l10435f))
      3 0x3000435f bytes_l10435f b_l10435f := by
  have f0 : InstrSpec 0x3000435f [0x48, 0x89, 0xCF] (fun s => s.RIP = 0x3000435f) (movR64R64Effect 0x3000435f 7 1)
      [.gpr 1] [] [.reg 7, .rip] :=
    (movR64R64Effect_footprint 0x3000435f 7 1).toInstrSpec (mov_r64_r64_effect_step 0x3000435f 0x48 0xcf (by decide) (by decide)) pre_rip
  have f1 : InstrSpec 0x30004362 [0x48, 0xC7, 0xC2, 0x40, 0x10, 0x0, 0x31] (fun s => s.RIP = 0x30004362) (movR64Imm32Effect 0x30004362 2 0x31001040)
      [] [] [.reg 2, .rip] :=
    (movR64Imm32Effect_footprint 0x30004362 2 0x31001040).toInstrSpec (mov_r64_imm32_effect_step 0x30004362 0x48 0xc2 (by decide) (by decide) (by decide) 0x31001040) pre_rip
  have f2 : InstrSpec 0x30004369 [0xE8, 0xC9, 0xF4, 0xFF, 0xFF] (PushPre 0x30004369 5) (callEffect (fun _ => 0x30003837) 0x3000436e)
      [.gpr 4] [] [.reg 4, .rip] :=
    (callEffect_footprint 0x30004369 0x30003837 0x3000436e).toInstrSpec (call_rel32_effect_step 0x30004369 0xfffff4c9 (by decide)) (StorePre.of_stateOf (by aes_lift_reads))
  refine Rest.ofInside (n := 53) (RestInside.out (n := 53) f0 (.reg (.gpr 7)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 54) (ρ' := [(1, 1), (4, 4), (5, 5), (6, 6), (7, 53)]) (p' := 0x30004362) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 55) (RestInside.out (n := 55) f1 (.reg (.gpr 2)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 56) (ρ' := [(1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 53)]) (p' := 0x30004369) f1 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_
  refine Rest.ofInside (n := 57) (RestInside.out (n := 57) f2 (.reg (.gpr 4)) ⟨rfl, by decide, by decide⟩ (fun h => nomatch h) rfl ?_) (List.cons_ne_nil _ _)
  refine RestInside.exec (n := 58) (ρ' := [(1, 1), (2, 55), (4, 57), (5, 5), (6, 6), (7, 53)]) (p' := 0x30003837) f2 (fun _ _ => rfl) (.inl rfl) rfl rfl ?_
  exact Rest.call (n := 59) (by decide) (by decide) rfl rfl

theorem block_l10435f [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l10435f :=
  Rest.liftedBlock (rest_l10435f code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l10435f x hx)

theorem rest_l10436e [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x3000436e bytes_l10436e) (entryMap (live .l10436e))
      1 0x3000436e bytes_l10436e b_l10436e := by
  have f0 : InstrSpec 0x3000436e [0x66, 0x90] (fun s => s.RIP = 0x3000436e) (fun _ => nopEffect 0x3000436e 2)
      [] [] [.rip] :=
    (nopEffect_footprint 0x3000436e 2).toInstrSpec (nop_66_effect_step 0x3000436e) pre_rip
  refine Rest.ofInside (n := 53) (RestInside.exec (n := 53) (ρ' := [(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (39, 39), (50, 50), (51, 51)]) (p' := 0x30004370) f0 (fun _ _ => rfl) (.inr (by decide)) rfl rfl ?_) (List.cons_ne_nil _ _)
  exact Rest.br (n := 54) (by decide) rfl

theorem block_l10436e [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l10436e :=
  Rest.liftedBlock (rest_l10436e code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l10436e x hx)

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
