import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.StackBlock
import ProvableZdr.Gate.CryptoBridge.Walk.P256TableFacts

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

open scoped StackBlock

theorem yFieldSetup : StackBlock table 760 3360 19 0x110790 0x11081b := by
  stack_load ⟨0x110790,8,.sib 4 none 0 (.d32 192),64,0⟩ at 192
  stack_store ⟨0x110798,5,.sib 4 none 0 (.d8 120),64,.move (.reg 0)⟩ at 120
  stack_load ⟨0x11079d,8,.sib 4 none 0 (.d32 184),64,0⟩ at 184
  stack_store ⟨0x1107a5,5,.sib 4 none 0 (.d8 112),64,.move (.reg 0)⟩ at 112
  stack_load ⟨0x1107aa,8,.sib 4 none 0 (.d32 168),64,0⟩ at 168
  stack_load ⟨0x1107b2,8,.sib 4 none 0 (.d32 176),64,1⟩ at 176
  stack_store ⟨0x1107ba,5,.sib 4 none 0 (.d8 104),64,.move (.reg 1)⟩ at 104
  stack_store ⟨0x1107bf,5,.sib 4 none 0 (.d8 96),64,.move (.reg 0)⟩ at 96
  stack_reg 0x1107c7
  stack_store ⟨0x1107c7,5,.sib 4 none 0 (.d8 12),32,.move (.reg 14)⟩ at 12
  stack_store ⟨0x1107cc,7,.sib 4 none 0 (.d32 128),8,.move (.reg 1)⟩ at 128
  stack_store ⟨0x1107d3,12,.sib 4 none 0 (.d32 632),64,.move (.imm 0)⟩ at 632
  stack_store ⟨0x1107df,12,.sib 4 none 0 (.d32 624),64,.move (.imm 0)⟩ at 624
  stack_store ⟨0x1107eb,12,.sib 4 none 0 (.d32 616),64,.move (.imm 0)⟩ at 616
  stack_store ⟨0x1107f7,12,.sib 4 none 0 (.d32 608),64,.move (.imm 0)⟩ at 608
  stack_reg 0x11080b
  stack_reg 0x110813
  stack_reg 0x110818
  stack_reg 0x11081b
  exact .stop

theorem xFieldSetup : StackBlock table 760 3360 18 0x11095f 0x1109f5 := by
  stack_load ⟨0x11095f,8,.sib 4 none 0 (.d32 400),64,0⟩ at 400
  stack_store ⟨0x110967,8,.sib 4 none 0 (.d32 192),64,.move (.reg 0)⟩ at 192
  stack_load ⟨0x11096f,8,.sib 4 none 0 (.d32 392),64,0⟩ at 392
  stack_store ⟨0x110977,8,.sib 4 none 0 (.d32 184),64,.move (.reg 0)⟩ at 184
  stack_load ⟨0x11097f,8,.sib 4 none 0 (.d32 376),64,0⟩ at 376
  stack_load ⟨0x110987,8,.sib 4 none 0 (.d32 384),64,1⟩ at 384
  stack_store ⟨0x11098f,8,.sib 4 none 0 (.d32 176),64,.move (.reg 1)⟩ at 176
  stack_store ⟨0x110997,8,.sib 4 none 0 (.d32 168),64,.move (.reg 0)⟩ at 168
  stack_store ⟨0x11099f,8,.sib 4 none 0 (.d32 200),8,.move (.reg 15)⟩ at 200
  stack_store ⟨0x1109a7,12,.sib 4 none 0 (.d32 272),64,.move (.imm 0)⟩ at 272
  stack_store ⟨0x1109b3,12,.sib 4 none 0 (.d32 264),64,.move (.imm 0)⟩ at 264
  stack_store ⟨0x1109bf,12,.sib 4 none 0 (.d32 256),64,.move (.imm 0)⟩ at 256
  stack_store ⟨0x1109cb,12,.sib 4 none 0 (.d32 248),64,.move (.imm 0)⟩ at 248
  stack_reg 0x1109df
  stack_reg 0x1109e7
  stack_reg 0x1109ef
  stack_reg 0x1109f2
  stack_reg 0x1109f5
  exact .stop

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
