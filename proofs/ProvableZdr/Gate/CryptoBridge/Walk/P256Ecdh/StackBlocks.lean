import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.StackMoves

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

local macro "ecdh_load_row " x:term:arg " from " p:term:arg " at " d:num " below " off:num : term =>
  `(RegisterEffect.AtPC.stackLoadAtDepth (w := .ecdh) (by decide) _ (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption) $x
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) $p (displacement := $d) (offset := $off)
    (fun _ => rfl) rfl (by decide) (by decide) (by decide))

local macro "ecdh_store_row " x:term:arg " from " p:term:arg " at " d:num " below " off:num : term =>
  `(ecdh_stack_move _ (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) $x (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl
    $p (disp := $d) (off := $off) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)

section
variable {h e ret state initial args f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp src in
/-- Clear the zero scalar and set the five registers for conditional selection. -/
theorem ecdh_select_arguments {tick s live} (base : EcdhAt v tick 0x106892 live)
    (path : Advances (returnBoundary initial) tick initial s) (ip : s.RIP = 0x106892)
    (rsp : stackPtr s = stackPtr initial-504) : EcdhLocated v (tick+10) live 0x1068d2 504 := by
  have p0 := ecdh_locate v base path ip (depth := 504) rsp
  have p1 : EcdhLocated v (tick+1) live 0x10689b 504 :=
    ecdh_store_row ⟨0x106892,9,.sib 4 none 0 (.d8 72),64,.move (.imm 0)⟩ from p0 at 72 below 432
  have p2 : EcdhLocated v (tick+2) live 0x1068a4 504 :=
    ecdh_store_row ⟨0x10689b,9,.sib 4 none 0 (.d8 64),64,.move (.imm 0)⟩ from p1 at 64 below 440
  have p3 : EcdhLocated v (tick+3) live 0x1068ad 504 :=
    ecdh_store_row ⟨0x1068a4,9,.sib 4 none 0 (.d8 56),64,.move (.imm 0)⟩ from p2 at 56 below 448
  have p4 : EcdhLocated v (tick+4) live 0x1068b6 504 :=
    ecdh_store_row ⟨0x1068ad,9,.sib 4 none 0 (.d8 48),64,.move (.imm 0)⟩ from p3 at 48 below 456
  have p5 : EcdhLocated v (tick+5) live 0x1068bd 504 :=
    ecdh_load_row ⟨0x1068b6,7,.sib 4 none 0 (.d32 408),32,5⟩ from p4 at 408 below 96
  have a5 : EcdhAt v (tick+5) 0x1068bd live := ⟨p5.paired,fun here => (p5.position here).1⟩
  have a6next : EcdhAt v (tick+6) 0x1068c5 live := a5.step (w := .ecdh) (by decide) v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p6 := RegisterEffect.AtPC.withStack src p5 a6next ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a6 : EcdhAt v (tick+6) 0x1068c5 live := ⟨p6.paired,fun here => (p6.position here).1⟩
  have a7next : EcdhAt v (tick+7) 0x1068ca live := a6.step (w := .ecdh) (by decide) v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p7 := RegisterEffect.AtPC.withStack src p6 a7next ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a7 : EcdhAt v (tick+7) 0x1068ca live := ⟨p7.paired,fun here => (p7.position here).1⟩
  have a8next : EcdhAt v (tick+8) 0x1068cd live := a7.step (w := .ecdh) (by decide) v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p8 := RegisterEffect.AtPC.withStack src p7 a8next ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a8 : EcdhAt v (tick+8) 0x1068cd live := ⟨p8.paired,fun here => (p8.position here).1⟩
  have a9next : EcdhAt v (tick+9) 0x1068d0 live := a8.step (w := .ecdh) (by decide) v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p9 := RegisterEffect.AtPC.withStack src p8 a9next ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a9 : EcdhAt v (tick+9) 0x1068d0 live := ⟨p9.paired,fun here => (p9.position here).1⟩
  have a10next : EcdhAt v (tick+10) 0x1068d2 live := a9.step (w := .ecdh) (by decide) v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p10 := RegisterEffect.AtPC.withStack src p9 a10next ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  exact p10

include v rc ep call machine valid fp src in
/-- Clear the comparison operand and prepare the scalar equality test. -/
theorem ecdh_zero_arguments {tick s live} (base : EcdhAt v tick 0x1068d7 live)
    (path : Advances (returnBoundary initial) tick initial s) (ip : s.RIP = 0x1068d7)
    (rsp : stackPtr s = stackPtr initial-504) : EcdhAt v (tick+6) 0x106912 live := by
  have p0 := ecdh_locate v base path ip (depth := 504) rsp
  have p1 : EcdhLocated v (tick+1) live 0x1068e3 504 :=
    ecdh_store_row ⟨0x1068d7,12,.sib 4 none 0 (.d32 192),64,.move (.imm 0)⟩ from p0 at 192 below 312
  have p2 : EcdhLocated v (tick+2) live 0x1068ef 504 :=
    ecdh_store_row ⟨0x1068e3,12,.sib 4 none 0 (.d32 184),64,.move (.imm 0)⟩ from p1 at 184 below 320
  have p3 : EcdhLocated v (tick+3) live 0x1068fb 504 :=
    ecdh_store_row ⟨0x1068ef,12,.sib 4 none 0 (.d32 176),64,.move (.imm 0)⟩ from p2 at 176 below 328
  have p4 : EcdhLocated v (tick+4) live 0x106907 504 :=
    ecdh_store_row ⟨0x1068fb,12,.sib 4 none 0 (.d32 168),64,.move (.imm 0)⟩ from p3 at 168 below 336
  have a4 : EcdhAt v (tick+4) 0x106907 live := ⟨p4.paired,fun here => (p4.position here).1⟩
  have a5next : EcdhAt v (tick+5) 0x10690f live := a4.step (w := .ecdh) (by decide) v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p5 := RegisterEffect.AtPC.withStack src p4 a5next ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a5 : EcdhAt v (tick+5) 0x10690f live := ⟨p5.paired,fun here => (p5.position here).1⟩
  have a6next : EcdhAt v (tick+6) 0x106912 live := a5.step (w := .ecdh) (by decide) v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p6 := RegisterEffect.AtPC.withStack src p5 a6next ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  exact ⟨p6.paired,fun here => (p6.position here).1⟩

include v rc ep call machine valid fp src in
/-- Save the selected limbs and combine the scalar range and nonzero decisions. -/
theorem ecdh_save_scalar {tick s live} (base : EcdhAt v tick 0x106923 live)
    (path : Advances (returnBoundary initial) tick initial s) (ip : s.RIP = 0x106923)
    (rsp : stackPtr s = stackPtr initial-504) : EcdhAt v (tick+10) 0x106969 GuardOp.live := by
  have p0 := ecdh_locate v base path ip (depth := 504) rsp
  have p1 : EcdhLocated v (tick+1) live 0x10692b 504 :=
    ecdh_load_row ⟨0x106923,8,.sib 4 none 0 (.d32 240),64,1⟩ from p0 at 240 below 264
  have p2 : EcdhLocated v (tick+2) live 0x106933 504 :=
    ecdh_load_row ⟨0x10692b,8,.sib 4 none 0 (.d32 248),64,2⟩ from p1 at 248 below 256
  have p3 : EcdhLocated v (tick+3) live 0x10693b 504 :=
    ecdh_store_row ⟨0x106933,8,.sib 4 none 0 (.d32 312),64,.move (.reg 1)⟩ from p2 at 312 below 192
  have p4 : EcdhLocated v (tick+4) live 0x106943 504 :=
    ecdh_store_row ⟨0x10693b,8,.sib 4 none 0 (.d32 320),64,.move (.reg 2)⟩ from p3 at 320 below 184
  have p5 : EcdhLocated v (tick+5) live 0x10694b 504 :=
    ecdh_load_row ⟨0x106943,8,.sib 4 none 0 (.d32 256),64,1⟩ from p4 at 256 below 248
  have p6 : EcdhLocated v (tick+6) live 0x106953 504 :=
    ecdh_store_row ⟨0x10694b,8,.sib 4 none 0 (.d32 328),64,.move (.reg 1)⟩ from p5 at 328 below 176
  have p7 : EcdhLocated v (tick+7) live 0x10695b 504 :=
    ecdh_load_row ⟨0x106953,8,.sib 4 none 0 (.d32 264),64,1⟩ from p6 at 264 below 240
  have p8 : EcdhLocated v (tick+8) live 0x106963 504 :=
    ecdh_store_row ⟨0x10695b,8,.sib 4 none 0 (.d32 336),64,.move (.reg 1)⟩ from p7 at 336 below 168
  have a8 : EcdhAt v (tick+8) 0x106963 live := ⟨p8.paired,fun here => (p8.position here).1⟩
  have a9next : EcdhAt v (tick+9) 0x106966 GuardOp.live := a8.step (w := .ecdh) (by decide) v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have p9 := RegisterEffect.AtPC.withStack src p8 a9next ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a9 : EcdhAt v (tick+9) 0x106966 GuardOp.live := ⟨p9.paired,fun here => (p9.position here).1⟩
  have a10next : EcdhAt v (tick+10) 0x106969 GuardOp.live := a9.step (w := .ecdh) (by decide) v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p10 := RegisterEffect.AtPC.withStack src p9 a10next ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  exact ⟨p10.paired,fun here => (p10.position here).1⟩

include v rc ep call machine valid fp src in
/-- Copy the four accepted scalar limbs to the DH argument slot. -/
theorem ecdh_copy_scalar {tick s live} (base : EcdhAt v tick 0x106976 live)
    (path : Advances (returnBoundary initial) tick initial s) (ip : s.RIP = 0x106976)
    (rsp : stackPtr s = stackPtr initial-504) : EcdhAt v (tick+8) 0x1069b6 live := by
  have p0 := ecdh_locate v base path ip (depth := 504) rsp
  have p1 : EcdhLocated v (tick+1) live 0x10697e 504 :=
    ecdh_load_row ⟨0x106976,8,.sib 4 none 0 (.d32 336),64,0⟩ from p0 at 336 below 168
  have p2 : EcdhLocated v (tick+2) live 0x106986 504 :=
    ecdh_store_row ⟨0x10697e,8,.sib 4 none 0 (.d32 368),64,.move (.reg 0)⟩ from p1 at 368 below 136
  have p3 : EcdhLocated v (tick+3) live 0x10698e 504 :=
    ecdh_load_row ⟨0x106986,8,.sib 4 none 0 (.d32 328),64,0⟩ from p2 at 328 below 176
  have p4 : EcdhLocated v (tick+4) live 0x106996 504 :=
    ecdh_store_row ⟨0x10698e,8,.sib 4 none 0 (.d32 360),64,.move (.reg 0)⟩ from p3 at 360 below 144
  have p5 : EcdhLocated v (tick+5) live 0x10699e 504 :=
    ecdh_load_row ⟨0x106996,8,.sib 4 none 0 (.d32 312),64,0⟩ from p4 at 312 below 192
  have p6 : EcdhLocated v (tick+6) live 0x1069a6 504 :=
    ecdh_load_row ⟨0x10699e,8,.sib 4 none 0 (.d32 320),64,1⟩ from p5 at 320 below 184
  have p7 : EcdhLocated v (tick+7) live 0x1069ae 504 :=
    ecdh_store_row ⟨0x1069a6,8,.sib 4 none 0 (.d32 352),64,.move (.reg 1)⟩ from p6 at 352 below 152
  have p8 : EcdhLocated v (tick+8) live 0x1069b6 504 :=
    ecdh_store_row ⟨0x1069ae,8,.sib 4 none 0 (.d32 344),64,.move (.reg 0)⟩ from p7 at 344 below 160
  exact ⟨p8.paired,fun here => (p8.position here).1⟩

include v rc ep call machine valid fp src in
/-- Pair all 45 moves that assemble the encoded peer point for affine decoding. -/
theorem ecdh_buffer_peer {tick s live} (base : EcdhAt v tick 0x106a3d live)
    (path : Advances (returnBoundary initial) tick initial s) (ip : s.RIP = 0x106a3d)
    (rsp : stackPtr s = stackPtr initial-504) : EcdhAt v (tick+45) 0x106b70 live := by
  have p0 := ecdh_locate v base path ip (depth := 504) rsp
  have p1 : EcdhLocated v (tick+1) live 0x106a45 504 :=
    ecdh_load_row ⟨0x106a3d,8,.sib 4 none 0 (.d32 168),16,0⟩ from p0 at 168 below 336
  have p2 : EcdhLocated v (tick+2) live 0x106a4d 504 :=
    ecdh_store_row ⟨0x106a45,8,.sib 4 none 0 (.d32 240),16,.move (.reg 0)⟩ from p1 at 240 below 264
  have p3 : EcdhLocated v (tick+3) live 0x106a55 504 :=
    ecdh_load_row ⟨0x106a4d,8,.sib 4 none 0 (.d32 170),8,0⟩ from p2 at 170 below 334
  have p4 : EcdhLocated v (tick+4) live 0x106a5c 504 :=
    ecdh_store_row ⟨0x106a55,7,.sib 4 none 0 (.d32 242),8,.move (.reg 0)⟩ from p3 at 242 below 262
  have p5 : EcdhLocated v (tick+5) live 0x106a63 504 :=
    ecdh_load_row ⟨0x106a5c,7,.sib 4 none 0 (.d32 171),32,0⟩ from p4 at 171 below 333
  have p6 : EcdhLocated v (tick+6) live 0x106a6a 504 :=
    ecdh_load_row ⟨0x106a63,7,.sib 4 none 0 (.d32 175),32,1⟩ from p5 at 175 below 329
  have p7 : EcdhLocated v (tick+7) live 0x106a72 504 :=
    ecdh_load_row ⟨0x106a6a,8,.sib 4 none 0 (.d32 179),64,2⟩ from p6 at 179 below 325
  have p8 : EcdhLocated v (tick+8) live 0x106a77 504 :=
    ecdh_store_row ⟨0x106a72,5,.sib 4 none 0 (.d8 48),64,.move (.reg 2)⟩ from p7 at 48 below 456
  have p9 : EcdhLocated v (tick+9) live 0x106a7f 504 :=
    ecdh_load_row ⟨0x106a77,8,.sib 4 none 0 (.d32 187),64,2⟩ from p8 at 187 below 317
  have p10 : EcdhLocated v (tick+10) live 0x106a84 504 :=
    ecdh_store_row ⟨0x106a7f,5,.sib 4 none 0 (.d8 56),64,.move (.reg 2)⟩ from p9 at 56 below 448
  have p11 : EcdhLocated v (tick+11) live 0x106a8c 504 :=
    ecdh_load_row ⟨0x106a84,8,.sib 4 none 0 (.d32 195),64,2⟩ from p10 at 195 below 309
  have p12 : EcdhLocated v (tick+12) live 0x106a91 504 :=
    ecdh_store_row ⟨0x106a8c,5,.sib 4 none 0 (.d8 64),64,.move (.reg 2)⟩ from p11 at 64 below 440
  have p13 : EcdhLocated v (tick+13) live 0x106a99 504 :=
    ecdh_load_row ⟨0x106a91,8,.sib 4 none 0 (.d32 203),64,2⟩ from p12 at 203 below 301
  have p14 : EcdhLocated v (tick+14) live 0x106a9e 504 :=
    ecdh_store_row ⟨0x106a99,5,.sib 4 none 0 (.d8 72),64,.move (.reg 2)⟩ from p13 at 72 below 432
  have p15 : EcdhLocated v (tick+15) live 0x106aa6 504 :=
    ecdh_load_row ⟨0x106a9e,8,.sib 4 none 0 (.d32 211),64,2⟩ from p14 at 211 below 293
  have p16 : EcdhLocated v (tick+16) live 0x106aab 504 :=
    ecdh_store_row ⟨0x106aa6,5,.sib 4 none 0 (.d8 80),64,.move (.reg 2)⟩ from p15 at 80 below 424
  have p17 : EcdhLocated v (tick+17) live 0x106ab3 504 :=
    ecdh_load_row ⟨0x106aab,8,.sib 4 none 0 (.d32 219),64,2⟩ from p16 at 219 below 285
  have p18 : EcdhLocated v (tick+18) live 0x106ab8 504 :=
    ecdh_store_row ⟨0x106ab3,5,.sib 4 none 0 (.d8 88),64,.move (.reg 2)⟩ from p17 at 88 below 416
  have p19 : EcdhLocated v (tick+19) live 0x106ac0 504 :=
    ecdh_load_row ⟨0x106ab8,8,.sib 4 none 0 (.d32 225),64,2⟩ from p18 at 225 below 279
  have p20 : EcdhLocated v (tick+20) live 0x106ac5 504 :=
    ecdh_store_row ⟨0x106ac0,5,.sib 4 none 0 (.d8 94),64,.move (.reg 2)⟩ from p19 at 94 below 410
  have p21 : EcdhLocated v (tick+21) live 0x106aca 504 :=
    ecdh_load_row ⟨0x106ac5,5,.sib 4 none 0 (.d8 94),64,2⟩ from p20 at 94 below 410
  have p22 : EcdhLocated v (tick+22) live 0x106ad2 504 :=
    ecdh_store_row ⟨0x106aca,8,.sib 4 none 0 (.d32 158),64,.move (.reg 2)⟩ from p21 at 158 below 346
  have p23 : EcdhLocated v (tick+23) live 0x106ad7 504 :=
    ecdh_load_row ⟨0x106ad2,5,.sib 4 none 0 (.d8 88),64,2⟩ from p22 at 88 below 416
  have p24 : EcdhLocated v (tick+24) live 0x106adf 504 :=
    ecdh_store_row ⟨0x106ad7,8,.sib 4 none 0 (.d32 152),64,.move (.reg 2)⟩ from p23 at 152 below 352
  have p25 : EcdhLocated v (tick+25) live 0x106ae4 504 :=
    ecdh_load_row ⟨0x106adf,5,.sib 4 none 0 (.d8 48),64,2⟩ from p24 at 48 below 456
  have p26 : EcdhLocated v (tick+26) live 0x106ae9 504 :=
    ecdh_load_row ⟨0x106ae4,5,.sib 4 none 0 (.d8 56),64,6⟩ from p25 at 56 below 448
  have p27 : EcdhLocated v (tick+27) live 0x106aee 504 :=
    ecdh_store_row ⟨0x106ae9,5,.sib 4 none 0 (.d8 112),64,.move (.reg 2)⟩ from p26 at 112 below 392
  have p28 : EcdhLocated v (tick+28) live 0x106af3 504 :=
    ecdh_store_row ⟨0x106aee,5,.sib 4 none 0 (.d8 120),64,.move (.reg 6)⟩ from p27 at 120 below 384
  have p29 : EcdhLocated v (tick+29) live 0x106af8 504 :=
    ecdh_load_row ⟨0x106af3,5,.sib 4 none 0 (.d8 64),64,7⟩ from p28 at 64 below 440
  have p30 : EcdhLocated v (tick+30) live 0x106b00 504 :=
    ecdh_store_row ⟨0x106af8,8,.sib 4 none 0 (.d32 128),64,.move (.reg 7)⟩ from p29 at 128 below 376
  have p31 : EcdhLocated v (tick+31) live 0x106b05 504 :=
    ecdh_load_row ⟨0x106b00,5,.sib 4 none 0 (.d8 72),64,8⟩ from p30 at 72 below 432
  have p32 : EcdhLocated v (tick+32) live 0x106b0d 504 :=
    ecdh_store_row ⟨0x106b05,8,.sib 4 none 0 (.d32 136),64,.move (.reg 8)⟩ from p31 at 136 below 368
  have p33 : EcdhLocated v (tick+33) live 0x106b12 504 :=
    ecdh_load_row ⟨0x106b0d,5,.sib 4 none 0 (.d8 80),64,9⟩ from p32 at 80 below 424
  have p34 : EcdhLocated v (tick+34) live 0x106b1a 504 :=
    ecdh_store_row ⟨0x106b12,8,.sib 4 none 0 (.d32 144),64,.move (.reg 9)⟩ from p33 at 144 below 360
  have p35 : EcdhLocated v (tick+35) live 0x106b21 504 :=
    ecdh_store_row ⟨0x106b1a,7,.sib 4 none 0 (.d32 247),32,.move (.reg 1)⟩ from p34 at 247 below 257
  have p36 : EcdhLocated v (tick+36) live 0x106b29 504 :=
    ecdh_store_row ⟨0x106b21,8,.sib 4 none 0 (.d32 251),64,.move (.reg 2)⟩ from p35 at 251 below 253
  have p37 : EcdhLocated v (tick+37) live 0x106b31 504 :=
    ecdh_store_row ⟨0x106b29,8,.sib 4 none 0 (.d32 259),64,.move (.reg 6)⟩ from p36 at 259 below 245
  have p38 : EcdhLocated v (tick+38) live 0x106b39 504 :=
    ecdh_store_row ⟨0x106b31,8,.sib 4 none 0 (.d32 267),64,.move (.reg 7)⟩ from p37 at 267 below 237
  have p39 : EcdhLocated v (tick+39) live 0x106b41 504 :=
    ecdh_store_row ⟨0x106b39,8,.sib 4 none 0 (.d32 275),64,.move (.reg 8)⟩ from p38 at 275 below 229
  have p40 : EcdhLocated v (tick+40) live 0x106b49 504 :=
    ecdh_store_row ⟨0x106b41,8,.sib 4 none 0 (.d32 283),64,.move (.reg 9)⟩ from p39 at 283 below 221
  have p41 : EcdhLocated v (tick+41) live 0x106b51 504 :=
    ecdh_load_row ⟨0x106b49,8,.sib 4 none 0 (.d32 152),64,1⟩ from p40 at 152 below 352
  have p42 : EcdhLocated v (tick+42) live 0x106b59 504 :=
    ecdh_load_row ⟨0x106b51,8,.sib 4 none 0 (.d32 158),64,2⟩ from p41 at 158 below 346
  have p43 : EcdhLocated v (tick+43) live 0x106b61 504 :=
    ecdh_store_row ⟨0x106b59,8,.sib 4 none 0 (.d32 291),64,.move (.reg 1)⟩ from p42 at 291 below 213
  have p44 : EcdhLocated v (tick+44) live 0x106b69 504 :=
    ecdh_store_row ⟨0x106b61,8,.sib 4 none 0 (.d32 297),64,.move (.reg 2)⟩ from p43 at 297 below 207
  have p45 : EcdhLocated v (tick+45) live 0x106b70 504 :=
    ecdh_store_row ⟨0x106b69,7,.sib 4 none 0 (.d32 243),32,.move (.reg 0)⟩ from p44 at 243 below 261
  exact ⟨p45.paired,fun here => (p45.position here).1⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body
