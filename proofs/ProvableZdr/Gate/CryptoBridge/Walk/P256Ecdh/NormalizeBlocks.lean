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


private theorem x_productRegisters (live : StatusFlag → Prop) :
    RegisterEffect.Sequence table 4 0x1003d7 live 0x1003ed live := by
  apply RegisterEffect.Sequence.cons (target := 0x1003df) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x1003e7) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x1003ea) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x1003ed) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  exact .stop

include v rc ep call machine valid fp src in
theorem ecdh_x_product_arguments {tick s live} (base : EcdhAt v tick 0x100397 live)
    (path : Advances (returnBoundary initial) tick initial s) (ip : s.RIP = 0x100397)
    (sp : stackPtr s = stackPtr initial-2568) : EcdhAt v (tick+12) 0x1003ed live := by
  have p0 := ecdh_locate v base path ip (depth := 2568) sp
  have p1 : EcdhLocated v (tick+1) live 0x10039f 2568 :=
    ecdh_load_row ⟨0x100397,8,.sib 4 none 0 (.d32 176),64,0⟩ from p0 at 176 below 2392
  have p2 : EcdhLocated v (tick+2) live 0x1003a7 2568 :=
    ecdh_store_row ⟨0x10039f,8,.sib 4 none 0 (.d32 1040),64,.move (.reg 0)⟩ from p1 at 1040 below 1528
  have p3 : EcdhLocated v (tick+3) live 0x1003af 2568 :=
    ecdh_load_row ⟨0x1003a7,8,.sib 4 none 0 (.d32 168),64,0⟩ from p2 at 168 below 2400
  have p4 : EcdhLocated v (tick+4) live 0x1003b7 2568 :=
    ecdh_store_row ⟨0x1003af,8,.sib 4 none 0 (.d32 1032),64,.move (.reg 0)⟩ from p3 at 1032 below 1536
  have p5 : EcdhLocated v (tick+5) live 0x1003bf 2568 :=
    ecdh_load_row ⟨0x1003b7,8,.sib 4 none 0 (.d32 152),64,0⟩ from p4 at 152 below 2416
  have p6 : EcdhLocated v (tick+6) live 0x1003c7 2568 :=
    ecdh_load_row ⟨0x1003bf,8,.sib 4 none 0 (.d32 160),64,1⟩ from p5 at 160 below 2408
  have p7 : EcdhLocated v (tick+7) live 0x1003cf 2568 :=
    ecdh_store_row ⟨0x1003c7,8,.sib 4 none 0 (.d32 1024),64,.move (.reg 1)⟩ from p6 at 1024 below 1544
  have p8 : EcdhLocated v (tick+8) live 0x1003d7 2568 :=
    ecdh_store_row ⟨0x1003cf,8,.sib 4 none 0 (.d32 1016),64,.move (.reg 0)⟩ from p7 at 1016 below 1552
  have atRegisters : EcdhAt v (tick+8) 0x1003d7 live := ⟨p8.paired,fun here => (p8.position here).1⟩
  exact (x_productRegisters live).run (w := .ecdh) (by decide) v rc ep call machine valid fp src atRegisters

private theorem y_productRegisters (live : StatusFlag → Prop) :
    RegisterEffect.Sequence table 3 0x100432 live 0x100442 live := by
  apply RegisterEffect.Sequence.cons (target := 0x100437) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x10043f) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x100442) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  exact .stop

include v rc ep call machine valid fp src in
theorem ecdh_y_product_arguments {tick s live} (base : EcdhAt v tick 0x1003f2 live)
    (path : Advances (returnBoundary initial) tick initial s) (ip : s.RIP = 0x1003f2)
    (sp : stackPtr s = stackPtr initial-2568) : EcdhAt v (tick+11) 0x100442 live := by
  have p0 := ecdh_locate v base path ip (depth := 2568) sp
  have p1 : EcdhLocated v (tick+1) live 0x1003fa 2568 :=
    ecdh_load_row ⟨0x1003f2,8,.sib 4 none 0 (.d32 208),64,0⟩ from p0 at 208 below 2360
  have p2 : EcdhLocated v (tick+2) live 0x100402 2568 :=
    ecdh_store_row ⟨0x1003fa,8,.sib 4 none 0 (.d32 1040),64,.move (.reg 0)⟩ from p1 at 1040 below 1528
  have p3 : EcdhLocated v (tick+3) live 0x10040a 2568 :=
    ecdh_load_row ⟨0x100402,8,.sib 4 none 0 (.d32 200),64,0⟩ from p2 at 200 below 2368
  have p4 : EcdhLocated v (tick+4) live 0x100412 2568 :=
    ecdh_store_row ⟨0x10040a,8,.sib 4 none 0 (.d32 1032),64,.move (.reg 0)⟩ from p3 at 1032 below 1536
  have p5 : EcdhLocated v (tick+5) live 0x10041a 2568 :=
    ecdh_load_row ⟨0x100412,8,.sib 4 none 0 (.d32 184),64,0⟩ from p4 at 184 below 2384
  have p6 : EcdhLocated v (tick+6) live 0x100422 2568 :=
    ecdh_load_row ⟨0x10041a,8,.sib 4 none 0 (.d32 192),64,1⟩ from p5 at 192 below 2376
  have p7 : EcdhLocated v (tick+7) live 0x10042a 2568 :=
    ecdh_store_row ⟨0x100422,8,.sib 4 none 0 (.d32 1024),64,.move (.reg 1)⟩ from p6 at 1024 below 1544
  have p8 : EcdhLocated v (tick+8) live 0x100432 2568 :=
    ecdh_store_row ⟨0x10042a,8,.sib 4 none 0 (.d32 1016),64,.move (.reg 0)⟩ from p7 at 1016 below 1552
  have atRegisters : EcdhAt v (tick+8) 0x100432 live := ⟨p8.paired,fun here => (p8.position here).1⟩
  exact (y_productRegisters live).run (w := .ecdh) (by decide) v rc ep call machine valid fp src atRegisters

private theorem save_xyRegisters (live : StatusFlag → Prop) :
    RegisterEffect.Sequence table 4 0x100483 live 0x100496 live := by
  apply RegisterEffect.Sequence.cons (target := 0x10048b) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x100490) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x100493) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x100496) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  exact .stop

include v rc ep call machine valid fp src in
theorem ecdh_save_xy_arguments {tick s live} (base : EcdhAt v tick 0x100447 live)
    (path : Advances (returnBoundary initial) tick initial s) (ip : s.RIP = 0x100447)
    (sp : stackPtr s = stackPtr initial-2568) : EcdhAt v (tick+13) 0x100496 live := by
  have p0 := ecdh_locate v base path ip (depth := 2568) sp
  have p1 : EcdhLocated v (tick+1) live 0x10044c 2568 :=
    ecdh_load_row ⟨0x100447,5,.sib 4 none 0 (.d8 48),64,0⟩ from p0 at 48 below 2520
  have p2 : EcdhLocated v (tick+2) live 0x100451 2568 :=
    ecdh_load_row ⟨0x10044c,5,.sib 4 none 0 (.d8 56),64,1⟩ from p1 at 56 below 2512
  have p3 : EcdhLocated v (tick+3) live 0x100459 2568 :=
    ecdh_store_row ⟨0x100451,8,.sib 4 none 0 (.d32 280),64,.move (.reg 0)⟩ from p2 at 280 below 2288
  have p4 : EcdhLocated v (tick+4) live 0x100461 2568 :=
    ecdh_store_row ⟨0x100459,8,.sib 4 none 0 (.d32 288),64,.move (.reg 1)⟩ from p3 at 288 below 2280
  have p5 : EcdhLocated v (tick+5) live 0x100466 2568 :=
    ecdh_load_row ⟨0x100461,5,.sib 4 none 0 (.d8 64),64,0⟩ from p4 at 64 below 2504
  have p6 : EcdhLocated v (tick+6) live 0x10046e 2568 :=
    ecdh_store_row ⟨0x100466,8,.sib 4 none 0 (.d32 296),64,.move (.reg 0)⟩ from p5 at 296 below 2272
  have p7 : EcdhLocated v (tick+7) live 0x100473 2568 :=
    ecdh_load_row ⟨0x10046e,5,.sib 4 none 0 (.d8 72),64,0⟩ from p6 at 72 below 2496
  have p8 : EcdhLocated v (tick+8) live 0x10047b 2568 :=
    ecdh_store_row ⟨0x100473,8,.sib 4 none 0 (.d32 304),64,.move (.reg 0)⟩ from p7 at 304 below 2264
  have p9 : EcdhLocated v (tick+9) live 0x100483 2568 :=
    ecdh_store_row ⟨0x10047b,8,.sib 4 none 0 (.d32 312),8,.move (.imm 0)⟩ from p8 at 312 below 2256
  have atRegisters : EcdhAt v (tick+9) 0x100483 live := ⟨p9.paired,fun here => (p9.position here).1⟩
  exact (save_xyRegisters live).run (w := .ecdh) (by decide) v rc ep call machine valid fp src atRegisters

private theorem zero_pointRegisters (live : StatusFlag → Prop) :
    RegisterEffect.Sequence table 4 0x1004a1 live 0x1004b8 live := by
  apply RegisterEffect.Sequence.cons (target := 0x1004a9) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x1004ae) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x1004b1) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x1004b8) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  exact .stop

include v rc ep call machine valid fp src in
theorem ecdh_zero_point_arguments {tick s live} (base : EcdhAt v tick 0x100499 live)
    (path : Advances (returnBoundary initial) tick initial s) (ip : s.RIP = 0x100499)
    (sp : stackPtr s = stackPtr initial-2568) : EcdhAt v (tick+5) 0x1004b8 live := by
  have p0 := ecdh_locate v base path ip (depth := 2568) sp
  have p1 : EcdhLocated v (tick+1) live 0x1004a1 2568 :=
    ecdh_store_row ⟨0x100499,8,.sib 4 none 0 (.d32 1088),8,.move (.reg 5)⟩ from p0 at 1088 below 1480
  have atRegisters : EcdhAt v (tick+1) 0x1004a1 live := ⟨p1.paired,fun here => (p1.position here).1⟩
  exact (zero_pointRegisters live).run (w := .ecdh) (by decide) v rc ep call machine valid fp src atRegisters

private theorem outputRegisters (live : StatusFlag → Prop) :
    RegisterEffect.Sequence table 2 0x10051a live 0x10052a live := by
  apply RegisterEffect.Sequence.cons (target := 0x100522) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x10052a) (after := live) (action := .keep) (by check_register_row) (fun _ h => h)
  exact .stop

include v rc ep call machine valid fp src in
theorem ecdh_output_arguments {tick s live} (base : EcdhAt v tick 0x1004e6 live)
    (path : Advances (returnBoundary initial) tick initial s) (ip : s.RIP = 0x1004e6)
    (sp : stackPtr s = stackPtr initial-2568) : EcdhAt v (tick+10) 0x10052a live := by
  have p0 := ecdh_locate v base path ip (depth := 2568) sp
  have p1 : EcdhLocated v (tick+1) live 0x1004eb 2568 :=
    ecdh_load_row ⟨0x1004e6,5,.sib 4 none 0 (.d8 104),64,0⟩ from p0 at 104 below 2464
  have p2 : EcdhLocated v (tick+2) live 0x1004f3 2568 :=
    ecdh_store_row ⟨0x1004eb,8,.sib 4 none 0 (.d32 272),64,.move (.reg 0)⟩ from p1 at 272 below 2296
  have p3 : EcdhLocated v (tick+3) live 0x1004f8 2568 :=
    ecdh_load_row ⟨0x1004f3,5,.sib 4 none 0 (.d8 96),64,0⟩ from p2 at 96 below 2472
  have p4 : EcdhLocated v (tick+4) live 0x100500 2568 :=
    ecdh_store_row ⟨0x1004f8,8,.sib 4 none 0 (.d32 264),64,.move (.reg 0)⟩ from p3 at 264 below 2304
  have p5 : EcdhLocated v (tick+5) live 0x100505 2568 :=
    ecdh_load_row ⟨0x100500,5,.sib 4 none 0 (.d8 80),64,0⟩ from p4 at 80 below 2488
  have p6 : EcdhLocated v (tick+6) live 0x10050a 2568 :=
    ecdh_load_row ⟨0x100505,5,.sib 4 none 0 (.d8 88),64,1⟩ from p5 at 88 below 2480
  have p7 : EcdhLocated v (tick+7) live 0x100512 2568 :=
    ecdh_store_row ⟨0x10050a,8,.sib 4 none 0 (.d32 256),64,.move (.reg 1)⟩ from p6 at 256 below 2312
  have p8 : EcdhLocated v (tick+8) live 0x10051a 2568 :=
    ecdh_store_row ⟨0x100512,8,.sib 4 none 0 (.d32 248),64,.move (.reg 0)⟩ from p7 at 248 below 2320
  have atRegisters : EcdhAt v (tick+8) 0x10051a live := ⟨p8.paired,fun here => (p8.position here).1⟩
  exact (outputRegisters live).run (w := .ecdh) (by decide) v rc ep call machine valid fp src atRegisters

end
end ProvableZdr.Gate.CryptoBridge.P256Body
