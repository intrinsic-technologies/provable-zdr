import P256.Proofs.Ecdh.Initial.Prefix.Result
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Guards
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.StackMoves

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open P256.Proofs.Ecdh.Initial.Prefix
attribute [local instance] bodyBindings

private abbrev prepAt {e : Edge} {initial} (v : EntryView e.after initial) (tick : Nat)
    (pc : BitVec 64) (live : StatusFlag → Prop) := EcdhLocated v tick live pc 2568

private theorem site {e : Edge} {initial tick pc live} {v : EntryView e.after initial}
    (pos : prepAt v tick pc live) : EcdhAt v tick pc live :=
  ⟨pos.paired,fun here => (pos.position here).1⟩

section
variable {h e ret state initial args f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call valid fp src in
theorem ecdh_peer_slot_read {off bytes : Nat} (fits : off+bytes ≤ 72) :
    EcdhRead v (stackPtr initial-336+BitVec.ofNat 64 off) bytes := by
  have st := stackOfValid .ecdh valid
  have low := stack_sub_readable (len := 72) st (by decide : 336 ≤ 4104) (by decide)
  have lim : (stackPtr initial-336).toNat+72 ≤ 2^32 := low.low
  have address (j : Nat) : stackPtr initial-336+BitVec.ofNat 64 off+BitVec.ofNat 64 j =
      stackPtr initial-336+BitVec.ofNat 64 (off+j) := by rw [BitVec.ofNat_add,BitVec.add_assoc]
  refine ⟨⟨?_,fun j hj => ?_⟩,fun j hj => ?_⟩
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : off < 2^64),Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [address]
    exact low.mem (off+j) (by omega)
  · rw [address]
    apply ScalarStore.watchFootprint fp src (keyResidentAtCall .ecdh v rc ep call fp)
    · rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : off+j < 2^64),Nat.mod_eq_of_lt (by omega)]
      omega
    · apply stackBytesInside .ecdh v call st (offset := 336) (bytes := 72) (by decide) (by decide)
      exact ⟨off+j,by omega,rfl⟩

include v valid fp in
private theorem oneRead {k : Nat} (bound : k < 4) :
    EcdhRead v (0x202580+BitVec.ofNat 64 (8*k)) 8 := by
  have rd := one_readable valid.choose_spec.programLoaded bound
  refine ⟨rd,fun j hj => fp.ram _ ?_ (.inr ?_) (rd.mem j hj)⟩
  all_goals
    rw [BitVec.add_assoc,←BitVec.ofNat_add,BitVec.toNat_add,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8*k+j<2^64),Nat.mod_eq_of_lt (by change 0x202580+(8*k+j)<2^64; omega)]
    all_goals first | (change 0x202580+(8*k+j) < 2^32; omega) | (change 0x3000 ≤ 0x202580+(8*k+j); omega)

include v rc ep call machine valid fp src in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
/-- Copy the scalar pointer, eight affine limbs and the four limbs of Montgomery
one, then form the arguments for the first table copy. -/
theorem ecdh_dh_prepare {tick s t live point}
    (base : EcdhAt v tick 0x100011 live) (path : Advances (returnBoundary initial) tick initial t)
    (pre : P256.Proofs.Ecdh.Pre s (returnBoundary initial)) (frame : P256.Proofs.Ecdh.Frame s t)
    (start : stackPtr s=stackPtr initial-512) (arg : s.regValue .rdx=stackPtr initial-336)
    (rip : t.RIP=0x100011) (same : AgreesExcept (saveFrame s ++ [.flags]) s t)
    (peer : P256.Proofs.Sec1.AffineAt s (s.regValue .rdx) point) :
    ∃ u, Advances (returnBoundary initial) 32 t u ∧ Prepared s u point ∧ EcdhAt v (tick+32) 0x1000db live := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have rsi : t.regValue .rsi = s.regValue .rsi := same.read (n := 64) (r := 6) (by simp [saveFrame])
  have rdi : t.regValue .rdi = s.regValue .rdi := same.read (n := 64) (r := 7) (by simp [saveFrame])
  have rdx : t.regValue .rdx = s.regValue .rdx := same.read (n := 64) (r := 2) (by simp [saveFrame])
  obtain ⟨u,run,ready,_,eff,_⟩ := Block.correct_checked (returnBoundary initial) (by
    intro j hj
    apply boundary_ne_program pre.outerBoundary
    have h := inProgram_of_textOffset (0x11+j) (by omega)
    change InProgram (1048593#64 + BitVec.ofNat 64 j)
    simpa only [BitVec.ofNat_add,←BitVec.add_assoc,Extracted.textAddress,BitVec.reduceAdd] using h)
    _ (_root_.Crypto.BlockRow.ignore Block.prepareRows).checked t (readyToStep frame.machine frame.bindingsSupported)
    (programText_slice (programLoaded_codeIn frame.loaded) 0x11 Block.codeBytes (by decide) (by decide +kernel))
    (prepare_pre pre frame rip rdx)
  refine ⟨u,run,block_result pre frame ready eff rsi rdi rdx peer,?_⟩
  have sp : stackPtr t = stackPtr initial-2568 := by
    rw [frame.rsp,start,BitVec.sub_sub]; rfl
  have p0 := ecdh_locate v base path rip (depth := 2568) sp
  have dx0 {r p k} (here : EcdhReach v tick r p k) : r.regValue .rdx = stackPtr initial-336 :=
    (show _root_.Crypto.RawPrefix (returnBoundary initial) initial tick (fun r => r.regValue .rdx=stackPtr initial-336)
      from ⟨t,path,rdx.trans arg⟩).atState here.rawAdvances.1
  have p1 : prepAt v (tick+1) 0x100016 live := ecdh_stack_move v rc ep call machine valid fp src
    ⟨0x100011,5,.sib 4 none 0 (.d8 8),64,.move (.reg 6)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl p0 (disp := 8) (off := 2560) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have dx1 {r p k} (here : EcdhReach v (tick+1) r p k) : r.regValue .rdx = stackPtr initial-336 :=
    ecdh_keep_register v src (site p0) (site p1) 2 dx0 rfl (fun _ => of_decide_eq_true rfl) here
  have a2 : EcdhAt v (tick+2) 0x100019 live := (site p1).step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p2 := RegisterEffect.AtPC.withStack src p1 a2 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have dx2 {r p k} (here : EcdhReach v (tick+2) r p k) : r.regValue .rdx = stackPtr initial-336 :=
    ecdh_keep_register v src (site p1) (site p2) 2 dx1 rfl (fun _ => of_decide_eq_true rfl) here
  have a3 : EcdhAt v (tick+3) 0x100021 live := (site p2).step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p3 := RegisterEffect.AtPC.withStack src p2 a3 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have dx3 {r p k} (here : EcdhReach v (tick+3) r p k) : r.regValue .rdx = stackPtr initial-336 :=
    ecdh_keep_register v src (site p2) (site p3) 2 dx2 rfl (fun _ => of_decide_eq_true rfl) here
  have a4 : EcdhAt v (tick+4) 0x100025 live := ecdh_load_at v rc ep call machine valid fp src
    ⟨0x100021,4,.base 2 (.d8 56),64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (site p3)
    (ecdh_peer_slot_read v rc ep call valid fp src (bytes := 8) (off := 56) (by decide)) (fun here => congrArg (· + BitVec.ofNat 64 56) (dx3 here))
  have p4 := RegisterEffect.AtPC.withStack src p3 a4 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have dx4 {r p k} (here : EcdhReach v (tick+4) r p k) : r.regValue .rdx = stackPtr initial-336 :=
    ecdh_keep_register v src (site p3) (site p4) 2 dx3 rfl (fun _ => of_decide_eq_true rfl) here
  have p5 : prepAt v (tick+5) 0x10002d live := ecdh_stack_move v rc ep call machine valid fp src
    ⟨0x100025,8,.sib 4 none 0 (.d32 304),64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl p4 (disp := 304) (off := 2264) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have dx5 {r p k} (here : EcdhReach v (tick+5) r p k) : r.regValue .rdx = stackPtr initial-336 :=
    ecdh_keep_register v src (site p4) (site p5) 2 dx4 rfl (fun _ => of_decide_eq_true rfl) here
  have a6 : EcdhAt v (tick+6) 0x100031 live := ecdh_load_at v rc ep call machine valid fp src
    ⟨0x10002d,4,.base 2 (.d8 48),64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (site p5)
    (ecdh_peer_slot_read v rc ep call valid fp src (bytes := 8) (off := 48) (by decide)) (fun here => congrArg (· + BitVec.ofNat 64 48) (dx5 here))
  have p6 := RegisterEffect.AtPC.withStack src p5 a6 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have dx6 {r p k} (here : EcdhReach v (tick+6) r p k) : r.regValue .rdx = stackPtr initial-336 :=
    ecdh_keep_register v src (site p5) (site p6) 2 dx5 rfl (fun _ => of_decide_eq_true rfl) here
  have p7 : prepAt v (tick+7) 0x100039 live := ecdh_stack_move v rc ep call machine valid fp src
    ⟨0x100031,8,.sib 4 none 0 (.d32 296),64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl p6 (disp := 296) (off := 2272) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have dx7 {r p k} (here : EcdhReach v (tick+7) r p k) : r.regValue .rdx = stackPtr initial-336 :=
    ecdh_keep_register v src (site p6) (site p7) 2 dx6 rfl (fun _ => of_decide_eq_true rfl) here
  have a8 : EcdhAt v (tick+8) 0x10003d live := ecdh_load_at v rc ep call machine valid fp src
    ⟨0x100039,4,.base 2 (.d8 32),64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (site p7)
    (ecdh_peer_slot_read v rc ep call valid fp src (bytes := 8) (off := 32) (by decide)) (fun here => congrArg (· + BitVec.ofNat 64 32) (dx7 here))
  have p8 := RegisterEffect.AtPC.withStack src p7 a8 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have dx8 {r p k} (here : EcdhReach v (tick+8) r p k) : r.regValue .rdx = stackPtr initial-336 :=
    ecdh_keep_register v src (site p7) (site p8) 2 dx7 rfl (fun _ => of_decide_eq_true rfl) here
  have a9 : EcdhAt v (tick+9) 0x100041 live := ecdh_load_at v rc ep call machine valid fp src
    ⟨0x10003d,4,.base 2 (.d8 40),64,1⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (site p8)
    (ecdh_peer_slot_read v rc ep call valid fp src (bytes := 8) (off := 40) (by decide)) (fun here => congrArg (· + BitVec.ofNat 64 40) (dx8 here))
  have p9 := RegisterEffect.AtPC.withStack src p8 a9 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have dx9 {r p k} (here : EcdhReach v (tick+9) r p k) : r.regValue .rdx = stackPtr initial-336 :=
    ecdh_keep_register v src (site p8) (site p9) 2 dx8 rfl (fun _ => of_decide_eq_true rfl) here
  have p10 : prepAt v (tick+10) 0x100049 live := ecdh_stack_move v rc ep call machine valid fp src
    ⟨0x100041,8,.sib 4 none 0 (.d32 288),64,.move (.reg 1)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl p9 (disp := 288) (off := 2280) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have dx10 {r p k} (here : EcdhReach v (tick+10) r p k) : r.regValue .rdx = stackPtr initial-336 :=
    ecdh_keep_register v src (site p9) (site p10) 2 dx9 rfl (fun _ => of_decide_eq_true rfl) here
  have p11 : prepAt v (tick+11) 0x100051 live := ecdh_stack_move v rc ep call machine valid fp src
    ⟨0x100049,8,.sib 4 none 0 (.d32 280),64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl p10 (disp := 280) (off := 2288) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have dx11 {r p k} (here : EcdhReach v (tick+11) r p k) : r.regValue .rdx = stackPtr initial-336 :=
    ecdh_keep_register v src (site p10) (site p11) 2 dx10 rfl (fun _ => of_decide_eq_true rfl) here
  have a12 : EcdhAt v (tick+12) 0x100054 live := ecdh_load_at v rc ep call machine valid fp src
    ⟨0x100051,3,.base 2 .none,64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (site p11)
    (ecdh_peer_slot_read v rc ep call valid fp src (bytes := 8) (off := 0) (by decide)) (fun here => congrArg (· + BitVec.ofNat 64 0) (dx11 here))
  have p12 := RegisterEffect.AtPC.withStack src p11 a12 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have dx12 {r p k} (here : EcdhReach v (tick+12) r p k) : r.regValue .rdx = stackPtr initial-336 :=
    ecdh_keep_register v src (site p11) (site p12) 2 dx11 rfl (fun _ => of_decide_eq_true rfl) here
  have a13 : EcdhAt v (tick+13) 0x100058 live := ecdh_load_at v rc ep call machine valid fp src
    ⟨0x100054,4,.base 2 (.d8 8),64,1⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (site p12)
    (ecdh_peer_slot_read v rc ep call valid fp src (bytes := 8) (off := 8) (by decide)) (fun here => congrArg (· + BitVec.ofNat 64 8) (dx12 here))
  have p13 := RegisterEffect.AtPC.withStack src p12 a13 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have dx13 {r p k} (here : EcdhReach v (tick+13) r p k) : r.regValue .rdx = stackPtr initial-336 :=
    ecdh_keep_register v src (site p12) (site p13) 2 dx12 rfl (fun _ => of_decide_eq_true rfl) here
  have p14 : prepAt v (tick+14) 0x100060 live := ecdh_stack_move v rc ep call machine valid fp src
    ⟨0x100058,8,.sib 4 none 0 (.d32 248),64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl p13 (disp := 248) (off := 2320) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have dx14 {r p k} (here : EcdhReach v (tick+14) r p k) : r.regValue .rdx = stackPtr initial-336 :=
    ecdh_keep_register v src (site p13) (site p14) 2 dx13 rfl (fun _ => of_decide_eq_true rfl) here
  have p15 : prepAt v (tick+15) 0x100068 live := ecdh_stack_move v rc ep call machine valid fp src
    ⟨0x100060,8,.sib 4 none 0 (.d32 256),64,.move (.reg 1)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl p14 (disp := 256) (off := 2312) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have dx15 {r p k} (here : EcdhReach v (tick+15) r p k) : r.regValue .rdx = stackPtr initial-336 :=
    ecdh_keep_register v src (site p14) (site p15) 2 dx14 rfl (fun _ => of_decide_eq_true rfl) here
  have a16 : EcdhAt v (tick+16) 0x10006c live := ecdh_load_at v rc ep call machine valid fp src
    ⟨0x100068,4,.base 2 (.d8 16),64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (site p15)
    (ecdh_peer_slot_read v rc ep call valid fp src (bytes := 8) (off := 16) (by decide)) (fun here => congrArg (· + BitVec.ofNat 64 16) (dx15 here))
  have p16 := RegisterEffect.AtPC.withStack src p15 a16 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have dx16 {r p k} (here : EcdhReach v (tick+16) r p k) : r.regValue .rdx = stackPtr initial-336 :=
    ecdh_keep_register v src (site p15) (site p16) 2 dx15 rfl (fun _ => of_decide_eq_true rfl) here
  have p17 : prepAt v (tick+17) 0x100074 live := ecdh_stack_move v rc ep call machine valid fp src
    ⟨0x10006c,8,.sib 4 none 0 (.d32 264),64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl p16 (disp := 264) (off := 2304) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have dx17 {r p k} (here : EcdhReach v (tick+17) r p k) : r.regValue .rdx = stackPtr initial-336 :=
    ecdh_keep_register v src (site p16) (site p17) 2 dx16 rfl (fun _ => of_decide_eq_true rfl) here
  have a18 : EcdhAt v (tick+18) 0x100078 live := ecdh_load_at v rc ep call machine valid fp src
    ⟨0x100074,4,.base 2 (.d8 24),64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (site p17)
    (ecdh_peer_slot_read v rc ep call valid fp src (bytes := 8) (off := 24) (by decide)) (fun here => congrArg (· + BitVec.ofNat 64 24) (dx17 here))
  have p18 := RegisterEffect.AtPC.withStack src p17 a18 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p19 : prepAt v (tick+19) 0x100080 live := ecdh_stack_move v rc ep call machine valid fp src
    ⟨0x100078,8,.sib 4 none 0 (.d32 272),64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl p18 (disp := 272) (off := 2296) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a20 : EcdhAt v (tick+20) 0x100088 live := (site p19).step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p20 := RegisterEffect.AtPC.withStack src p19 a20 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a21 : EcdhAt v (tick+21) 0x10008f live := ecdh_load_at v rc ep call machine valid fp src
    ⟨0x100088,7,.rip 0x1024f1,64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (site p20)
    (oneRead v valid fp (k := 0) (by decide)) (fun _ => rfl)
  have p21 := RegisterEffect.AtPC.withStack src p20 a21 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p22 : prepAt v (tick+22) 0x100097 live := ecdh_stack_move v rc ep call machine valid fp src
    ⟨0x10008f,8,.sib 4 none 0 (.d32 312),64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl p21 (disp := 312) (off := 2256) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a23 : EcdhAt v (tick+23) 0x10009e live := ecdh_load_at v rc ep call machine valid fp src
    ⟨0x100097,7,.rip 0x1024ea,64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (site p22)
    (oneRead v valid fp (k := 1) (by decide)) (fun _ => rfl)
  have p23 := RegisterEffect.AtPC.withStack src p22 a23 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p24 : prepAt v (tick+24) 0x1000a6 live := ecdh_stack_move v rc ep call machine valid fp src
    ⟨0x10009e,8,.sib 4 none 0 (.d32 320),64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl p23 (disp := 320) (off := 2248) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a25 : EcdhAt v (tick+25) 0x1000ad live := ecdh_load_at v rc ep call machine valid fp src
    ⟨0x1000a6,7,.rip 0x1024e3,64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (site p24)
    (oneRead v valid fp (k := 2) (by decide)) (fun _ => rfl)
  have p25 := RegisterEffect.AtPC.withStack src p24 a25 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p26 : prepAt v (tick+26) 0x1000b5 live := ecdh_stack_move v rc ep call machine valid fp src
    ⟨0x1000ad,8,.sib 4 none 0 (.d32 328),64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl p25 (disp := 328) (off := 2240) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a27 : EcdhAt v (tick+27) 0x1000bc live := ecdh_load_at v rc ep call machine valid fp src
    ⟨0x1000b5,7,.rip 0x1024dc,64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (site p26)
    (oneRead v valid fp (k := 3) (by decide)) (fun _ => rfl)
  have p27 := RegisterEffect.AtPC.withStack src p26 a27 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p28 : prepAt v (tick+28) 0x1000c4 live := ecdh_stack_move v rc ep call machine valid fp src
    ⟨0x1000bc,8,.sib 4 none 0 (.d32 336),64,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    rfl p27 (disp := 336) (off := 2232) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a29 : EcdhAt v (tick+29) 0x1000cc live := (site p28).step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p29 := RegisterEffect.AtPC.withStack src p28 a29 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a30 : EcdhAt v (tick+30) 0x1000d1 live := (site p29).step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p30 := RegisterEffect.AtPC.withStack src p29 a30 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a31 : EcdhAt v (tick+31) 0x1000d4 live := (site p30).step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p31 := RegisterEffect.AtPC.withStack src p30 a31 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a32 : EcdhAt v (tick+32) 0x1000db live := (site p31).step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p32 := RegisterEffect.AtPC.withStack src p31 a32 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  exact site p32

end
end ProvableZdr.Gate.CryptoBridge.P256Body
