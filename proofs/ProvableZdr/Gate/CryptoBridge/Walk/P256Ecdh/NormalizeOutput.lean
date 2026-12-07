import P256.Proofs.Ecdh.Normalize.Finish.Output.Serialize
import ProvableZdr.Gate.CryptoBridge.Walk.EcdhNormalize
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.DhReturn

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs P256.Proofs.Program
attribute [local instance] bodyBindings

/-- Serialize the four canonical limbs in big-endian order and return from the 0x100000 routine. -/
theorem ecdh_normalize_output {h e ret outer initial args f g n m tick s t x live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before outer)
    (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : ecdhOp.valid initial args)
    (fp : Footprint v .p256) (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : EcdhAt v tick 0x10052f live) (path : Advances (returnBoundary initial) tick initial t)
    (pre : Ecdh.Pre s (returnBoundary initial)) (start : stackPtr s = stackPtr initial-512)
    (dst : s.regValue .rdi = stackPtr initial-504) (frame : Ecdh.Frame s t) (rip : t.RIP = 0x10052f)
    (out : t.regValue .rbx = s.regValue .rdi) (value : SecretKeyFromBytes.Scalar.Nat256At t (stackPtr s-1040) x)
    (executed : ∃ fuel, Advances (returnBoundary initial) fuel s t) :
    ∃ u, Advances (returnBoundary initial) 21 t u ∧ CalleeResult s u (returnBoundary initial) 32 3464 ∧
      (registerRegion s .rdi 32).HasBytes u.external (Standards.SECG.ECC.Encoding.natToOctets 32 x) ∧
      EcdhAt v (tick+21) (returnBoundary s).rip (fun _ => False) := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  obtain ⟨z,twelve,frameZ,ipZ,bytes⟩ := Ecdh.Normalize.Finish.Output.serialize_checked pre.toCalleePre frame rip out value _ normalize_checked
  have sp : stackPtr t = stackPtr initial-2568 := by rw [frame.rsp,start,BitVec.sub_sub]; rfl
  have p0 := ecdh_locate v base path rip (depth := 2568) sp
  have bx0 : ∀ {r p k}, EcdhReach v tick r p k → r.regValue .rbx = stackPtr initial-504 :=
    fun here => (show _root_.Crypto.RawPrefix (returnBoundary initial) initial tick
      (fun r => r.regValue .rbx = stackPtr initial-504) from ⟨t,path,out.trans dst⟩).atState here.rawAdvances.1
  have p1 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp cursor
    ⟨0x10052f,8,.sib 4 none 0 (.d32 1040),64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p0
    (displacement := 1040) (offset := 1528) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have a1 : EcdhAt v (tick+1) 0x100537 live := ⟨p1.paired,fun here => (p1.position here).1⟩
  have bx1 : ∀ {r p k}, EcdhReach v (tick+1) r p k → r.regValue .rbx = stackPtr initial-504 :=
    fun here => ecdh_keep_register v cursor base a1 3 bx0 rfl (fun _ => of_decide_eq_true rfl) here
  have a2 : EcdhAt v (tick+2) 0x10053a live := a1.step key v rc ep call machine valid fp cursor
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p2 := RegisterEffect.AtPC.withStack cursor p1 a2 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have bx2 : ∀ {r p k}, EcdhReach v (tick+2) r p k → r.regValue .rbx = stackPtr initial-504 :=
    fun here => ecdh_keep_register v cursor a1 a2 3 bx1 rfl (fun _ => of_decide_eq_true rfl) here
  have p3 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp cursor
    ⟨0x10053a,8,.sib 4 none 0 (.d32 1032),64,1⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p2
    (displacement := 1032) (offset := 1536) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have a3 : EcdhAt v (tick+3) 0x100542 live := ⟨p3.paired,fun here => (p3.position here).1⟩
  have bx3 : ∀ {r p k}, EcdhReach v (tick+3) r p k → r.regValue .rbx = stackPtr initial-504 :=
    fun here => ecdh_keep_register v cursor a2 a3 3 bx2 rfl (fun _ => of_decide_eq_true rfl) here
  have a4 : EcdhAt v (tick+4) 0x100545 live := a3.step key v rc ep call machine valid fp cursor
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p4 := RegisterEffect.AtPC.withStack cursor p3 a4 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have bx4 : ∀ {r p k}, EcdhReach v (tick+4) r p k → r.regValue .rbx = stackPtr initial-504 :=
    fun here => ecdh_keep_register v cursor a3 a4 3 bx3 rfl (fun _ => of_decide_eq_true rfl) here
  have p5 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp cursor
    ⟨0x100545,8,.sib 4 none 0 (.d32 1024),64,2⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p4
    (displacement := 1024) (offset := 1544) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have a5 : EcdhAt v (tick+5) 0x10054d live := ⟨p5.paired,fun here => (p5.position here).1⟩
  have bx5 : ∀ {r p k}, EcdhReach v (tick+5) r p k → r.regValue .rbx = stackPtr initial-504 :=
    fun here => ecdh_keep_register v cursor a4 a5 3 bx4 rfl (fun _ => of_decide_eq_true rfl) here
  have a6 : EcdhAt v (tick+6) 0x100550 live := a5.step key v rc ep call machine valid fp cursor
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p6 := RegisterEffect.AtPC.withStack cursor p5 a6 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have bx6 : ∀ {r p k}, EcdhReach v (tick+6) r p k → r.regValue .rbx = stackPtr initial-504 :=
    fun here => ecdh_keep_register v cursor a5 a6 3 bx5 rfl (fun _ => of_decide_eq_true rfl) here
  have p7 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp cursor
    ⟨0x100550,8,.sib 4 none 0 (.d32 1016),64,6⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p6
    (displacement := 1016) (offset := 1552) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have a7 : EcdhAt v (tick+7) 0x100558 live := ⟨p7.paired,fun here => (p7.position here).1⟩
  have bx7 : ∀ {r p k}, EcdhReach v (tick+7) r p k → r.regValue .rbx = stackPtr initial-504 :=
    fun here => ecdh_keep_register v cursor a6 a7 3 bx6 rfl (fun _ => of_decide_eq_true rfl) here
  have a8 : EcdhAt v (tick+8) 0x10055b live := a7.step key v rc ep call machine valid fp cursor
    (action := .keep) (by check_register_row) (fun _ h => h)
  have bx8 : ∀ {r p k}, EcdhReach v (tick+8) r p k → r.regValue .rbx = stackPtr initial-504 :=
    fun here => ecdh_keep_register v cursor a7 a8 3 bx7 rfl (fun _ => of_decide_eq_true rfl) here
  have a9 : EcdhAt v (tick+9) 0x10055e live := ecdh_store_slot v rc ep call machine valid fp cursor
    ⟨0x10055b,3,.base 3 .none,64,.move (.reg 0)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl a8 (off := 504) (by decide) (by decide) (by decide) (by
      intro r p k here
      change r.regValue .rbx + 0 = stackPtr initial - 504
      rw [bx8 here]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd,BitVec.add_zero])
  have bx9 : ∀ {r p k}, EcdhReach v (tick+9) r p k → r.regValue .rbx = stackPtr initial-504 :=
    fun here => ecdh_keep_register v cursor a8 a9 3 bx8 rfl (fun _ => of_decide_eq_true rfl) here
  have a10 : EcdhAt v (tick+10) 0x100562 live := ecdh_store_slot v rc ep call machine valid fp cursor
    ⟨0x10055e,4,.base 3 (.d8 8),64,.move (.reg 1)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl a9 (off := 496) (by decide) (by decide) (by decide) (by
      intro r p k here
      change r.regValue .rbx + 8 = stackPtr initial - 496
      rw [bx9 here]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd,BitVec.add_zero])
  have bx10 : ∀ {r p k}, EcdhReach v (tick+10) r p k → r.regValue .rbx = stackPtr initial-504 :=
    fun here => ecdh_keep_register v cursor a9 a10 3 bx9 rfl (fun _ => of_decide_eq_true rfl) here
  have a11 : EcdhAt v (tick+11) 0x100566 live := ecdh_store_slot v rc ep call machine valid fp cursor
    ⟨0x100562,4,.base 3 (.d8 16),64,.move (.reg 2)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl a10 (off := 488) (by decide) (by decide) (by decide) (by
      intro r p k here
      change r.regValue .rbx + 16 = stackPtr initial - 488
      rw [bx10 here]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd,BitVec.add_zero])
  have bx11 : ∀ {r p k}, EcdhReach v (tick+11) r p k → r.regValue .rbx = stackPtr initial-504 :=
    fun here => ecdh_keep_register v cursor a10 a11 3 bx10 rfl (fun _ => of_decide_eq_true rfl) here
  have a12 : EcdhAt v (tick+12) 0x10056a live := ecdh_store_slot v rc ep call machine valid fp cursor
    ⟨0x100566,4,.base 3 (.d8 24),64,.move (.reg 6)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl a11 (off := 480) (by decide) (by decide) (by decide) (by
      intro r p k here
      change r.regValue .rbx + 24 = stackPtr initial - 480
      rw [bx11 here]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd,BitVec.add_zero])
  obtain ⟨n,before⟩ := executed
  obtain ⟨u,nine,result,memory,after⟩ := ecdh_dh_return v rc ep call machine valid fp cursor a12 (path.trans twelve)
    pre start ⟨n+12,before.trans twelve⟩ frameZ ipZ
  exact ⟨u,twelve.trans nine,result,memory.symm ▸ bytes,after⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
