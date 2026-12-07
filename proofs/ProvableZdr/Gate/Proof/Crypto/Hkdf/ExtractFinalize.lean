import Hkdf.Proofs.Standard.Traced.Finalize
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExtractAssembly
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ShortCalled
import ProvableZdr.Gate.Proof.Crypto.Hkdf.MemcpyPrefix

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Spec Spec.Gate
attribute [local instance] bodyBindings

/-- The HMAC finalizer at 0x2000dd90 as a paired callee, from its entry to its return. -/
def FinalizerRows : Prop :=
  ∀ (args : ExtractArgs) {h} {e : Edge} {ret state initial} (v : EntryView e.after initial),
    CallFacts .extract args v h ret state → ∀ {tick c : _} {key message : ByteArray},
    StackPush.Located HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick GuardOp.live 0x2000dd90 528 →
    Advances (returnBoundary initial) tick initial c →
    CalleePre c (returnBoundary initial) 0x2000dd90 144 176 1264 → stackPtr c = stackPtr initial - 528 →
    c.regValue .rsi = stackPtr initial - 192 → c.regValue .rdi = stackPtr initial - 400 →
    Common.HmacAt c (c.regValue .rsi) key message → 64 + message.size < 2^61 →
    ∃ tick' t, Covered v tick' t ∧ CalleeResult c t (returnBoundary initial) 176 1264 ∧
      (registerRegion c .rdi 32).HasBytes t.external
        (Standards.RFC.HMAC.hmac Standards.NIST.SHA2.SHA256.hashBytes 64 key message)

private theorem copySetup : RegisterEffect.Sequence HkdfBody.table 4 0x20001724 GuardOp.live 0x20001739 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000172c) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x20001731) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x20001736) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

private theorem finalizerSetup : RegisterEffect.Sequence HkdfBody.table 2 0x2000173f GuardOp.live 0x20001747 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x20001744) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

/-- Bytes of the Standard stack frame are watched. -/
theorem stackWatched {args h} {e : Edge} {ret state initial f g n m} (v : EntryView e.after initial)
    (facts : CallFacts .extract args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    {off bytes j : Nat} (below : off ≤ 1792) (above : bytes ≤ off+8) (hj : j < bytes) :
    v.watch (stackPtr initial - BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  obtain ⟨_,pre⟩ := facts.valid
  have room := Hkdf.Proofs.Common.CallFrame.stack_bounds pre.stack
  change 1792 ≤ (stackPtr initial).toNat ∧ (stackPtr initial).toNat + 8 < 2^32 at room
  apply ScalarStore.watchFootprint facts.footprint src
    (keyResidentAtCall .extract v facts.reached facts.endpoint facts.call facts.footprint)
  · simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · exact stackBytesInside .extract v facts.call (stackOfValid .extract facts.valid) (offset := off) (bytes := bytes)
      below above ⟨j,hj,rfl⟩

/-- The context copy and the finalizer call on the paired run, given the finalizer's rows. -/
theorem finalizeOf (finalizer : FinalizerRows) : FinalizeRows := by
  intro args h e ret state initial v facts inputs ctx tick s base ready done
  have key : (operation .extract).2.image ≠ .aesGcm := by decide
  obtain ⟨_,_,run⟩ := labeledExtract.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .extract args key v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint run
  have stk := stackOfValid .extract facts.valid
  obtain ⟨u,w,c,⟨n,covU⟩,ripU,setupRun,ripW,write,pushed,callRun,stateC,pre,hmac,spC,siC,diC,retC,ptrC,size⟩ :=
    Standard.Finalize.prepare_with ctx done (fun t => ∃ n, Covered v n t) (by
      intro u a steps _ _ writeU push one spA preA len src' dst'
      have atSetup := copySetup.run (w := .extract) key v facts.reached facts.endpoint facts.call facts.machine
        facts.valid facts.footprint src (base.atPC done.rip)
      obtain ⟨reg,word,_⟩ := IndirectCall.hkdf_checked (s := ⟨0x20001739,0xfffbd9,0x2000dd60⟩) (by decide)
      have pathU := base.1.trans steps
      obtain ⟨called,_⟩ := memoryCalledAt (w := .extract) key v facts.reached facts.endpoint facts.call facts.machine
        facts.valid facts.footprint src atSetup reg word pathU writeU (depth := 528) push (by
          intro addr hit
          rw [push] at hit
          exact stackBytesInsideEntry (im := .hkdf) .extract v stk (offset := 528) (bytes := 8) (by decide) (by decide) hit)
      have returned := memcpyPrefix (w := .extract) key rfl v facts.reached facts.endpoint facts.call facts.machine
        facts.valid facts.footprint src preA len (by decide) (pathU.trans one) (depth := 520) spA (by decide)
        (by intro j hj; rw [show rsi.read a = _ from src']; exact stackWatched v facts src (off := 400) (bytes := 144)
              (by decide) (by decide) hj)
        (by intro addr hit
            change (Component.mem (a.regValue .rdi) 144).Covers addr at hit
            rw [dst'] at hit
            exact stackBytesInsideEntry (im := .hkdf) .extract v stk (offset := 192) (bytes := 144) (by decide) (by decide) hit)
        called
      obtain ⟨t,elapsed,result,bytes,frame⟩ := (Common.Memory.memcpy_with_ticks preA len (by decide)).1
      exact ⟨t,⟨_,(pathU.trans one).trans elapsed,returned.paired⟩,result,bytes,frame⟩)
  have atCall := finalizerSetup.run (w := .extract) key v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src (covU.atPC ripU)
  have pathW := covU.1.trans setupRun
  have pathC := pathW.trans callRun
  have entered : StackPush.Located HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (n+2+1) GuardOp.live 0x2000dd90 528 := by
    have atFin : RegisterEffect.AtPC HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial
        (runnerRAM v) e.after (n+2+1) 0x2000dd90 GuardOp.live := by
      apply RegisterEffect.AtPC.advance src atCall
      intro r p k here i
      cases Option.some.inj (here.rawAdvances.1.symm.trans pathW)
      obtain ⟨_,_,_,_,cur⟩ := here.cursor src
      obtain ⟨t,q,u,owned,rd,held,_⟩ := StackPush.reached (w := .extract) key v facts.reached facts.endpoint
        facts.call facts.machine facts.valid facts.footprint src here
        (show StackPush.Registered HkdfBody.table 0x20001747 0x2000dd90 (.imm 0x2000174c) from StackPush.register rfl rfl rfl)
        (cur.fullCPU.rip.symm.trans ripW) (atCall.paired.2 here) ⟨write.low,write.mem,write.tables⟩
        (fun _ hit => stackBytesInsideEntry (im := .hkdf) .extract v stk (offset := 528) (bytes := 8) (by decide) (by decide)
          (by rw [pushed] at hit; exact hit)) i
      exact ⟨t,q,u,owned,rd,held.rip⟩
    refine ⟨atFin.paired,?_⟩
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans pathC)
    exact ⟨pre.rip,spC⟩
  obtain ⟨_,t,covT,result,bytes⟩ := finalizer args v facts entered pathC pre spC siC diC hmac size
  exact ⟨_,t,_,covT,Standard.Finalize.digest_ready_of_callee ctx stateC result spC diC retC ptrC bytes⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract
