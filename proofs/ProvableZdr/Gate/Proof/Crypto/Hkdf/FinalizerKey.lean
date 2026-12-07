import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeyOutput
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ShortCopyPrefix
import ProvableZdr.Gate.Proof.Crypto.Hkdf.FinalizerEntry

set_option maxRecDepth 8192
namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Spec Spec.Gate
attribute [local instance] bodyBindings

variable {e : Edge} {h ret state initial args f g n m} (v : EntryView e.after initial)
    (facts : CallFacts .extract args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
include facts src

private theorem keyOutput {t helper before} {digest : ByteArray} (ctx : Key.Context helper (returnBoundary initial) digest)
    (built : Key.Ready helper (returnBoundary initial) digest t) (cov : Covered v before t)
    (sp : stackPtr helper = stackPtr initial - 944) (dest : helper.regValue .rdi = stackPtr initial - 864)
    (back : returnBoundary helper = ⟨0x2000e0c0, stackPtr initial-936⟩) :
    ∃ final, Sel v final ∧ CalleeResult helper final (returnBoundary initial) 64 720 ∧
      (registerRegion helper .rdi 64).HasBytes final.external (Common.HMAC.keyBlock digest) := by
  have base : stackPtr t = stackPtr initial - 1320 := by rw [built.rsp,Key.blockAddress,sp,BitVec.sub_sub]; rfl
  obtain ⟨copied,copyRun,copyPC,copySP,stores⟩ := keyOutputTrace ctx built
  obtain ⟨final,exit,allStores,post,bytes⟩ := keyReturnTrace ctx built
  have outSP : stackPtr final = (returnBoundary helper).rsp := post.rsp
  have outIP := post.rip
  rw [back] at outSP outIP
  have located : AtF v (before+23) 0x20016692 944 := by
    apply keyReleaseAndRestore (w := .extract) (tick := before+17) (depth := 944) (by decide) rfl
      v facts.reached facts.endpoint facts.call facts.machine facts.valid facts.footprint src _ (by decide)
    constructor
    · apply keyOutputPrefix (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
        facts.footprint src keyOutputRows cov.1 (depth := 1320) _ base (by decide) (by decide) cov.2
      apply stores.mono
      intro a hit
      rw [dest] at hit
      exact stackBytesInsideEntry (im := .hkdf) .extract v (stackOfValid .extract facts.valid) (offset := 864) (by decide) (by decide) hit
    · intro r p k here
      cases Option.some.inj (here.rawAdvances.1.symm.trans (cov.1.trans copyRun))
      exact ⟨copyPC,copySP.trans base⟩
  have returned := nestedReturn (w := .extract) (depth := 936) (by decide) v facts.reached facts.endpoint facts.call
    facts.machine facts.valid facts.footprint src located (by decide) ⟨_,rfl,rfl⟩
    (fun here => outputReturnLow here cov.1 allStores (located.position here).1) (cov.1.trans exit) outIP outSP
  exact ⟨final,⟨_,cov.1.trans exit,returned.paired⟩,post,bytes⟩

/-- The outer key helper takes its short-key path and copies the 32-byte digest. -/
theorem shortKey {tick helper} {digest : ByteArray} (ctx : Key.Context helper (returnBoundary initial) digest)
    (size : digest.size = 32) (entry : AtF v tick 0x20016320 944)
    (path : Advances (returnBoundary initial) tick initial helper) (sp : stackPtr helper = stackPtr initial-944)
    (dest : helper.regValue .rdi = stackPtr initial-864) (input : helper.regValue .rsi = stackPtr initial-720)
    (back : returnBoundary helper = ⟨0x2000e0c0, stackPtr initial-936⟩) :
    ∃ final, Sel v final ∧ CalleeResult helper final (returnBoundary initial) 64 720 ∧
      (registerRegion helper .rdi 64).HasBytes final.external (Common.HMAC.keyBlock digest) := by
  obtain ⟨_,wrap⟩ := facts.valid
  have pages : (Stack.region initial Wrapper.extract.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables :=
    fun a ha page => (wrap.stackSeparation.2 _ (Vector.mem_singleton_self _)).2 a ha (.inr page)
  have saved := StackPush.Sequence.run (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src keySaveSequence entry pages (by decide) (by decide)
  have locals := RegisterEffect.Sequence.run (w := .extract) (tick := tick+5) (by decide) v facts.reached facts.endpoint
    facts.call facts.machine facts.valid facts.footprint src allocateKeyLocal ⟨saved.paired,fun here => (saved.position here).1⟩
  obtain ⟨z,u,m,save,clear,marked,cmp,one,branch⟩ := keyClearTrace ctx
  have cleared := keyClearPrefix (w := .extract) (by decide) rfl v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src locals.paired (path.trans save) clear (marked.mono (fun _ hit => .inr (.inl
      (stackInside v facts.call wrap.stack (depth := 944) (by decide) sp hit)))) cmp one branch
  obtain ⟨z,t,setup,pc,mov,_,_,write,slot⟩ := shortCallSite path ctx (by omega)
  have loc : RegisterEffect.AtPC HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+17) 0x20016380 GuardOp.live := by
    refine ⟨cleared,?_⟩
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans setup)
    exact pc
  have row : RegisterEffect.Registered HkdfBody.table 0x20016380 0x20016383 .keep := by check_register_row
  have argsAt := loc.step (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
    facts.footprint src row (after := GuardOp.live) (fun _ h => h)
  obtain ⟨reg,word,_⟩ := IndirectCall.hkdf_checked (s := ⟨0x20016383,0xfeaf8f,0x2000dd60⟩) (by decide)
  have addr : pushAddr t = stackPtr initial-1328 := by rw [slot,sp,BitVec.sub_sub]; rfl
  obtain ⟨called,_⟩ := memcpyCalledAt (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src argsAt reg word (setup.trans mov) write (depth := 1328) addr (by
      intro a hit
      rw [addr] at hit
      exact stackBytesInsideEntry (im := .hkdf) .extract v wrap.stack (offset := 1328) (bytes := 8) (by decide) (by decide) hit)
  have block : Key.blockAddress helper = stackPtr initial-1320 := by rw [Key.blockAddress,sp,BitVec.sub_sub]; rfl
  obtain ⟨c,same,source⟩ : ∃ cp : ShortCopy initial (returnBoundary initial) digest (tick+19) (stackPtr initial-1320),
      cp.helper = helper ∧ cp.copy.regValue .rsi = helper.regValue .rsi := by
    rw [← block]
    exact shortCopySource path ctx (by omega)
  have next := shortCopyPrefix (w := .extract) (depth := 1320) (by decide) rfl v facts.reached facts.endpoint facts.call
    facts.machine facts.valid facts.footprint src c (by omega) (by decide) (by
      intro j hj
      rw [show rsi.read c.copy = stackPtr initial-720 from source.trans input]
      exact stackWatched v facts src (off := 720) (bytes := digest.size) (by decide) (by omega) hj) (by
      intro a hit
      rw [show rdi.read c.copy = stackPtr initial-1320 from c.dest] at hit
      exact stackBytesInsideEntry (im := .hkdf) .extract v wrap.stack (offset := 1320) (bytes := digest.size)
        (by decide) (by omega) hit) called
  have reached := (c.entered.trans c.elapsed).trans c.finalJump
  rw [c.alignedSteps] at reached
  exact keyOutput v facts src ctx (same ▸ c.ready) ⟨reached,next.paired⟩ sp dest back

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer
