import Hkdf.Proofs.Standard.Traced.Finalizer.Padding
import Hkdf.Proofs.Standard.Finalize.Suffix.WithState
import Hkdf.Proofs.Standard.Finalize.Suffix.Return
import Hkdf.Proofs.Standard.Finalize.Suffix.Outer.Prepare.Execution
import ProvableZdr.Gate.Proof.Crypto.Hkdf.FinalizerEntry
import ProvableZdr.Gate.Proof.Crypto.Hkdf.FinalizerPaddingRows
import ProvableZdr.Gate.Proof.Crypto.Hkdf.PaddingBlocks
import ProvableZdr.Gate.Proof.Crypto.Hkdf.PaddingCompression
import ProvableZdr.Gate.Proof.Crypto.Hkdf.FinalizerPrepare
import ProvableZdr.Gate.Proof.Crypto.Hkdf.StackBlock

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.SHA256 Common.StreamPadding Spec Spec.Gate
open Hkdf.Proofs.Common.Instructions.LegacyLoad
open Hkdf.Proofs.Common.SHA256.Compression
attribute [local instance] bodyBindings

private abbrev Covered {e : Edge} {initial} (v : EntryView e.after initial) (tick : Nat) (s : RamState) :=
  Advances (returnBoundary initial) tick initial s ∧ PairedPrefix HkdfBody.table (callFrame .extract e)
    (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick GuardOp.live

private abbrev frame (e : Edge) := Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private theorem inside {e ret initial s a} (v : EntryView e.after initial) (call : CryptoCall .hkdf e ret)
    (stk : Stack.Valid initial Wrapper.extract.stackBudget) (stack : stackPtr s = stackPtr initial-936)
    (hit : Execution.PaddingByte .hmac s a) : frame e a.toNat := by
  have bounded (d l : Nat) (below : d ≤ Wrapper.extract.stackBudget) (above : l ≤ d)
      (h : (⟨(stackPtr initial - BitVec.ofNat 64 d).toNat,l⟩ : MemoryRegion).Contains a.toNat) : frame e a.toNat := by
    have start := P256.Proofs.Program.stack_sub_toNat stk below
    have sp : stackPtr initial = stackPtr e.after := v.registers .rsp
    have top : (stackPtr e.after).toNat + 8 = (stackPtr e.before).toNat := call.stack
    have room : Wrapper.extract.stackBudget ≤ (stackPtr initial).toNat := stk.2.2.1
    change _ ≤ a.toNat ∧ a.toNat < _+l at h
    rw [start] at h
    change (stackPtr initial).toNat - d ≤ a.toNat ∧ a.toNat < (stackPtr initial).toNat - d + l at h
    refine .inr (.inl ?_)
    rw [← sp] at top ⊢
    omega
  obtain ⟨region,member,covers⟩ := hit
  have cases : region = ⟨(stackPtr s-344).toNat,344⟩ ∨ region = ⟨(stackPtr s+72).toNat,64⟩ ∨
      region = ⟨(stackPtr s+136).toNat,32⟩ ∨ region = ⟨(stackPtr s+8).toNat,64⟩ := by
    simpa [writes,Variant.tail,Variant.hash,Variant.scratch] using member
  rcases cases with rfl | rfl | rfl | rfl
  · apply bounded 1280 344 (by decide) (by decide)
    simpa only [stack,BitVec.sub_sub,BitVec.reduceAdd] using covers
  · apply bounded 864 64 (by decide) (by decide)
    rwa [show stackPtr initial - BitVec.ofNat 64 864 = stackPtr s+72 by rw [stack]; bv_omega]
  · apply bounded 800 32 (by decide) (by decide)
    rwa [show stackPtr initial - BitVec.ofNat 64 800 = stackPtr s+136 by rw [stack]; bv_omega]
  · apply bounded 928 64 (by decide) (by decide)
    rwa [show stackPtr initial - BitVec.ofNat 64 928 = stackPtr s+8 by rw [stack]; bv_omega]

private theorem lengthSetup : RegisterEffect.Sequence HkdfBody.table 4 0x2000de9a GuardOp.live 0x2000dea8 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .write (fun _ => False)) (target := 0x2000de9e) (after := fun _ => False)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .write (fun _ => False)) (target := 0x2000dea2) (after := fun _ => False)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .write GuardOp.live) (target := 0x2000dea5) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

private theorem lengthPrefix {h e ret state initial f g n m tick s args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .hkdf e ret) (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (fp : Footprint v .hkdf) (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) tick initial s) (rip : s.RIP = 0x2000de9a)
    (trace : _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? (returnBoundary initial) s 5 (fun a => frame e a.toNat))
    (base : PairedPrefix HkdfBody.table (frame e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick GuardOp.live) :
    PairedPrefix HkdfBody.table (frame e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after (tick+5) GuardOp.live := by
  have start : RegisterEffect.AtPC HkdfBody.table (frame e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick 0x2000de9a GuardOp.live := by
    refine ⟨base,?_⟩
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans path)
    exact rip
  have setup := lengthSetup.run (w := .extract) (by decide) v dep ep call machine valid fp src start
  obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2000dea8) (by decide)
  apply PairedPrefix.extend src setup.paired (by omega)
  intro j r p k here lo hi rd i
  obtain rfl : j = tick+4 := by omega
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨t,q,u,owned,tr,qr,kr,af,pf⟩ := ScalarStore.reached .extract args (by decide) v dep ep call machine valid fp
    src path trace (tick := 4) (by decide) here reg ((cur.fullCPU.rip.symm.trans (setup.rip here)).trans ip)
    (live := GuardOp.live) (fun f h => rd.flags f h.1) (fun f h => rd.shadowFlags f h.1)
    (by simp [ScalarStore.FlagInputEq,op,ScalarStore.flagInput]) (by simp [ScalarStore.FlagInputEq,op,ScalarStore.flagInput])
    (by simp [ScalarStore.Live,op]) rd.shadow rd.kernel i
  exact ⟨t,q,u,owned,tr,qr,kr,af,pf⟩

private theorem paddingRunner {e : Edge} {h ret state initial f g n m helper args} (v : EntryView e.after initial)
    (facts : CallFacts .extract args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (stack : stackPtr helper = stackPtr initial-528) :
    Execution.BlockRunner .hmac helper (returnBoundary initial) 144 (Covered v) := by
  have physicalStack {s : RamState} (sp : stackPtr s = base .hmac helper) : stackPtr s = stackPtr initial-936 := by
    change stackPtr s = stackPtr helper-408 at sp
    rw [sp,stack,BitVec.sub_sub]; rfl
  have stk := stackOfValid .extract facts.valid
  constructor
  · intro tick s last current pre running rsp rip
    obtain ⟨t,steps,rd,ran,held,trace⟩ := Execution.copy_observed .hmac last pre running rsp rip _
      (Padding.copiesRegistered last).restrict
    have owned := trace.mono (fun _ h => inside v facts.call stk (physicalStack rsp) h)
    refine ⟨_,t,⟨current.1.trans steps,?_⟩,steps,rd,ran,held⟩
    cases last
    · exact stackBlockPrefix (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
        facts.footprint src _ Padding.firstCopy Padding.firstCopyStack current.1 owned (depth := 936)
        (physicalStack rsp) (by decide) (by decide) current.2
    · exact stackBlockPrefix (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
        facts.footprint src _ Padding.lastCopy Padding.lastCopyStack current.1 owned (depth := 936)
        (physicalStack rsp) (by decide) (by decide) current.2
  · intro tick s current pre running rsp rip
    obtain ⟨t,steps,rd,ran,held,trace⟩ := Execution.zero_observed .hmac pre running rsp rip _ Padding.zerosRegistered.restrict
    have owned := trace.mono (fun _ h => inside v facts.call stk (physicalStack rsp) h)
    have paired := stackBlockPrefix (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
      facts.footprint src _ Padding.clearTail Padding.clearTailStack current.1 owned (depth := 936)
      (physicalStack rsp) (by decide) (by decide) current.2
    exact ⟨_,t,⟨current.1.trans steps,paired⟩,steps,rd,ran,held⟩
  · intro tick s current pre running rsp rip
    obtain ⟨t,steps,rd,ran,held,trace⟩ := Execution.length_observed .hmac pre running rsp rip _ Padding.lengthRegistered
    have owned := trace.mono (fun _ h => inside v facts.call stk (physicalStack rsp) h)
    have paired := lengthPrefix v facts.reached facts.endpoint facts.call facts.machine facts.valid facts.footprint src
      current.1 (by exact rip) owned current.2
    exact ⟨_,t,⟨current.1.trans steps,paired⟩,steps,rd,ran,held⟩
  · intro tick s bytes hash last current pre running rsp rip dst input count data words
    obtain ⟨c,write,one,sp,out,srcBuf,back,sha,post⟩ := Execution.compress_for_result .hmac last pre running rsp rip
      dst input count data words
    have callPC : RegisterEffect.AtPC HkdfBody.table (frame e) (returnBoundary initial) v.watch initial
        (runnerRAM v) e.after tick (Variant.hmac.pc (if last then .lastCall else .firstCall)) GuardOp.live := by
      refine ⟨current.2,?_⟩
      intro r p k here
      cases Option.some.inj (here.rawAdvances.1.symm.trans current.1)
      exact rip
    let pc := Variant.hmac.pc (if last then .lastCall else .firstCall)
    have row : StackPush.Registered HkdfBody.table pc 0x200095c0 (.imm (pc+5)) := by
      cases last <;> exact StackPush.register rfl rfl rfl
    have stack : stackPtr s = stackPtr initial-936 := physicalStack rsp
    have push : pushAddr s = stackPtr initial-944 := by
      change stackPtr s-8=_
      rw [stack,BitVec.sub_sub]
      rfl
    have stackC : stackPtr c = stackPtr initial-944 := sp.trans push
    have hashAddr : c.regValue .rdi = stackPtr initial-800 := by
      change c.regValue .rdi = stackPtr s + 136 at out
      rw [out,stack]
      bv_omega
    have inputAddr : c.regValue .rsi = stackPtr initial-928 := by
      change c.regValue .rsi = stackPtr s + 8 at srcBuf
      rw [srcBuf,stack]
      bv_omega
    have pages : (Stack.region initial Wrapper.extract.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables := by
      obtain ⟨_,wrapper⟩ := facts.valid
      exact fun a ha page => (wrapper.stackSeparation.2 _ (by simp <;> rfl)).2 a ha (.inr page)
    obtain ⟨t,steps,result,returned⟩ := Compression.stackCall (w := .extract) (by decide) rfl v facts.reached facts.endpoint facts.call
      facts.machine facts.valid facts.footprint src current.1 one write (depth := 936) push stackC (hashOff := 800) hashAddr (inputOff := 928) inputAddr
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) pages sha row callPC
    rw [back] at returned
    exact ⟨_,t,⟨current.1.trans steps,returned.paired⟩,steps,post result⟩

/-- Retain the absolute wrapper tick while stream padding counts from its own entry. -/
private theorem selectRunner {e : Edge} {initial helper} (v : EntryView e.after initial)
    (runner : Execution.BlockRunner .hmac helper (returnBoundary initial) 144 (Covered v)) :
    Execution.BlockRunner .hmac helper (returnBoundary initial) 144 (fun _ s => Sel v s) := by
  constructor
  · rintro _ s last ⟨tick,seen⟩ pre running rsp rip
    obtain ⟨fuel,t,picked,result⟩ := runner.copy last seen pre running rsp rip
    exact ⟨fuel,t,⟨tick+fuel,picked⟩,result⟩
  · rintro _ s ⟨tick,seen⟩ pre running rsp rip
    obtain ⟨fuel,t,picked,result⟩ := runner.zero seen pre running rsp rip
    exact ⟨fuel,t,⟨tick+fuel,picked⟩,result⟩
  · rintro _ s ⟨tick,seen⟩ pre running rsp rip
    obtain ⟨fuel,t,picked,result⟩ := runner.length seen pre running rsp rip
    exact ⟨fuel,t,⟨tick+fuel,picked⟩,result⟩
  · rintro _ s bytes hash last ⟨tick,seen⟩ pre running rsp rip dst input count data words
    obtain ⟨fuel,t,picked,result⟩ := runner.compress last seen pre running rsp rip dst input count data words
    exact ⟨fuel,t,⟨tick+fuel,picked⟩,result⟩

open Standard.Finalize in
theorem fromHmac {e : Edge} {h ret state initial f g n m tick c args} {key message : ByteArray}
    (v : EntryView e.after initial) (facts : CallFacts .extract args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : AtF v tick 0x2000dd90 528) (path : Advances (returnBoundary initial) tick initial c)
    (pre : CalleePre c (returnBoundary initial) 0x2000dd90 144 176 1264)
    (sp : stackPtr c = stackPtr initial - 528) (si : c.regValue .rsi = stackPtr initial - 192)
    (hmac : Common.HmacAt c (c.regValue .rsi) key message) (size : 64 + message.size < 2^61) :
    ∃ s, Sel v s ∧ Suffix.State c (returnBoundary initial) s ∧ s.RIP = 0x2000df0d ∧
      HashStateAt s (stackPtr c - 272) (Suffix.innerHash key message) ∧
      HashStateAt s (stackPtr c - 232) (Suffix.outerHash key) ∧
      loadBytes s.external (stackPtr c - 200) 8 = .ok 1 := by
  obtain ⟨s,picked,running,rip,rsp,rbx,inner,outer,count,saved,rbp,mxcsr,fcw⟩ :=
    Standard.Finalize.StreamPadding.run_with pre size (Sel v)
      (entry v facts src entered path pre sp si hmac) (selectRunner v (paddingRunner v facts src sp))
      _ _ Padding.loadsRegistered.restrict Padding.marksRegistered.restrict (by
        rintro start out fuel ⟨j,cov⟩ _ stack stages elapsed
        refine ⟨j+fuel,cov.1.trans elapsed,?_⟩
        apply Padding.preparePrefix v facts.reached facts.endpoint facts.call facts.machine facts.valid facts.footprint src
          stages cov.1 _ cov.2
        rw [stack,sp,BitVec.sub_sub]
        rfl)
  exact ⟨s,picked,⟨running,rsp,rbx,saved,rbp,mxcsr,fcw⟩,rip,inner,outer,count⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer
