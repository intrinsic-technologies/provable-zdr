import Hkdf.Proofs.Common.StreamPadding.Execution.BlockTrace
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence
import ProvableZdr.Gate.Proof.Crypto.Hkdf.PaddingStageRows

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Padding
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.StreamPadding Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (e : Edge) := Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

theorem inside {e ret initial s a} (v : EntryView e.after initial) (call : CryptoCall .hkdf e ret)
    (stk : Stack.Valid initial Wrapper.extract.stackBudget) (stack : stackPtr s = stackPtr initial-904)
    (hit : Execution.PaddingByte .key s a) : frame e a.toNat := by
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
  have cases : region = ⟨(stackPtr s-344).toNat,344⟩ ∨ region = ⟨(stackPtr s+64).toNat,64⟩ ∨
      region = ⟨(stackPtr s+128).toNat,32⟩ ∨ region = ⟨(stackPtr s+168).toNat,64⟩ := by
    simpa [writes,Variant.tail,Variant.hash,Variant.scratch] using member
  rcases cases with rfl | rfl | rfl | rfl
  · apply bounded 1248 344 (by decide) (by decide)
    simpa only [stack,BitVec.sub_sub,BitVec.reduceAdd] using covers
  · apply bounded 840 64 (by decide) (by decide)
    rwa [show stackPtr initial - BitVec.ofNat 64 840 = stackPtr s+64 by rw [stack]; bv_omega]
  · apply bounded 776 32 (by decide) (by decide)
    rwa [show stackPtr initial - BitVec.ofNat 64 776 = stackPtr s+128 by rw [stack]; bv_omega]
  · apply bounded 736 64 (by decide) (by decide)
    rwa [show stackPtr initial - BitVec.ofNat 64 736 = stackPtr s+168 by rw [stack]; bv_omega]

private abbrev dead : StatusFlag → Prop := fun _ => False

private theorem lengthSetup : RegisterEffect.Sequence HkdfBody.table 4 0x2001653e GuardOp.live 0x2001654c GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .write dead) (target := 0x20016542) (after := dead)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .write dead) (target := 0x20016546) (after := dead)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .write GuardOp.live) (target := 0x20016549) (after := GuardOp.live)
    _ (fun _ h => h)
  · exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop
  · apply RegisterEffect.register rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ (fun _ => rfl) rfl
    intro r
    refine ⟨_,rfl,?_⟩
    intro f hf
    cases f <;> first | rfl | exact (hf rfl).elim

/-- The two shifts can discard flags. OR restores the live set before the
byte-swap and the big-endian 64-bit length store. -/
theorem lengthPrefix {h e ret state initial f g n m tick s args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .hkdf e ret) (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (fp : Footprint v .hkdf) (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) tick initial s) (rip : s.RIP = 0x2001653e)
    (trace : _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? (returnBoundary initial) s 5 (fun a => frame e a.toNat))
    (base : PairedPrefix HkdfBody.table (frame e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick GuardOp.live) :
    PairedPrefix HkdfBody.table (frame e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after (tick+5) GuardOp.live := by
  have start : RegisterEffect.AtPC HkdfBody.table (frame e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick 0x2001653e GuardOp.live := by
    refine ⟨base,?_⟩
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans path)
    exact rip
  have storeAt := lengthSetup.run (w := .extract) (by decide) v dep ep call machine valid fp src start
  obtain ⟨x,val,reg,ip,op⟩ := registeredMove (pc := 0x2001654c) (by decide)
  apply PairedPrefix.extend src storeAt.paired (by omega)
  intro j r p k here lo hi rd i
  obtain rfl : j = tick+4 := by omega
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨t,q,u,owned,tr,qr,kr,af,pf⟩ := ScalarStore.reached .extract args (by decide) v dep ep call machine valid fp
    src path trace (tick := 4) (by decide) here reg ((cur.fullCPU.rip.symm.trans (storeAt.rip here)).trans ip)
    (live := GuardOp.live) (fun f h => rd.flags f h.1) (fun f h => rd.shadowFlags f h.1)
    (by simp [ScalarStore.FlagInputEq,op,ScalarStore.flagInput]) (by simp [ScalarStore.FlagInputEq,op,ScalarStore.flagInput])
    (by simp [ScalarStore.Live,op]) rd.shadow rd.kernel i
  exact ⟨t,q,u,owned,tr,qr,kr,af,pf⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Padding
