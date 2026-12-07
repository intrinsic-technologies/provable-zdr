import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeyFrame
import Hkdf.Proofs.Key.Short

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- The selected key helper reaches the indirect CALL with its original
memcpy pointer and a writable, measured return-address slot. -/
theorem shortCallSite {initial s b prior key} (path : Advances b prior initial s)
    (ctx : Key.Context s b key) (fits : key.size ≤ 64) :
    ∃ z t, Advances b (prior+17) initial z ∧ z.RIP = 0x20016380 ∧ Advances b 1 z t ∧ t.RIP = 0x20016383 ∧
      callMemPtr 0x20016383 (.rip 0xfeaf8f) t = 0x2000dd60 ∧
      MemWritable t (pushAddr t) 8 ∧ pushAddr t = stackPtr s - 384 := by
  obtain ⟨z,setup,pre,branch,_⟩ := keyEntryTrace ctx
  have ip : z.RIP = 0x20016380 := branch.elim And.right (fun h => (Nat.not_lt_of_ge fits h.1).elim)
  obtain ⟨t,_,_,_,move,pc,target,write,slot,_⟩ := Key.Short.run_nested ctx pre ip fits
  exact ⟨z,t,path.trans setup,ip,move,pc,target,write,slot⟩

theorem extractShortCallSite {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (entry : e.after.RIP.toNat = extractOp.entry) (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (fp : Footprint v .hkdf)
    (fits : (Standard.saltKey (if args.salt.isEmpty then none else some args.salt)).size ≤ 64) :
    RegisterEffect.AtPC HkdfBody.table (frame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      40 0x20016383 GuardOp.live ∧
    ∃ t, Advances (returnBoundary initial) 40 initial t ∧ callMemPtr 0x20016383 (.rip 0xfeaf8f) t = 0x2000dd60 ∧
      MemWritable t (pushAddr t) 8 ∧ pushAddr t = stackPtr initial - 912 ∧
      ∀ a, (Component.mem (pushAddr t) 8).Covers a → frame .extract e a.toNat := by
  obtain ⟨_,_,run⟩ := labeledExtract.1 initial args machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .extract args (by decide) v dep ep call machine valid fp run
  obtain ⟨_,s,first,_,_,_,invoked,ctx,sp,_,_⟩ := extractKeyInvocation v call machine valid
  obtain ⟨z,t,setup,pc,mov,_,target,write,slot⟩ := shortCallSite (first.trans invoked) ctx fits
  have loc : RegisterEffect.AtPC HkdfBody.table (frame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after 39 0x20016380 GuardOp.live := by
    refine ⟨extractKeyTestPrefix v dep ep call entry machine valid fp,?_⟩
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans setup)
    exact pc
  have row : RegisterEffect.Registered HkdfBody.table 0x20016380 0x20016383 .keep := by check_register_row
  have addr : pushAddr t = stackPtr initial - 912 := by rw [slot,sp,BitVec.sub_sub]; rfl
  refine ⟨loc.step (w := .extract) (by decide) v dep ep call machine valid fp src row (fun _ h => h),
    t,setup.trans mov,target,write,addr,?_⟩
  intro a hit
  exact stackBytesInsideEntry (im := .hkdf) .extract v (stackOfValid .extract valid) (offset := 912) (by decide) (by decide) (addr ▸ hit)

theorem expandShortCallSite {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (entry : e.after.RIP.toNat = expandOp.entry) (machine : MachineReady initial) (valid : expandOp.valid initial args)
    (obs : expandOp.observed e.after args) (fp : Footprint v .hkdf) :
    RegisterEffect.AtPC HkdfBody.table (frame .expand e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      36 0x20016383 GuardOp.live ∧
    ∃ t, Advances (returnBoundary initial) 36 initial t ∧ callMemPtr 0x20016383 (.rip 0xfeaf8f) t = 0x2000dd60 ∧
      MemWritable t (pushAddr t) 8 ∧ pushAddr t = stackPtr initial - 768 ∧
      ∀ a, (Component.mem (pushAddr t) 8).Covers a → frame .expand e a.toNat := by
  obtain ⟨_,_,run⟩ := labeledExpand.1 initial args machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v dep ep call machine valid fp run
  obtain ⟨_,s,first,_,_,_,invoked,ctx,sp,_,_⟩ := expandKeyInvocation v call obs machine valid
  have len : args.prk.size = 32 := obs.2.1
  have fits : args.prk.size ≤ 64 := by omega
  obtain ⟨z,t,setup,pc,mov,_,target,write,slot⟩ := shortCallSite (first.trans invoked) ctx fits
  have loc : RegisterEffect.AtPC HkdfBody.table (frame .expand e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after 35 0x20016380 GuardOp.live := by
    refine ⟨expandKeyTestPrefix v dep ep call entry machine valid obs fp,?_⟩
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans setup)
    exact pc
  have row : RegisterEffect.Registered HkdfBody.table 0x20016380 0x20016383 .keep := by check_register_row
  have addr : pushAddr t = stackPtr initial - 768 := by rw [slot,sp,BitVec.sub_sub]; rfl
  refine ⟨loc.step (w := .expand) (by decide) v dep ep call machine valid fp src row (fun _ h => h),
    t,setup.trans mov,target,write,addr,?_⟩
  intro a hit
  exact stackBytesInsideEntry (im := .hkdf) .expand v (stackOfValid .expand valid) (offset := 768) (by decide) (by decide) (addr ▸ hit)

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
