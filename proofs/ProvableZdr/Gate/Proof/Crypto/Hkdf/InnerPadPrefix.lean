import ProvableZdr.Gate.Proof.Crypto.Hkdf.InnerPadEntry
import ProvableZdr.Gate.Proof.Crypto.Hkdf.PadPrefix
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ShortKeyPrefix

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private theorem extractPadSetup : RegisterEffect.Sequence HkdfBody.table 2 0x20001497 GuardOp.live 0x200014a0 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (target := 0x2000149c) (action := .keep) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

private theorem expandPadSetup : RegisterEffect.Sequence HkdfBody.table 2 0x20001263 GuardOp.live 0x20001270 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (target := 0x20001268) (action := .keep) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

/-- The first HMAC pad has XORed all 64 bytes of the observed expand PRK's
normalized block and restored ordinary readiness at the first hash setup. -/
theorem expandInnerPadded {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (entry : e.after.RIP.toNat = expandOp.entry) (machine : MachineReady initial) (valid : expandOp.valid initial args)
    (obs : expandOp.observed e.after args) (fp : Footprint v .hkdf) :
    RegisterEffect.AtPC HkdfBody.table (frame .expand e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      195 0x2000129a GuardOp.live := by
  obtain ⟨_,_,run⟩ := labeledExpand.1 initial args machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v dep ep call machine valid fp run
  have returned := expandKeyReturned v dep ep call entry machine valid obs fp
  have setup := RegisterEffect.Sequence.run (w := .expand) (tick := 81) (by decide) v dep ep call machine valid fp src
    expandPadSetup ⟨returned.paired,fun here => (returned.position here).1⟩
  obtain ⟨t,elapsed,pad⟩ := expandInnerPadEntry v call obs machine valid
  exact padPrefix (w := .expand) (by decide) v dep ep call machine valid fp src .v101270 (wrapperPadRows (by simp))
    elapsed pad (fun _ hit => stackBytesInsideEntry (im := .hkdf) .expand v (stackOfValid .expand valid) (offset := 192)
      (by decide) (by decide) hit) setup.paired

/-- The two setup instructions and the complete first pad loop run after either
key-normalization branch returns to the extract caller. -/
theorem extractPadAfterKey {tick h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (fp : Footprint v .hkdf)
    (returned : StackPush.Located HkdfBody.table (frame .extract e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick GuardOp.live 0x20001497 520)
    (padEntry : ∃ t, Advances (returnBoundary initial) (tick+2) initial t ∧
      Common.Pad.Pre .v1014a0 (returnBoundary initial) t (stackPtr initial - 400)
        (Common.HMAC.keyBlock (Standard.saltKey (if args.salt.isEmpty then none else some args.salt)))) :
    RegisterEffect.AtPC HkdfBody.table (frame .extract e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+2+112) 0x200014be GuardOp.live := by
  obtain ⟨_,_,run⟩ := labeledExtract.1 initial args machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .extract args (by decide) v dep ep call machine valid fp run
  have setup := RegisterEffect.Sequence.run (w := .extract) (by decide) v dep ep call machine valid fp src
    extractPadSetup ⟨returned.paired,fun here => (returned.position here).1⟩
  obtain ⟨t,elapsed,pad⟩ := padEntry
  exact padPrefix (w := .extract) (by decide) v dep ep call machine valid fp src .v1014a0 (wrapperPadRows (by simp))
    elapsed pad (fun _ hit => stackBytesInsideEntry (im := .hkdf) .extract v (stackOfValid .extract valid) (offset := 400)
      (by decide) (by decide) hit) setup.paired

/-- All 64 indexed pad writes follow the short extract key helper's
actual return tick, for an absent or supplied salt. -/
theorem extractShortInnerPadded {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (entry : e.after.RIP.toNat = extractOp.entry) (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (obs : extractOp.observed e.after args) (fp : Footprint v .hkdf)
    (fits : (Standard.saltKey (if args.salt.isEmpty then none else some args.salt)).size ≤ 64) :
    let key := Standard.saltKey (if args.salt.isEmpty then none else some args.salt)
    RegisterEffect.AtPC HkdfBody.table (frame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (66+shortMemcpySteps key.size+2+112) 0x200014be GuardOp.live := by
  exact extractPadAfterKey v dep ep call machine valid fp
    (extractShortKeyReturned v dep ep call entry machine valid obs fp fits)
    (extractInnerPadEntry v call machine valid fits)

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
