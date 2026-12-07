import ProvableZdr.Gate.Proof.Crypto.Hkdf.ShortCopyPrefix
import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeyOutput

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- Starting at expand's outer CALL with its observed 32-byte PRK, pair every
physical step through the nested key-helper RET at tick 81. -/
theorem expandKeyReturned {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (entry : e.after.RIP.toNat = expandOp.entry) (machine : MachineReady initial) (valid : expandOp.valid initial args)
    (obs : expandOp.observed e.after args) (fp : Footprint v .hkdf) :
    StackPush.Located HkdfBody.table (frame .expand e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      81 GuardOp.live 0x20001263 376 := by
  obtain ⟨_,_,run⟩ := labeledExpand.1 initial args machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v dep ep call machine valid fp run
  obtain ⟨called,_⟩ := expandMemcpyCalled v dep ep call entry machine valid obs fp
  obtain ⟨c,source,dest⟩ := expandShortOperands v call obs machine valid fp
  have len : args.prk.size = 32 := obs.2.1
  have next := shortCopyPrefix (w := .expand) (depth := 760) (by decide) rfl v dep ep call machine valid fp src
    c (by omega) (by decide) source dest called
  obtain ⟨_,_,_,_,_,_,_,_,_,extend⟩ := expandShortKeyOutput v dep ep call machine valid obs fp
  have prefixRun : PairedPrefix HkdfBody.table (frame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (37+shortMemcpySteps args.prk.size+1) GuardOp.live := next.paired
  rw [len,show 37+shortMemcpySteps 32+1=57 by decide] at prefixRun
  exact extend prefixRun

/-- The short-salt extract path includes the absent-salt case and every
byte/word/tail REP count up to 64 input bytes. -/
theorem extractShortKeyReturned {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (entry : e.after.RIP.toNat = extractOp.entry) (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (obs : extractOp.observed e.after args) (fp : Footprint v .hkdf)
    (fits : (Standard.saltKey (if args.salt.isEmpty then none else some args.salt)).size ≤ 64) :
    let key := Standard.saltKey (if args.salt.isEmpty then none else some args.salt)
    StackPush.Located HkdfBody.table (frame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (66+shortMemcpySteps key.size) GuardOp.live 0x20001497 520 := by
  obtain ⟨_,_,run⟩ := labeledExtract.1 initial args machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .extract args (by decide) v dep ep call machine valid fp run
  obtain ⟨called,_⟩ := extractMemcpyCalled v dep ep call entry machine valid fp fits
  obtain ⟨c,source,dest⟩ := extractShortOperands v dep ep call obs machine valid fp fits
  have next := shortCopyPrefix (w := .extract) (depth := 904) (by decide) rfl v dep ep call machine valid fp src
    c fits (by decide) source dest called
  obtain ⟨_,_,_,_,_,_,_,_,_,extend⟩ := extractShortKeyOutput v dep ep call machine valid fp fits
  let salt := Standard.saltKey (if args.salt.isEmpty then none else some args.salt)
  have prefixRun : PairedPrefix HkdfBody.table (frame .extract e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (41+shortMemcpySteps salt.size+1) GuardOp.live := next.paired
  rw [show 41+shortMemcpySteps salt.size+1 = 42+shortMemcpySteps salt.size by omega] at prefixRun
  have returned := extend prefixRun
  change StackPush.Located HkdfBody.table (frame .extract e) (returnBoundary initial) v.watch initial
    (runnerRAM v) e.after (66+shortMemcpySteps salt.size) GuardOp.live 0x20001497 520
  rw [show 66+shortMemcpySteps salt.size = 42+shortMemcpySteps salt.size+24 by omega]
  exact returned

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
