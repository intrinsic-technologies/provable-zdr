import ProvableZdr.Gate.Proof.Crypto.Hkdf.LongCompression
import ProvableZdr.Gate.Proof.Crypto.Hkdf.InnerPadPrefix
import ProvableZdr.Gate.CryptoBridge.Walk.ReturnPrefix

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Spec Spec.Gate
attribute [local instance] bodyBindings

abbrev callFrame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- The invocation facts already supplied by the certificate's caller. -/
structure CallFacts (w : Wrapper) (args : (operation w).1) {e : Edge} {initial : RamState} (v : EntryView e.after initial)
    (h : List Edge) (ret : Nat) (state : Cursor) : Prop where
  reached : Reached installed h e.before
  endpoint : Endpoint installed h e.before state
  call : CryptoCall (operation w).2.image e ret
  entry : e.after.RIP.toNat = (operation w).2.entry
  layout : (operation w).2.callerLayout e
  observed : (operation w).2.observed e.after args
  machine : MachineReady initial
  valid : (operation w).2.valid initial args
  footprint : Footprint v (operation w).2.image

/-- Physical steps in the half-open interval from the first tick to the last.
Peer events do not consume a raw tick. -/
def RowsBetween (w : Wrapper) {e : Edge} {initial : RamState} (v : EntryView e.after initial) (first last : Nat) : Prop :=
  ∀ {j r p k}, first ≤ j → j < last →
    KeyReach HkdfBody.table (callFrame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after j r p k →
    ∀ i, ∃ t q u, KeyOwned HkdfBody.table (returnBoundary initial) v.watch (callFrame w e) r p k i t q u

private theorem joinRows {w : Wrapper} {e : Edge} {initial : RamState} {first last live} (v : EntryView e.after initial)
    (base : PairedPrefix HkdfBody.table (callFrame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after first live) (part : RowsBetween w v first last) :
    ∀ {j r p k}, KeyReach HkdfBody.table (callFrame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after j r p k → j < last → ∀ i, ∃ t q u, KeyOwned HkdfBody.table (returnBoundary initial) v.watch
        (callFrame w e) r p k i t q u := by
  intro j r p k here lt i
  by_cases earlier : j < first
  · exact base.1 here earlier i
  · exact part (by omega) lt here i

/-- The digest and the paired prefix are witnessed by the same normalization
run. The output copy can consume this witness directly. -/
def LongSaltDigestPrefix : Prop :=
  ∀ (args : ExtractArgs) {h} {e : Edge} {ret state initial} (v : EntryView e.after initial),
    CallFacts .extract args v h ret state →
    let key := Standard.saltKey (if args.salt.isEmpty then none else some args.salt)
    64 < key.size → ∀ {helper}, Advances (returnBoundary initial) 22 initial helper →
    ∃ out tick, Advances (returnBoundary initial) tick initial out ∧ Key.Ready helper (returnBoundary initial) key out ∧
      PairedPrefix HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial
        (runnerRAM v) e.after tick GuardOp.live

/-- Once the long SHA interval is supplied, the common output copy, restores,
RET and first pad are checked through the same exit as for short salts. -/
theorem extractLongInnerPaddedOfPrefix (longRows : LongSaltDigestPrefix) {args h} {e : Edge} {ret state initial}
    (v : EntryView e.after initial) (facts : CallFacts .extract args v h ret state)
    (long : 64 < (Standard.saltKey (if args.salt.isEmpty then none else some args.salt)).size) :
    ∃ tick, RegisterEffect.AtPC HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick 0x200014be GuardOp.live := by
  obtain ⟨_,helper,running,_,prior,_,_,_,invoke,ctx,sp,dst,back⟩ :=
    extractKeyInvocationRunning v facts.call facts.machine facts.valid
  have invoked : Advances (returnBoundary initial) 22 initial helper := prior.trans invoke
  obtain ⟨out,_,elapsed,ready,paired⟩ := longRows args v facts long invoked
  obtain ⟨_,_,_,_,_,_,_,finish⟩ := extractKeyOutputAt v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint ctx ready elapsed sp dst back
  have returned := finish paired
  obtain ⟨u,exit,_,post,stored⟩ := keyReturnTrace ctx ready
  obtain ⟨_,pre⟩ := facts.valid
  obtain ⟨t,entered,_,_,_,pad,_⟩ := Common.ExtractCaller.Normalize.to_pad_after_return (v := .v1014a0) pre.stack
    (pre.stackSeparation.2 _ (by simp)).2 running ctx post stored Common.ExtractCaller.KeyContext.standardLayout sp dst back rfl rfl (by
      intro u current ip
      obtain ⟨t,run,ready,_,_,pc,counter,frame,mem⟩ := Common.ExtractCaller.PadEntry.standard
        (Common.Machine.supportedMachine_readyToStep current.machine) current.machine current.loaded ctx.outerBoundary ip
      exact ⟨t,run,ready,pc,counter,frame,mem⟩)
  exact ⟨_,extractPadAfterKey v facts.reached facts.endpoint facts.call facts.machine facts.valid facts.footprint
    returned ⟨t,(elapsed.trans exit).trans entered,pad⟩⟩

/-- The remaining HMAC rows start at the measured inner-hash setup, after all
64 bytes of the inner pad. Fuel is the first return of the selected raw run. -/
def HmacReturnRows (w : Wrapper) (pc : BitVec 64) : Prop :=
  ∀ (args : (operation w).1) {h} {e : Edge} {ret state initial} (v : EntryView e.after initial),
    CallFacts w args v h ret state → ∀ {tick fuel final},
    RegisterEffect.AtPC HkdfBody.table (callFrame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick pc GuardOp.live → UniqueExecution initial fuel final → RowsBetween w v tick fuel

structure HkdfRemainingRows : Prop where
  longSalt : LongSaltDigestPrefix
  extractHmac : HmacReturnRows .extract 0x200014be
  expandHmac : HmacReturnRows .expand 0x2000129a

/-- Assemble the wrappers through their first return from the three remaining
intervals. Boundary readiness follows from the selected raw run's first RET. -/
theorem ofHmacRows (remaining : HkdfRemainingRows) (w : Wrapper) (image : (operation w).2.image = .hkdf) :
    KeyRowsFor w HkdfBody.table := by
  cases w <;> try contradiction
  case extract =>
    apply KeyRowsFor.ofReturnPrefix (w := .extract) (by decide)
    intro args h e ret state initial v dep ep call entry layout obs machine valid fp
    have facts : CallFacts .extract args v h ret state := ⟨dep,ep,call,entry,layout,obs,machine,valid,fp⟩
    obtain ⟨fuel,final,run⟩ := labeledExtract.1 initial args machine valid
    obtain ⟨_,_,src⟩ := keyCursorAtCall .extract args (by decide) v dep ep call machine valid fp run
    have padded : ∃ tick, RegisterEffect.AtPC HkdfBody.table (callFrame .extract e) (returnBoundary initial)
        v.watch initial (runnerRAM v) e.after tick 0x200014be GuardOp.live := by
      by_cases fits : (Standard.saltKey (if args.salt.isEmpty then none else some args.salt)).size ≤ 64
      · exact ⟨_,extractShortInnerPadded v dep ep call entry machine valid obs fp fits⟩
      · exact extractLongInnerPaddedOfPrefix remaining.longSalt v facts (by omega)
    obtain ⟨_,base⟩ := padded
    exact ⟨fuel,final,GuardOp.live,run,joinRows v base.paired (remaining.extractHmac args v facts base run),
      fun here => (Nat.lt_irrefl fuel (here.beforeReturn src)).elim⟩
  case expand =>
    apply KeyRowsFor.ofReturnPrefix (w := .expand) (by decide)
    intro args h e ret state initial v dep ep call entry layout obs machine valid fp
    have facts : CallFacts .expand args v h ret state := ⟨dep,ep,call,entry,layout,obs,machine,valid,fp⟩
    obtain ⟨fuel,final,run⟩ := labeledExpand.1 initial args machine valid
    obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v dep ep call machine valid fp run
    have base := expandInnerPadded v dep ep call entry machine valid obs fp
    exact ⟨fuel,final,GuardOp.live,run,joinRows v base.paired (remaining.expandHmac args v facts base run),
      fun here => (Nat.lt_irrefl fuel (here.beforeReturn src)).elim⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
