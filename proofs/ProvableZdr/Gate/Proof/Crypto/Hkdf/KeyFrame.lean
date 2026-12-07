import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeySaves
import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeyClear
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

theorem allocateKeyLocal : RegisterEffect.Sequence HkdfBody.table 2 0x20016329 GuardOp.live 0x20016333 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (target := 0x20016330) (after := GuardOp.live) (action := .write (fun _ => True))
    (by check_register_row) (fun _ _ => trivial)
  apply RegisterEffect.Sequence.cons (target := 0x20016333) (after := GuardOp.live) (action := .keep)
    (by check_register_row) (fun _ h => h)
  exact .stop

/-- The extract wrapper has executed every physical step through the nested key-length branch. -/
theorem extractKeyTestPrefix {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (entry : e.after.RIP.toNat = extractOp.entry) (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (fp : Footprint v .hkdf) :
    PairedPrefix HkdfBody.table (frame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after 39 GuardOp.live := by
  obtain ⟨_,_,run⟩ := labeledExtract.1 initial args machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .extract args (by decide) v dep ep call machine valid fp run
  have saved := extractKeySaved v dep ep call entry machine valid fp
  have locals := RegisterEffect.Sequence.run (w := .extract) (tick := 27) (by decide) v dep ep call machine valid fp
    src allocateKeyLocal ⟨saved.paired,fun here => (saved.position here).1⟩
  obtain ⟨_,helper,prior,_,_,_,called,ctx,sp,_,_⟩ := extractKeyInvocation v call machine valid
  obtain ⟨z,u,m,save,clear,marked,cmp,one,branch⟩ := keyClearTrace ctx
  obtain ⟨_,pre⟩ := valid
  exact keyClearPrefix (w := .extract) (by decide) rfl v dep ep call machine ⟨_,pre⟩ fp src locals.paired
    ((prior.trans called).trans save) clear (marked.mono (fun _ hit => .inr (.inl
      (stackInside v call pre.stack (depth := 528) (by decide) sp hit)))) cmp one branch

/-- The expand wrapper has executed every physical step through the nested key-length branch. -/
theorem expandKeyTestPrefix {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (entry : e.after.RIP.toNat = expandOp.entry) (machine : MachineReady initial) (valid : expandOp.valid initial args)
    (obs : expandOp.observed e.after args) (fp : Footprint v .hkdf) :
    PairedPrefix HkdfBody.table (frame .expand e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after 35 GuardOp.live := by
  obtain ⟨_,_,run⟩ := labeledExpand.1 initial args machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v dep ep call machine valid fp run
  have saved := expandKeySaved v dep ep call entry machine valid obs fp
  have locals := RegisterEffect.Sequence.run (w := .expand) (tick := 23) (by decide) v dep ep call machine valid fp
    src allocateKeyLocal ⟨saved.paired,fun here => (saved.position here).1⟩
  obtain ⟨_,helper,prior,_,_,_,called,ctx,sp,_,_⟩ := expandKeyInvocation v call obs machine valid
  obtain ⟨z,u,m,save,clear,marked,cmp,one,branch⟩ := keyClearTrace ctx
  obtain ⟨_,pre⟩ := valid
  exact keyClearPrefix (w := .expand) (by decide) rfl v dep ep call machine ⟨_,pre⟩ fp src locals.paired
    ((prior.trans called).trans save) clear (marked.mono (fun _ hit => .inr (.inl
      (stackInside v call pre.stack (depth := 384) (by decide) sp hit)))) cmp one branch

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
