import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeyCallSteps
import ProvableZdr.Gate.CryptoBridge.Walk.PushSequence

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open CryptoBridge Spec Spec.Gate
attribute [local instance] bodyBindings

def keySaveSites : List StackPush.Site :=
  [⟨0x20016320,0x20016322,.reg 15⟩, ⟨0x20016322,0x20016324,.reg 14⟩,
   ⟨0x20016324,0x20016326,.reg 13⟩, ⟨0x20016326,0x20016328,.reg 12⟩, ⟨0x20016328,0x20016329,.reg 3⟩]

theorem keySaveSequence : StackPush.Sequence HkdfBody.table keySaveSites 0x20016320 0x20016329 := by
  repeat' apply StackPush.Sequence.cons (StackPush.register rfl rfl rfl)
  exact .stop

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

theorem extractKeyStart {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (entry : e.after.RIP.toNat = extractOp.entry) (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (fp : Footprint v .hkdf) :
    StackPush.Located HkdfBody.table (frame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after 22 GuardOp.live 0x20016320 528 := by
  obtain ⟨_,s,start,_,_,_,invoked,ctx,sp,_,_⟩ := extractKeyInvocation v call machine valid
  refine ⟨extractKeyCallPrefix v dep ep call entry machine valid fp, ?_⟩
  intro r p k here
  cases Option.some.inj (here.rawAdvances.1.symm.trans (start.trans invoked))
  exact ⟨ctx.rip,sp⟩

theorem expandKeyStart {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (entry : e.after.RIP.toNat = expandOp.entry) (machine : MachineReady initial) (valid : expandOp.valid initial args)
    (obs : expandOp.observed e.after args) (fp : Footprint v .hkdf) :
    StackPush.Located HkdfBody.table (frame .expand e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after 18 GuardOp.live 0x20016320 384 := by
  obtain ⟨_,s,start,_,_,_,invoked,ctx,sp,_,_⟩ := expandKeyInvocation v call obs machine valid
  refine ⟨expandKeyCallPrefix v dep ep call entry machine valid obs fp, ?_⟩
  intro r p k here
  cases Option.some.inj (here.rawAdvances.1.symm.trans (start.trans invoked))
  exact ⟨ctx.rip,sp⟩

private theorem extractSavePages {initial args} (valid : extractOp.valid initial args) :
    (Stack.region initial Wrapper.extract.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables := by
  obtain ⟨_,pre⟩ := valid
  exact fun a ha page => (pre.stackSeparation.2 _ (by simp <;> rfl)).2 a ha (.inr page)

/-- The complete extract physical prefix through the five internal pushes. -/
theorem extractKeySaved {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (entry : e.after.RIP.toNat = extractOp.entry) (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (fp : Footprint v .hkdf) :
    StackPush.Located HkdfBody.table (frame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after 27 GuardOp.live 0x20016329 568 := by
  obtain ⟨_,_,run⟩ := labeledExtract.1 initial args machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .extract args (by decide) v dep ep call machine valid fp run
  apply StackPush.Sequence.run (w := .extract) (by decide) v dep ep call machine valid fp src keySaveSequence
    (tick := 22) (depth := 528) (extractKeyStart v dep ep call entry machine valid fp) _ (by decide) (by decide)
  exact extractSavePages valid

private theorem expandSavePages {initial args} (valid : expandOp.valid initial args) :
    (Stack.region initial Wrapper.expand.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables := by
  obtain ⟨_,pre⟩ := valid
  exact fun a ha page => (pre.stackSeparation.2 _ (by simp <;> rfl)).2 a ha (.inr page)

/-- The complete expand physical prefix through the five internal pushes. -/
theorem expandKeySaved {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (entry : e.after.RIP.toNat = expandOp.entry) (machine : MachineReady initial) (valid : expandOp.valid initial args)
    (obs : expandOp.observed e.after args) (fp : Footprint v .hkdf) :
    StackPush.Located HkdfBody.table (frame .expand e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after 23 GuardOp.live 0x20016329 424 := by
  obtain ⟨_,_,run⟩ := labeledExpand.1 initial args machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v dep ep call machine valid fp run
  apply StackPush.Sequence.run (w := .expand) (by decide) v dep ep call machine valid fp src keySaveSequence
    (tick := 18) (depth := 384) (expandKeyStart v dep ep call entry machine valid obs fp) _ (by decide) (by decide)
  exact expandSavePages valid

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
