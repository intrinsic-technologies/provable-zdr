import ProvableZdr.Gate.Proof.Crypto.Hkdf.ShortCalled

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CryptoBridge
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev noFlags : StatusFlag → Prop := fun _ => False
private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- MOV, MOV, NEG, AND and CMP compute the length of memcpy's alignment prefix. -/
theorem copyHeadSetup : RegisterEffect.Sequence HkdfBody.table 5 0x2000dd60 GuardOp.live 0x2000dd70 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000dd63) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000dd66) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .write noFlags) (target := 0x2000dd69) (after := noFlags)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .write noFlags) (target := 0x2000dd6d) (after := noFlags)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial) .stop

/-- The word REP consumes no flags after the shift. The tail AND establishes
the five defined flags used at the key helper's output-copy entry. -/
theorem copyWordSetup : RegisterEffect.Sequence HkdfBody.table 3 0x2000dd79 GuardOp.live 0x2000dd83 noFlags := by
  apply RegisterEffect.Sequence.cons (action := .write noFlags) (target := 0x2000dd7c) (after := noFlags)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000dd7f) (after := noFlags)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .write noFlags) (by check_register_row) (fun _ h => h) .stop

theorem copyTailSetup : RegisterEffect.Sequence HkdfBody.table 2 0x2000dd86 noFlags 0x2000dd8c GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .write GuardOp.live) (target := 0x2000dd89) (after := GuardOp.live)
    _ (fun _ h => h)
  · exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop
  · apply RegisterEffect.register rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ (fun _ => rfl) rfl
    intro r
    refine ⟨_,rfl,?_⟩
    intro f hf
    cases f <;> first | rfl | exact (hf rfl).elim

/-- Pair the measured unsigned CMOVB, which consumes the carry flag left by CMP. -/
theorem cmovBelowAt {pc dst srcReg w h e ret state initial f g n m tick} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm)
    (v : EntryView e.after initial) (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (first : RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick pc GuardOp.live)
    (cmov : GuardOp.Registered (keyBodyTable w key) pc (.cmov64 2 dst srcReg)) :
    RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+1) (pc+4) GuardOp.live := by
  apply RegisterEffect.AtPC.advance src first
  intro r p k here i
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨t,q,u,owned,ready,held⟩ := GuardOp.reachedEffect key v dep ep call machine valid fp src here cmov
    (cur.fullCPU.rip.symm.trans (first.rip here)) (first.paired.2 here) i
  exact ⟨t,q,u,owned,ready,held.rip⟩

/-- Apply the whole memcpy prologue to the actual reached entry. The CMOVB
uses the CF established by CMP on those same three machines. -/
theorem copyHeadPrefix {w h e ret state initial f g n m tick} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (image : (operation w).2.image = .hkdf)
    (v : EntryView e.after initial) (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick 0x2000dd60 GuardOp.live) :
    RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+7) 0x2000dd77 GuardOp.live := by
  have reg : RegisterEffect.Sequence (keyBodyTable w key) 5 0x2000dd60 GuardOp.live 0x2000dd70 GuardOp.live := by
    cases w <;> first | exact copyHeadSetup | contradiction
  have cmov : GuardOp.Registered (keyBodyTable w key) 0x2000dd70 (.cmov64 2 8 2) := by
    cases w <;> first | exact GuardOp.register rfl (by unfold GuardOp.CheckedOperands; decide) rfl rfl | contradiction
  have last : RegisterEffect.Registered (keyBodyTable w key) 0x2000dd74 0x2000dd77 .keep := by
    cases w <;> first | check_register_row | contradiction
  have first := reg.run key v dep ep call machine valid fp src base
  apply RegisterEffect.AtPC.step key v dep ep call machine valid fp src (action := .keep) (before := GuardOp.live) _ last (fun _ h => h)
  exact cmovBelowAt key v dep ep call machine valid fp src first cmov

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
