import P256.Proofs.Projective.Multiply.Machine.Lookup.Scan.Steps
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Projections
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.LookupWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open LinuxUser LinuxUserProofs InverseWalk P256.Spec.Program P256.Proofs.Projective.Multiply.Machine.Lookup.Scanning
open scoped InverseWalk
attribute [local instance] bodyBindings
set_option maxRecDepth 8192

private inductive RegisterSpan {text} (tbl : BodyTable text) : Nat → BitVec 64 → BitVec 64 → Prop where
  | moves {n pc next} : RegisterEffect.Sequence tbl n pc (fun _ => False) next (fun _ => False) →
      RegisterSpan tbl n pc next
  | digit {pc cmp set next} : RegisterEffect.Registered tbl pc cmp (.write (fun _ => False)) →
      RegisterEffect.Registered tbl cmp set (.write (fun _ => True)) →
      ScalarRow tbl set ⟨.plain,.stack,0⟩ .zero .none (atFlags (condHolds 4) (setccR8Effect set 4 7)) →
      next = set+4 → RegisterSpan tbl 3 pc next

private theorem span44ed : RegisterSpan table 3 0x1044ed 0x1044f7 := by
  apply RegisterSpan.digit (cmp := 0x1044ef) (set := 0x1044f3)
  · check_register_row
  · check_register_row
  · safe_setccR8_plain0_zero_none (atFlags (condHolds 4) (setccR8Effect 0x1044f3 4 7))
  · decide

private theorem span44fc : RegisterSpan table 6 0x1044fc 0x10450f := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span4514 : RegisterSpan table 4 0x104514 0x104522 := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span4527 : RegisterSpan table 4 0x104527 0x10453a := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span453f : RegisterSpan table 4 0x10453f 0x10454d := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span4550 : RegisterSpan table 3 0x104550 0x10455a := by
  apply RegisterSpan.digit (cmp := 0x104552) (set := 0x104556)
  · check_register_row
  · check_register_row
  · safe_setccR8_plain0_zero_none (atFlags (condHolds 4) (setccR8Effect 0x104556 4 7))
  · decide

private theorem span455f : RegisterSpan table 5 0x10455f 0x10456e := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span4573 : RegisterSpan table 4 0x104573 0x104589 := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span458e : RegisterSpan table 5 0x10458e 0x1045a7 := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span45ac : RegisterSpan table 3 0x1045ac 0x1045b7 := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span45ba : RegisterSpan table 3 0x1045ba 0x1045c4 := by
  apply RegisterSpan.digit (cmp := 0x1045bc) (set := 0x1045c0)
  · check_register_row
  · check_register_row
  · safe_setccR8_plain0_zero_none (atFlags (condHolds 4) (setccR8Effect 0x1045c0 4 7))
  · decide

private theorem span45c9 : RegisterSpan table 5 0x1045c9 0x1045db := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span45e0 : RegisterSpan table 4 0x1045e0 0x1045f6 := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span45fb : RegisterSpan table 4 0x1045fb 0x10460f := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span4614 : RegisterSpan table 3 0x104614 0x10461f := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span4622 : RegisterSpan table 3 0x104622 0x10462c := by
  apply RegisterSpan.digit (cmp := 0x104624) (set := 0x104628)
  · check_register_row
  · check_register_row
  · safe_setccR8_plain0_zero_none (atFlags (condHolds 4) (setccR8Effect 0x104628 4 7))
  · decide

private theorem span4631 : RegisterSpan table 5 0x104631 0x104643 := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span4648 : RegisterSpan table 4 0x104648 0x10465e := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span4663 : RegisterSpan table 4 0x104663 0x104677 := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span467c : RegisterSpan table 3 0x10467c 0x104687 := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span468a : RegisterSpan table 3 0x10468a 0x104694 := by
  apply RegisterSpan.digit (cmp := 0x10468c) (set := 0x104690)
  · check_register_row
  · check_register_row
  · safe_setccR8_plain0_zero_none (atFlags (condHolds 4) (setccR8Effect 0x104690 4 7))
  · decide

private theorem span4699 : RegisterSpan table 5 0x104699 0x1046ab := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span46b0 : RegisterSpan table 4 0x1046b0 0x1046c6 := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span46cb : RegisterSpan table 4 0x1046cb 0x1046df := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span46e4 : RegisterSpan table 3 0x1046e4 0x1046ef := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span46f2 : RegisterSpan table 3 0x1046f2 0x1046fc := by
  apply RegisterSpan.digit (cmp := 0x1046f4) (set := 0x1046f8)
  · check_register_row
  · check_register_row
  · safe_setccR8_plain0_zero_none (atFlags (condHolds 4) (setccR8Effect 0x1046f8 4 7))
  · decide

private theorem span4701 : RegisterSpan table 5 0x104701 0x104713 := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span4718 : RegisterSpan table 4 0x104718 0x10472e := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span4733 : RegisterSpan table 4 0x104733 0x104747 := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span474c : RegisterSpan table 3 0x10474c 0x104757 := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span475a : RegisterSpan table 3 0x10475a 0x104764 := by
  apply RegisterSpan.digit (cmp := 0x10475c) (set := 0x104760)
  · check_register_row
  · check_register_row
  · safe_setccR8_plain0_zero_none (atFlags (condHolds 4) (setccR8Effect 0x104760 4 7))
  · decide

private theorem span4769 : RegisterSpan table 5 0x104769 0x10477b := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span4780 : RegisterSpan table 4 0x104780 0x104796 := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span479b : RegisterSpan table 4 0x10479b 0x1047af := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span47b4 : RegisterSpan table 3 0x1047b4 0x1047bf := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span47c2 : RegisterSpan table 3 0x1047c2 0x1047cc := by
  apply RegisterSpan.digit (cmp := 0x1047c4) (set := 0x1047c8)
  · check_register_row
  · check_register_row
  · safe_setccR8_plain0_zero_none (atFlags (condHolds 4) (setccR8Effect 0x1047c8 4 7))
  · decide

private theorem span47d1 : RegisterSpan table 5 0x1047d1 0x1047e3 := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span47e8 : RegisterSpan table 4 0x1047e8 0x1047fe := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span4803 : RegisterSpan table 5 0x104803 0x10481a := by
  apply RegisterSpan.moves
  apply RegisterEffect.Sequence.cons (target := 0x10480a) (action := .write (fun _ => False)) (by check_register_row) (fun _ hf => hf)
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem span481f : RegisterSpan table 3 0x10481f 0x10482a := by
  apply RegisterSpan.moves
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem registerSpan {off count stop} (mem : (off,count,stop) ∈ registerSpans) :
    RegisterSpan table count (Extracted.textAddress+BitVec.ofNat 64 off) (Extracted.textAddress+BitVec.ofNat 64 stop) := by
  simp only [registerSpans,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact span44ed
  · exact span44fc
  · exact span4514
  · exact span4527
  · exact span453f
  · exact span4550
  · exact span455f
  · exact span4573
  · exact span458e
  · exact span45ac
  · exact span45ba
  · exact span45c9
  · exact span45e0
  · exact span45fb
  · exact span4614
  · exact span4622
  · exact span4631
  · exact span4648
  · exact span4663
  · exact span467c
  · exact span468a
  · exact span4699
  · exact span46b0
  · exact span46cb
  · exact span46e4
  · exact span46f2
  · exact span4701
  · exact span4718
  · exact span4733
  · exact span474c
  · exact span475a
  · exact span4769
  · exact span4780
  · exact span479b
  · exact span47b4
  · exact span47c2
  · exact span47d1
  · exact span47e8
  · exact span4803
  · exact span481f

theorem registers {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick off count stop} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (site : (off,count,stop) ∈ registerSpans)
    (base : P256At image v tick (Extracted.textAddress+BitVec.ofNat 64 off) (fun _ => False)) :
    P256At image v (tick+count) (Extracted.textAddress+BitVec.ofNat 64 stop) (fun _ => False) := by
  let key := p256Key image
  have code := forWrapper (key := key) image (fun tbl => RegisterSpan tbl count _ _) (registerSpan site)
  cases code with
  | moves moves => exact RegisterEffect.Sequence.run key v rc ep call machine valid fp src moves base
  | @digit _ cmp set _ xor compare flag dst =>
    have p1 : P256At image v (tick+1) cmp (fun _ => False) :=
      base.step key v rc ep call machine valid fp src xor (fun _ hf => hf)
    have p2 : P256At image v (tick+2) set Flags.zero.live :=
      p1.step key v rc ep call machine valid fp src compare (fun _ _ => trivial)
    apply p2.advance src
    intro r p k here i
    obtain ⟨t,q,u,own,ready,held⟩ := ScalarRow.run image v rc ep call machine valid fp src here
      flag (p2.rip here) (p2.paired.2 here) (Window.preparePlain v) i
    exact ⟨t,q,u,own,ready,held.rip.trans dst.symm⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.LookupWalk
