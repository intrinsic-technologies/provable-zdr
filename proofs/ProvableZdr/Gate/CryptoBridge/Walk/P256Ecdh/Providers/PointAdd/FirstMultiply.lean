import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.InputCopy

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Projective.Add
attribute [local instance] bodyBindings

private theorem xSetup : RegisterEffect.Sequence table 3 0x10524d (fun _ => False) 0x10525c (fun _ => False) := by
  apply RegisterEffect.Sequence.cons (target := 0x105252) (after := fun _ => False)
    (action := .keep) (by check_register_row) (fun _ hf => hf)
  apply RegisterEffect.Sequence.cons (target := 0x105257) (after := fun _ => False)
    (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .cons (action := .keep) (by check_register_row) (fun _ hf => hf) .stop

/-- On reaching the first multiply, both X coordinates have been copied
to the point-add stack and the three field-call arguments are in place. -/
theorem pointAddFirstMultiplySite {w : Wrapper} (image : (operation w).2.image = .p256)
    {args : (operation w).1} {h e ret outer initial f g n m tick s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before outer)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) tick initial s)
    (pre : CalleePre s (returnBoundary initial) 0x1051f0 96 96 920)
    (start : P256At image v tick 0x1051f0 (fun _ => False))
    (containsStack : ∀ a, (Stack.region s 920).Contains a →
      w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat a)
    (left : v.Covers (registerRegion s .rdi 96)) (right : v.Covers (registerRegion s .rsi 96)) :
    P256At image v (tick+28) 0x10525c (fun _ => False) := by
  obtain ⟨a,nine,entry,p9⟩ := pointAddEntry image v rc ep call machine valid fp cursor path pre start containsStack
  have origins : CopyOrigins image v s (tick+9) 7 6 := by
    constructor
    intro r p k here
    have eq : r = a := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans nine)))
    subst r
    exact ⟨entry.rsp,entry.agrees.read (n := 64) (r := 7) (by simp [saveFrame]),
      entry.agrees.read (n := 64) (r := 6) (by simp [saveFrame])⟩
  obtain ⟨copies,_⟩ := coordinateCopy image v rc ep call machine valid fp cursor path pre containsStack
    left right xCoordinateCopy (by omega) p9 origins
  have setup := forWrapper (key := p256Key image) image (fun body =>
    RegisterEffect.Sequence body 3 0x10524d (fun _ => False) 0x10525c (fun _ => False)) xSetup
  have finish := RegisterEffect.Sequence.run (p256Key image) v rc ep call machine valid fp cursor setup copies
  simpa only [Nat.add_assoc] using finish

end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
