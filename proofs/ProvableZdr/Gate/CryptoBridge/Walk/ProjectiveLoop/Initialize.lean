import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.InitialExit
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.LookupCall
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.PointAdd
import P256.Proofs.Projective.Multiply.Machine.Loop.Initial.Correct

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open P256.Proofs P256.Proofs.Projective.Multiply.Machine
attribute [local instance] bodyBindings

private theorem addArguments : RegisterEffect.Sequence table 2 0x1032e4 (fun _ => False) 0x1032ea (fun _ => False) := by
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

private theorem copyArguments : RegisterEffect.Sequence table 4 0x1032ef (fun _ => False) 0x1032ff (fun _ => False) := by
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

/-- The first signed digit initializes the accumulator before the 64 repeated rounds. -/
theorem initializeAccumulator {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : Advances (returnBoundary initial) tick initial s) (pre : Loop.Pre s (returnBoundary initial))
    (inside : ∀ a, (Stack.region s 1400).Contains a → p256Owned w e a)
    (covered : v.Covers (registerRegion s .rsi 768)) (digits : v.Covers (registerRegion s .rcx 65))
    (base : P256At image v tick 0x103250 (fun _ => False))
    (lookup : LookupRows) (multiply : Sec1.FieldMultiplyRows) {points : Fin 8 → Projective}
    (input : Lookup.TableAt s (s.regValue .rsi) points) :
    ∃ size t, Advances (returnBoundary initial) size s t ∧ Loop.Round.LoopState s t points 0 ∧
      P256At image v (tick+size) 0x103340 (fun _ => False) := by
  let track := fun n pc => P256At image v (tick+n) pc (fun _ => False)
  let key := p256Key image
  have p58 := initialLookupEntry image v rc ep call machine valid fp cursor entry pre inside digits base
  have selected := Loop.Initial.initialize_lookup_result_tracked (fun n => track n 0x1032e4) pre input (by
    intro u run frame child retEq di si tableU digitU
    obtain ⟨k,t,steps,result,value,atRet⟩ := lookupCall image v rc ep call machine valid fp cursor pre inside
      covered (entry.trans run) p58 frame child retEq di si lookup tableU digitU
    exact ⟨k,t,steps,result,value,by simpa only [track,Nat.add_assoc] using atRet⟩)
  have added := Loop.Initial.initialize_first_add_tracked track pre selected (by
    intro n u a left right path atU args frame ip di si lhs rhs
    have atCall := RegisterEffect.Sequence.run key v rc ep call machine valid fp cursor
      (forWrapper image (fun tbl => RegisterEffect.Sequence tbl 2 0x1032e4 (fun _ => False) 0x1032ea (fun _ => False))
        addArguments) atU
    obtain ⟨k,t,steps,result,value⟩ := pointAdd image v rc ep call machine valid fp cursor entry (by omega)
      ((entry.trans path).trans args) pre frame inside multiply Loop.initialAdd (.inl rfl) atCall ip di si lhs rhs
    rw [show Loop.initialAdd.returnRip = 0x1032ef from by decide] at value
    exact ⟨k,t,steps,result,by simpa only [track,Nat.add_assoc] using value⟩)
  have copied := Loop.Initial.initialize_output_tracked track pre added (by
    intro n u a path atU args ip ready si di
    have atCopy := RegisterEffect.Sequence.run key v rc ep call machine valid fp cursor
      (forWrapper image (fun tbl => RegisterEffect.Sequence tbl 4 0x1032ef (fun _ => False) 0x1032ff (fun _ => False))
        copyArguments) atU
    have after := copyPoint image v rc ep call machine valid fp cursor ((entry.trans path).trans args) pre
      (off := 0x32ff) (by decide) ip atCopy ready
      (by rw [si]; exact stackWatched v rc ep call fp cursor pre.stack inside (by decide) (by decide))
      (by intro j hj; rw [di]; exact inside _ (stack_contains pre.toCalleePre (by decide) (by decide) ⟨j,hj,rfl⟩))
    rw [show Extracted.textAddress + BitVec.ofNat 64 0x32ff + 3 = 0x103302 from by decide] at after
    simpa only [track,Nat.add_assoc] using after)
  obtain ⟨n,t,run,arrived,st⟩ := Loop.Initial.initialize_loop_tracked track pre copied (by
    intro n u a path atU frame branch after ip
    have final := initialExit image v rc ep call machine valid fp cursor entry pre inside (by omega)
      (entry.trans path) atU frame branch after ip
    simpa only [track,Nat.add_assoc,Nat.reduceAdd] using final)
  exact ⟨n,t,run,st,arrived⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
