import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Initial
import P256.Proofs.Projective.Multiply.Machine.Loop.Initial.LookupResult

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open P256.Proofs P256.Proofs.Projective.Multiply P256.Proofs.Projective.Multiply.Machine
attribute [local instance] bodyBindings

abbrev LookupRows : Prop := ∀ (points : Fin 8 → Projective) (digit : BitVec 8),
  NestedRows 0x1044a0 96 496 (fun s => [registerRegion s .rsi 768])
    (fun s b => CalleePre s b 0x1044a0 768 96 496 ∧ Lookup.TableAt s (s.regValue .rsi) points ∧
      (s.regValue .rdx).setWidth 8 = digit)
    (fun s t => ProjectiveAt t (s.regValue .rdi) (ProjectiveLookup.signedLookup points digit))

/-- Apply the signed eight-point lookup to the digit in EDX. Both loop call sites
place the selected point 240 bytes below the loop's entry stack pointer. -/
theorem lookupCall {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s c pc} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (pre : Loop.Pre s (returnBoundary initial)) (inside : ∀ a, (Stack.region s 1400).Contains a → p256Owned w e a)
    (covered : v.Covers (registerRegion s .rsi 768))
    (path : Advances (returnBoundary initial) tick initial c) (base : P256At image v tick 0x1044a0 (fun _ => False))
    (frame : ScalarFrame.FrameState s c 96 1400 384) (child : CalleePre c (returnBoundary initial) 0x1044a0 768 96 496)
    (retPC : (returnBoundary c).rip = pc) (dst : c.regValue .rdi = stackPtr s-240) (src : c.regValue .rsi = s.regValue .rsi)
    (provider : LookupRows) {points : Fin 8 → Projective} {digit : BitVec 8}
    (pointsAt : Lookup.TableAt c (c.regValue .rsi) points) (digitAt : (c.regValue .rdx).setWidth 8 = digit) :
    ∃ k t, Advances (returnBoundary initial) k c t ∧ CalleeResult c t (returnBoundary initial) 96 496 ∧
      ProjectiveAt t (c.regValue .rdi) (ProjectiveLookup.signedLookup points digit) ∧
      P256At image v (tick+k) pc (fun _ => False) := by
  obtain ⟨k,t,run,result,value,returned⟩ := provider points digit w image args v rc ep call machine valid fp cursor
    path base ⟨child,pointsAt,digitAt⟩ (by simpa only [List.mem_singleton,registerRegion,src,forall_eq] using covered)
    (fun a hit => inside a (by
      rcases hit with out | stk
      · exact nestedRegisterRegion pre.stack dst (by decide) (by decide) out
      · exact nestedSubframe pre.stack frame.rsp (by decide) stk))
  exact ⟨k,t,run,result,value,retPC ▸ returned⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
