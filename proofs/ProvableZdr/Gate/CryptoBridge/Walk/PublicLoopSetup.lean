import ProvableZdr.Gate.CryptoBridge.Walk.PublicTableCalls
import ProvableZdr.Gate.CryptoBridge.Walk.PublicTableCopy
import ProvableZdr.Gate.CryptoBridge.Walk.PublicPointLoopCall
import P256.Proofs.Projective.Multiply.Machine.Basepoint.Finish

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Projective.Multiply.Machine.Basepoint
attribute [local instance] bodyBindings

private theorem finishRegisters (block : FinishRegisterBlock) :
    RegisterEffect.Sequence table block.span.2.2 block.span.1 (fun _ => False) block.span.2.1 (fun _ => False) := by
  cases block <;>
    repeat' first
      | exact RegisterEffect.Sequence.stop
      | apply RegisterEffect.Sequence.cons (action := .keep) (after := fun _ => False)
          (by check_register_row) (fun _ h => h)

private theorem noFlags {w : Wrapper} {image : (operation w).2.image = .p256} {e : Edge} {r}
    {v : EntryView e.after r} {tick pc live} (row : P256At image v tick pc live) :
    P256At image v tick pc (fun _ => False) := by
  refine ⟨⟨row.paired.1,?_⟩,row.rip⟩
  intro r p k here
  have ready := row.paired.2 here
  exact ⟨ready.ram,ready.shadow,ready.kernel,fun _ h => h.elim,fun _ h => h.elim⟩

theorem publicFinishTracking {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m start s d}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (outer : Advances (returnBoundary initial) start initial s) (input : v.Covers (registerRegion s .rsi 32))
    (inside : ∀ a, (Stack.region s 3352).Contains a → p256Owned w e a) :
    FinishTracking s (returnBoundary initial) d (PublicTableState image v start) where
  registers := by
    intro block tick t u current pc run next
    obtain ⟨past,path,row⟩ := current
    rw [pc] at row
    refine ⟨by omega,path.trans run,?_⟩
    rw [next]
    exact RegisterEffect.Sequence.run (p256Key image) v rc ep call machine valid fp src
      (forWrapper image (fun b => RegisterEffect.Sequence b block.span.2.2 block.span.1
        (fun _ => False) block.span.2.1 (fun _ => False)) (finishRegisters block)) row
  radix := by
    intro tick t current pre frame pc si di scalar
    obtain ⟨past,path,row⟩ := current
    rw [pc] at row
    obtain ⟨n,u,run,returned,post⟩ := publicRadixCall image v rc ep call machine valid fp src outer past path
      pre frame inside row pc si di scalar input
    exact ⟨n,u,run,⟨by omega,path.trans run,by simpa only [post.2.1] using returned⟩,post⟩
  copy := by
    intro tick t current pre frame pc si di count
    obtain ⟨past,path,row⟩ := current
    rw [pc] at row
    obtain ⟨n,u,run,returned,post⟩ := publicTableCopy image v rc ep call machine valid fp src path row
      pre frame pc si di count inside
    exact ⟨n,u,run,⟨by omega,path.trans run,by simpa only [post.2.1] using noFlags returned⟩,post⟩

/-- Reach the multiplication loop with the scalar digits and table of eight
points produced by the same physical execution. -/
theorem publicLoopSetup {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m start s d}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (outer : Advances (returnBoundary initial) start initial s) (atEntry : P256At image v start 0x10e6f0 (fun _ => False))
    (pre : CalleePre s (returnBoundary initial) 0x10e6f0 32 65 3352)
    (multiply : Sec1.FieldMultiplyRows)
    (scalar : P256.Proofs.SecretKeyFromBytes.Scalar.Nat256At s (s.regValue .rsi) d)
    (input : v.Covers (registerRegion s .rsi 32))
    (inside : ∀ a, (Stack.region s 3352).Contains a → p256Owned w e a) :
    ∃ fuel u, Advances (returnBoundary initial) fuel s u ∧ Ready s u (returnBoundary initial) d ∧
      P256At image v (start+fuel) 0x10e94e (fun _ => False) := by
  obtain ⟨before,t,tableRun,prepared,row⟩ := publicTablePrepared image v rc ep call machine valid fp src
    outer atEntry multiply pre inside
  have entered : PublicTableState image v start (start+before) t :=
    ⟨by omega,outer.trans tableRun,by simpa only [prepared.rip] using row⟩
  have tracking := publicFinishTracking image v rc ep call machine valid fp src outer input inside (d := d)
  obtain ⟨after,u,endRun,tracked,ready⟩ := finish_tracked tracking entered pre prepared scalar
  exact ⟨before+after,u,tableRun.trans endRun,ready,by simpa only [ready.rip,Nat.add_assoc] using tracked.2.2⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
