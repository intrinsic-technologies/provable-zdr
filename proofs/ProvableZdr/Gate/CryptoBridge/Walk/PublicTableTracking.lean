import ProvableZdr.Gate.CryptoBridge.Walk.PublicTableCalls
import ProvableZdr.Gate.CryptoBridge.Walk.PublicPointCopies

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Projective.Multiply.Machine.Basepoint.Table
attribute [local instance] bodyBindings

/-- A raw witness and the physical row at its RIP, with ticks measured from
the outer wrapper entry. -/
def PublicTableState {w : Wrapper} (image : (operation w).2.image = .p256) {e : Edge} {initial : RamState}
    (v : EntryView e.after initial) (start tick : Nat) (t : RamState) : Prop :=
  start ≤ tick ∧ Advances (returnBoundary initial) tick initial t ∧ P256At image v tick t.RIP (fun _ => False)

/-- The register-only stretches, 21 counted REP copies and seven nested calls
preserve the same measured table cursor through construction of the eight points. -/
theorem publicTableTracking {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m start s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (outer : Advances (returnBoundary initial) start initial s)
    (multiply : Sec1.FieldMultiplyRows)
    (pre : CalleePre s (returnBoundary initial) 0x10e6f0 32 65 3352)
    (inside : ∀ a, (Stack.region s 3352).Contains a → p256Owned w e a) :
    Tracking s (returnBoundary initial) (PublicTableState image v start) where
  registers := by
    intro block tick t u current pc run next
    obtain ⟨past,path,row⟩ := current
    rw [pc] at row
    refine ⟨by omega,path.trans run,?_⟩
    rw [next]
    exact RegisterEffect.Sequence.run (p256Key image) v rc ep call machine valid fp src
      (forWrapper image (fun b => RegisterEffect.Sequence b block.span.2.2 block.span.1
        (fun _ => False) block.span.2.1 (fun _ => False)) (BasepointRegisterBlock.rows block _)) row
  copy := by
    intro tick t u off dest current member bound pc loop source destAddr low high run next
    obtain ⟨past,path,row⟩ := current
    rw [pc] at row
    refine ⟨by omega,path.trans run,?_⟩
    rw [next]
    exact publicPointCopy image v rc ep call machine valid fp src path pre inside member bound pc row
      loop source destAddr low high
  addition := by
    intro tick t c site offset source left right current member pc _ frame child low high operand
    obtain ⟨past,path,row⟩ := current
    rw [pc] at row
    obtain ⟨length,u,run,result,returned⟩ := publicAdditionCall image v rc ep call machine valid fp src
      outer past path pre frame inside member multiply row child low high operand
    exact ⟨length,u,run,result,by exact ⟨by omega,path.trans run,by simpa only [result.rip] using returned⟩⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
