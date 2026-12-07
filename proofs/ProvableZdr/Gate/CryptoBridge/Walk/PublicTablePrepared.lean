import ProvableZdr.Gate.CryptoBridge.Walk.PublicTableTracking
import P256.Proofs.Projective.Multiply.Machine.Basepoint.Table

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Projective.Multiply.Machine.Basepoint
attribute [local instance] bodyBindings

/-- Starting at the basepoint entry, construct the table and reach the radix setup
with the same tick in the raw execution and the physical table. -/
theorem publicTablePrepared {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m start s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (outer : Advances (returnBoundary initial) start initial s) (atEntry : P256At image v start 0x10e6f0 (fun _ => False))
    (multiply : Sec1.FieldMultiplyRows)
    (pre : CalleePre s (returnBoundary initial) 0x10e6f0 32 65 3352)
    (inside : ∀ a, (Stack.region s 3352).Contains a → p256Owned w e a) :
    ∃ fuel u, Advances (returnBoundary initial) fuel s u ∧ Prepared s u (returnBoundary initial) ∧
      P256At image v (start+fuel) 0x10e907 (fun _ => False) := by
  obtain ⟨t,seven,frame,pc,_,saved,row⟩ := publicPointFrame image v rc ep call machine valid fp src outer atEntry pre inside
  have tracking := publicTableTracking image v rc ep call machine valid fp src outer multiply pre inside
  have entered : PublicTableState image v start (start+7) t :=
    ⟨by omega,outer.trans seven,by simpa only [pc] using row⟩
  obtain ⟨fuel,u,run,tracked,prepared⟩ := table_prepared_tracked tracking pre seven frame pc saved entered
  exact ⟨fuel,u,run,prepared,by simpa only [prepared.rip] using tracked.2.2⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
