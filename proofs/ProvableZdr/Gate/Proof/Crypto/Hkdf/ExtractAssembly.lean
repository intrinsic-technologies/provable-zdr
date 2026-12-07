import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExtractReturn
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExtractInputs

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Spec Spec.Gate
attribute [local instance] bodyBindings

/-- The Standard input loop on the paired run, from the initialized HMAC context
to the state after the last input. -/
def UpdateRows : Prop :=
  ∀ (args : ExtractArgs) {h} {e : Edge} {ret state initial} (v : EntryView e.after initial),
    CallFacts .extract args v h ret state → ∀ {inputs : Array Hkdf.Spec.Program.Input}
    (_ : Standard.Context initial (saltOf args) inputs), InputsWatched v inputs → ∀ {tick s}, Covered v tick s →
    ReadyToStep s → Standard.Initialized initial s (saltOf args) →
    ∃ tick' t, Covered v tick' t ∧ ReadyToStep t ∧ Standard.Completed initial t (saltOf args) inputs

/-- The context copy, finalizer call and its return on the paired run. -/
def FinalizeRows : Prop :=
  ∀ (args : ExtractArgs) {h} {e : Edge} {ret state initial} (v : EntryView e.after initial),
    CallFacts .extract args v h ret state → ∀ {inputs : Array Hkdf.Spec.Program.Input}
    (_ : Standard.Context initial (saltOf args) inputs) {tick s}, Covered v tick s → ReadyToStep s →
    Standard.Completed initial s (saltOf args) inputs →
    ∃ tick' t digest, Covered v tick' t ∧ Standard.Finalize.DigestReady initial t digest

/-- The extract HMAC rows from the two remaining intervals. -/
theorem hmacOfRows (longRows : LongSaltDigestPrefix) (update : UpdateRows) (finalize : FinalizeRows) :
    HmacReturnRows .extract 0x200014be := by
  intro args h e ret state initial v facts tick fuel final _ run
  obtain ⟨p,pre⟩ := facts.valid
  let ctx : Standard.Context initial (saltOf args) _ := ⟨facts.machine.1,facts.machine.2,pre⟩
  obtain ⟨_,s0,cov0,ready0,init0⟩ := initialized longRows v facts
  obtain ⟨_,s1,cov1,ready1,done⟩ := update args v facts ctx (inputWatch v facts pre) cov0 ready0 init0
  obtain ⟨_,_,_,cov2,digest⟩ := finalize args v facts ctx cov1 ready1 done
  intro j r q k lo hi here i
  exact rowsAfterDigest v facts ctx cov2 digest run lo hi here i

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract
