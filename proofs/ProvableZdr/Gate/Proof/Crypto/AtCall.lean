import ProvableZdr.Gate.Proof.Crypto.ReturnRegisters
import AesGcm.Proofs.CFG.Lift.Footprint
import Init.Data.BitVec.Bitblast
import Init.Data.List.Nat.Range
import Init.Data.List.Perm
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.Range.Lemmas
import Init.Data.UInt.Bitwise
import Init.Data.Vector.Lemmas
import Lean.Util.ReplaceExpr
import ProvableZdr.Gate.CryptoBridge.DecodedStack
import ProvableZdr.Gate.Proof.ImageCertificate

namespace ProvableZdr.Gate.Proof.Crypto

/-- The gate induction receives the two independent halves for the same wrapper. -/
abbrev AtCall {α} (op : Operation α) := Setup op ∧ Contract op

/-- Apply the wrapper contract at the endpoint or at any prefix of this history. -/
def AtCallOn {α} (h : List Spec.Gate.Edge) (op : Operation α) : Prop :=
  (∀ {pre rest}, h = pre ++ rest → SetupAt op pre) ∧ Contract op

theorem AtCall.onHistory {α} {op : Operation α} (facts : AtCall op) (h : List Spec.Gate.Edge) :
    AtCallOn h op := ⟨fun _ => facts.1, facts.2⟩

local instance atCallBindings : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0

/-- `AtCall.invocationFor` from the setup at the CALL's own history and the contract. -/
theorem AtCall.invocationFor_at (wrapper : CryptoBridge.Wrapper) {h} (setupAt : SetupAt (operation wrapper).2 h)
    (contract : Contract (operation wrapper).2) {e : Spec.Gate.Edge} {ret w}
    (reached : Reached installed h e.before) (inv : Invariant installed h e.before w)
    (source : e.before.RIP.toNat ∈ (operation wrapper).2.sites)
    (site : CryptoCall (operation wrapper).2.image e ret) (pc : e.after.RIP.toNat = (operation wrapper).2.entry)
    (image : ImageCertificate (operation wrapper).2.image)
    (args : (operation wrapper).1) (seen : (operation wrapper).2.observed e.after args) :
    ∃ c : CertifiedInvocation (operation wrapper).2.image e ret,
      MachineReady c.ram ∧ (operation wrapper).2.valid c.ram args := by
  have setup := setupAt reached inv source site pc
  obtain ⟨r, v, ready, valid, footprint⟩ := setup.2.2 args seen
  obtain ⟨fuel, f, run⟩ := contract.1 r args ready valid
  obtain ⟨c, same⟩ := image.onRam wrapper args r v rfl reached inv.endpoint site pc setup.1 seen ready valid footprint run
  exact ⟨c, same.symm ▸ ready, same.symm ▸ valid⟩

/-- The reached CALL starts the invocation on the RAM that satisfies the raw
precondition, even when the joint trace stops before the return. -/
theorem AtCall.invocationFor (wrapper : CryptoBridge.Wrapper) (facts : AtCall (operation wrapper).2)
    {h} {e : Spec.Gate.Edge} {ret w}
    (reached : Reached installed h e.before) (inv : Invariant installed h e.before w)
    (source : e.before.RIP.toNat ∈ (operation wrapper).2.sites)
    (site : CryptoCall (operation wrapper).2.image e ret) (pc : e.after.RIP.toNat = (operation wrapper).2.entry)
    (image : ImageCertificate (operation wrapper).2.image)
    (args : (operation wrapper).1) (seen : (operation wrapper).2.observed e.after args) :
    ∃ c : CertifiedInvocation (operation wrapper).2.image e ret,
      MachineReady c.ram ∧ (operation wrapper).2.valid c.ram args :=
  AtCall.invocationFor_at wrapper facts.1 facts.2 reached inv source site pc image args seen

/-- The source invariant also supplies the observed arguments when the gate first
enters the wrapper. -/
theorem AtCall.invocation (wrapper : CryptoBridge.Wrapper) (facts : AtCall (operation wrapper).2)
    {h} {e : Spec.Gate.Edge} {ret w}
    (reached : Reached installed h e.before) (inv : Invariant installed h e.before w)
    (source : e.before.RIP.toNat ∈ (operation wrapper).2.sites)
    (site : CryptoCall (operation wrapper).2.image e ret) (pc : e.after.RIP.toNat = (operation wrapper).2.entry)
    (image : ImageCertificate (operation wrapper).2.image) :
    Nonempty (CertifiedInvocation (operation wrapper).2.image e ret) := by
  obtain ⟨args, seen⟩ := (facts.1 reached inv source site pc).2.1
  obtain ⟨c, _, _⟩ := AtCall.invocationFor wrapper facts reached inv source site pc image args seen
  exact ⟨c⟩

/-- `AtCall.result` from the setup at the CALL's own history and the contract. -/
theorem AtCall.result_at (wrapper : CryptoBridge.Wrapper) {h} (setupAt : SetupAt (operation wrapper).2 h)
    (contract : Contract (operation wrapper).2) {e : Spec.Gate.Edge} {ret w t}
    (reached : Reached installed h e.before) (inv : Invariant installed h e.before w)
    (source : e.before.RIP.toNat ∈ (operation wrapper).2.sites)
    (site : CryptoCall (operation wrapper).2.image e ret)
    (interval : CallReturned (operation wrapper).2.entry e.after t)
    (image : ImageCertificate (operation wrapper).2.image)
    (args : (operation wrapper).1) (seen : (operation wrapper).2.observed e.after args) :
    (operation wrapper).2.result e.after t args := by
  obtain ⟨c, ready, valid⟩ :=
    AtCall.invocationFor_at wrapper setupAt contract reached inv source site interval.2.2.1 image args seen
  exact contract.2 reached site interval args seen c ready valid

/-- At the first return, the crypto result uses the source CALL's archived
invariant and the invocation certified from its valid RAM. -/
theorem AtCall.result (wrapper : CryptoBridge.Wrapper) (facts : AtCall (operation wrapper).2)
    {h} {e : Spec.Gate.Edge} {ret w t}
    (reached : Reached installed h e.before) (inv : Invariant installed h e.before w)
    (source : e.before.RIP.toNat ∈ (operation wrapper).2.sites)
    (site : CryptoCall (operation wrapper).2.image e ret)
    (interval : CallReturned (operation wrapper).2.entry e.after t)
    (image : ImageCertificate (operation wrapper).2.image)
    (args : (operation wrapper).1) (seen : (operation wrapper).2.observed e.after args) :
    (operation wrapper).2.result e.after t args :=
  AtCall.result_at wrapper facts.1 facts.2 reached inv source site interval image args seen

end ProvableZdr.Gate.Proof.Crypto
