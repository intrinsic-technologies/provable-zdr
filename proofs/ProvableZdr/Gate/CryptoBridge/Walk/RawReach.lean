import Crypto.RawPrefix
import ProvableZdr.Gate.Proof.Crypto.KeyReach

namespace ProvableZdr.Gate.Proof.Crypto
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open CryptoBridge
attribute [local instance] bodyBindings

/-- Both bare machines have taken exactly the owned instruction count of this
reached position. A peer decision leaves both raw prefixes at the same tick. -/
theorem KeyReach.rawAdvances {text} {table : BodyTable text} {inside b watch r₀ p₀ k₀ j r p k}
    (reach : KeyReach table inside b watch r₀ p₀ k₀ j r p k) :
    Advances b j r₀ r ∧ Advances b j p₀ p := by
  induction reach with
  | entry => exact ⟨(advances_zero _ _ _).mpr rfl, (advances_zero _ _ _).mpr rfl⟩
  | peer _ _ _ ih => exact ih
  | @owned j a p k t q u i _ full small _ first second _ _ _ away ih =>
    have notBoundary : t.RIP ≠ b.rip ∨ t.GPR[4] ≠ b.rsp := by
      by_cases ip : t.RIP = b.rip
      · exact .inr (fun sp => away ⟨ip, sp⟩)
      · exact .inl ip
    have sp : t.GPR[4] = q.GPR[4] :=
      congrArg (fun regs => regs[4]) (first.regs.trans second.regs.symm)
    have shadow : q.RIP ≠ b.rip ∨ q.GPR[4] ≠ b.rsp := by
      rwa [← first.rip.trans second.rip.symm, ← sp]
    exact ⟨ih.1.trans (.of_step full notBoundary), ih.2.trans (.of_step small shadow)⟩

/-- A block-local raw observation applies to the actual cursor after any number
of interleaved peer events and any exact-length prefix leading into the block. -/
theorem KeyReach.blockObservation {text} {table : BodyTable text} {inside b watch r₀ p₀ k₀ r p k}
    {before tick start} {P : RamState → Prop}
    (reach : KeyReach table inside b watch r₀ p₀ k₀ (before + tick) r p k)
    (entry : Advances b before r₀ start) (observation : _root_.Crypto.RawPrefix b start tick P) : P r :=
  (observation.prepend entry).atState reach.rawAdvances.1

end ProvableZdr.Gate.Proof.Crypto
