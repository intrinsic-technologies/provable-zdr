import ProvableZdr.Gate.CryptoBridge.AesGcm.ScalarEffects
import ProvableZdr.Gate.CryptoBridge.AesGcm.Remap

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess X86.Helpers _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift _root_.AesGcm.Proofs.Machine.LIR
open LinuxUser LinuxUserProofs

/-- Evaluate the decoded process row at the actual attempt and compare it with
the full selected RAM. Only the flags used by the instruction or its continuation
must agree. Memory reads are justified on the partial store. -/
theorem ScalarTransport.projected {pre e q} (transport : ScalarTransport pre e q)
    {t : RamState} {small : Ram} {k : KernelState} {read : List StatusFlag} {live : StatusFlag → Prop}
    (guard : pre {t with external := small}) (ext : ExtendsStore small t.external)
    (acc : OperandAccess {t with external := small} k (e {t with external := small}))
    (df : dfBit t.RFLAGS = dfBit k.RFLAGS) (locality : LocalWith read e)
    (inputs : SameFlags (· ∈ read) t k)
    (outgoing : ∀ f, live f → ((e t).flag t f).isSome ∧
      (FlagFresh read e f ∨ (StatusFlags.ofRFLAGS t.RFLAGS).get f = (StatusFlags.ofRFLAGS k.RFLAGS).get f))
    (i : StepInputs) : ProjectedEffects live t k (e t) (q (attemptState k i.bits)) := by
  let raw := {t with external := small}
  have selected : e raw = e t := transport.ram raw t.external guard ext
  have obs := transport.kernel raw (attemptState k i.bits) guard (acc.attempt i) df
  have projected := projected_of_lifted (r := raw) (k := attemptState k i.bits) (live := live)
    locality inputs (fun f used => by
      rw [selected]
      exact outgoing f used) obs
  rw [selected] at projected
  exact ⟨projected.rip, projected.writes, projected.flags⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm
