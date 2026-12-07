import ProvableZdr.Gate.CryptoBridge.AesGcm.LiftedRows
import ProvableZdr.Gate.CryptoBridge.Projected

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.Lift LinuxUser LinuxUserProofs

/-- Replace the six status flags in the selected RAM CPU by the process flags.
All registers, the direction flag and RAM remain available to the same instruction. -/
def withProcessFlags (r : RamState) (k : KernelState) : RamState :=
  { r with RFLAGS := (StatusFlags.ofRFLAGS k.RFLAGS).store r.RFLAGS }

theorem withProcessFlags_obs (r : RamState) (k : KernelState) : Obs r (withProcessFlags r k) :=
  ⟨rfl, fun _ => rfl, rfl, (clearStatusFlags_store ..).symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem withProcessFlags_status (r : RamState) (k : KernelState) :
    StatusFlags.ofRFLAGS (withProcessFlags r k).RFLAGS = StatusFlags.ofRFLAGS k.RFLAGS :=
  StatusFlags.ofRFLAGS_store ..

private theorem flag_at_process (r : RamState) (k : KernelState) (e : Effect) (f : StatusFlag) :
    e.flag (withProcessFlags r k) f = e.flag k f := by
  simp only [Effect.flag, withProcessFlags_status]

/-- `LocalWith` discharges the projection for the entire lifted instruction
set. The outgoing flag is either freshly determined or already agreed on input.
A preserved flag can be live even if the opcode has no explicit flag result. -/
theorem projected_of_lifted {r : RamState} {k : KernelState} {e : RamState → Effect} {process : Effect}
    {read : List StatusFlag} {live : StatusFlag → Prop} (locality : LocalWith read e)
    (inputs : SameFlags (· ∈ read) r k)
    (outgoing : ∀ f, live f → ((e r).flag r f).isSome ∧
      (FlagFresh read e f ∨ (StatusFlags.ofRFLAGS r.RFLAGS).get f = (StatusFlags.ofRFLAGS k.RFLAGS).get f))
    (evaluated : e (withProcessFlags r k) = process) : ProjectedEffects live r k (e r) process := by
  subst process
  have obs := withProcessFlags_obs r k
  have same : FlagsAgree read r (withProcessFlags r k) := by
    intro f used
    rw [withProcessFlags_status]
    exact inputs f used
  refine ⟨locality.rip _ _ obs same, locality.writes _ _ obs same, ?_⟩
  intro f used
  obtain ⟨determined, origin⟩ := outgoing f used
  obtain ⟨v, val⟩ := Option.isSome_iff_exists.mp determined
  have eq : (e r).flag r f = (e (withProcessFlags r k)).flag (withProcessFlags r k) f := by
    rcases origin with fresh | incoming
    · exact fresh _ _ obs same
    · exact locality.flag _ _ obs same f (by rw [withProcessFlags_status]; exact incoming)
  exact ⟨v, val, (flag_at_process r k _ f).symm.trans (eq.symm.trans val)⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm
