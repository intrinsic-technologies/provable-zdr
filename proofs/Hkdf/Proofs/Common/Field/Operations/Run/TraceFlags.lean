import P256.Proofs.Common.Field.Operations.Run.TraceFlags
import Hkdf.Proofs.Common.Field.Operations.Run.Trace
import Hkdf.Proofs.Common.EffectCompose.Advance

namespace Hkdf.Proofs.Common.Field
open X86 X86.Machine X86.UserProcess X86Proofs

/-- The two raw libraries use structurally identical flag-locality contracts. -/
theorem toSharedFlagLocality {flags : List StatusFlag} {e : RamState → Effect}
    (loc : Hkdf.Proofs.Common.EffectCompose.Effect.LocalOn flags e) :
    P256.Proofs.Common.EffectCompose.Effect.LocalOn flags e :=
  ⟨loc.rip, loc.writes, loc.flagsSome, loc.flag, loc.full⟩

macro "hkdf_trace_then_on " flags:term " using " step:term " using " row:term : tactic => `(tactic| (
  refine P256.Proofs.Common.Field.tracedThenOn ?k $step $flags (toSharedFlagLocality ?loc)
    ?sub ?full ?known ?mid ?linked
  try (case sub => x86_sub)
  try (case full => x86_full)
  try (case known => intro s hp f hf; simp only [List.mem_singleton] at hf; subst f; x86_norm)
  try (case mid => hkdf_advance_mid_on)
  case linked =>
    intro s t hp held ready pre
    exact $row t (held.rip_of (by x86_norm <;> rfl)) ready pre
  case' k => x86_norm))

end Hkdf.Proofs.Common.Field
