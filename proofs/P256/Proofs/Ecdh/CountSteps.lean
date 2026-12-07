import P256.Proofs.Common.Field.Operations.Run.TraceFinish
import P256.Proofs.Program.Code

namespace P256.Proofs.Ecdh
open P256.Proofs.Program
open X86 X86.Machine X86.UserProcess X86Proofs

/-- Retain the exact instruction count and endpoint effect of an ordinary raw block.
Its selected-memory effects are proved separately at the gate rows. -/
macro "count_advance_begin " step:term : tactic => `(tactic| (
  refine _root_.Crypto.TracedBlock.startWithGuard ?k $step ?sub ?pre ?av ?next ?linked
  try (case sub => x86_sub)
  try (case pre => intro s hP; first
    | exact hP.rip | exact ⟨hP.rip⟩ | exact hP | exact hP.1)
  try (case av => intro _ _; x86_avoid)
  try (case next => intro _ _; x86_norm; assumption)
  case linked =>
    intros
    exact ⟨[], rfl, by rintro _ ⟨_, h, _⟩; cases h⟩
  case' k => x86_norm))

macro "count_advance_then " step:term : tactic => `(tactic| (
  refine _root_.Crypto.TracedBlock.continueWithGuard ?k $step ?loc ?sub ?full ?mid ?linked
  try (case loc => x86_local)
  try (case sub => x86_sub)
  try (case full => x86_full)
  try (case mid => advance_mid)
  case linked =>
    intros
    exact ⟨[], rfl, by rintro _ ⟨_, h, _⟩; cases h⟩
  case' k => x86_norm))

macro "count_reg_transition " outside:term ", " offset:term : tactic => `(tactic| (
  intro s t hP hH hO
  refine ⟨hH.rip_of (by x86_norm), ?_, ?_⟩
  · apply Effect.Avoids.of_noMem
    simp [Component.Covers]
  · exact boundary_ne_program $outside (inProgram_of_textOffset $offset (by decide +kernel))))

end P256.Proofs.Ecdh
