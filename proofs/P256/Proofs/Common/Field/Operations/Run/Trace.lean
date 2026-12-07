import Crypto.BlockRows
import P256.Proofs.Common.Field.Operations.Run.Compose

namespace P256.Proofs.Common.Field
open X86 X86.Machine X86.UserProcess X86Proofs

/-- Use the original block's side conditions while recording the decoded row. -/
macro "trace_advance_begin " step:term " using " row:term : tactic => `(tactic| (
  refine _root_.Crypto.TracedBlock.startWithGuard ?k $step ?sub ?pre ?av ?next ?linked
  try (case sub => x86_sub)
  try (case pre => intro s hP; first
    | exact hP.rip | exact ⟨hP.rip⟩ | exact hP | exact hP.1)
  try (case av => intro _ _; x86_avoid)
  try (case next => intro _ _; x86_norm; assumption)
  case linked => intro s hP ready pre; first
    | exact $row s hP ready pre | exact $row s hP.rip ready pre
    | exact $row s hP | exact $row s hP.rip
  case' k => x86_norm))

macro "trace_advance_then " step:term " using " row:term : tactic => `(tactic| (
  refine _root_.Crypto.TracedBlock.continueWithGuard ?k $step ?loc ?sub ?full ?mid ?linked
  try (case loc => x86_local)
  try (case sub => x86_sub)
  try (case full => x86_full)
  try (case mid => advance_mid)
  case linked => intro s t hP hH ready pre; first
    | exact $row t (hH.rip_of (by x86_norm <;> rfl)) ready pre
    | exact $row t (hH.rip_of (by x86_norm <;> rfl))
  case' k => x86_norm))

end P256.Proofs.Common.Field
