import ProvableZdr.Gate.ChildControl
import ProvableZdr.Gate.Frozen

namespace ProvableZdr.Gate.ChildControl
open X86Proofs.CFG Img.Fn.f_4011a0

private noncomputable def reporterBlocks : List Nat :=
  [block_0x405db1, block_0x405dd2, block_0x405dd8, block_0x405de0,
   block_0x405de5, block_0x405df0, block_0x405df5]

private noncomputable def staysInReporter : Transfer → Bool
  | .jump b => reporterBlocks.contains b
  | .branch taken fall => reporterBlocks.contains taken && reporterBlocks.contains fall
  | .invoke name ret => name != execName && reporterBlocks.contains ret

private theorem reporter_closed (b : Nat) (inside : b ∈ reporterBlocks) :
    (atBlock b).any staysInReporter = true := by
  have all : reporterBlocks.all (fun pc => (atBlock pc).any staysInReporter) = true := by decide +kernel
  exact List.all_eq_true.mp all b inside

private theorem reporter_route {stop b cs ok} (route : Route stop atBlock b cs ok)
    (inside : b ∈ reporterBlocks) : ok = false := by
  induction route with
  | report => rfl
  | exec edge => simpa [edge, staysInReporter] using reporter_closed _ inside
  | jump edge tail ih =>
    apply ih
    simpa [edge, staysInReporter] using reporter_closed _ inside
  | branch edge choice tail ih =>
    have both := reporter_closed _ inside
    simp [edge, staysInReporter] at both
    rcases choice with rfl | rfl
    · exact ih both.1
    · exact ih both.2
  | invoke edge other tail ih =>
    have both := reporter_closed _ inside
    simp [edge, staysInReporter] at both
    exact ih both.2

/-- Once the child reaches the status-byte reporter, every CFG continuation is
confined to the marker write and the exit_group or pause loops. In particular
no subsequent route through the gate has an execve call. -/
theorem marker_excludes_exec {stop cs} : ¬ Route stop atBlock block_0x405db1 cs true := by
  intro route
  have impossible := reporter_route route (by decide +kernel)
  contradiction

end ProvableZdr.Gate.ChildControl
