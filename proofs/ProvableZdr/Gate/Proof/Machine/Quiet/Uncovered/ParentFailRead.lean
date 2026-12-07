import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentMarks

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup Pid1Entries

def readRejects : List Nat := [0x400d1b,0x400d2c,0x400da2,0x400e83,0x400fb2]

private theorem read_owner {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat ∈ readRejects) : siteAt h s = .readFrame := by
  have vis := (read_trace inv src).2.1.visible _ (Control.activeContext sel.1 sel.2)
  change Vis s.RIP.toNat h s _ at vis
  simp only [readRejects,List.mem_cons,List.mem_nil_iff,or_false] at pc
  rcases pc with pc | pc | pc | pc | pc <;> rw [pc] at vis
  all_goals
    obtain ⟨_,_,_,trail,_⟩ := vis
    exact trail.site

private def rejectJump (pc : Nat) : JumpForm :=
  if pc = 0x400d1b then .jcc32 7 0x33b
  else if pc = 0x400d2c then .jcc32 5 0x32a
  else if pc = 0x400da2 then .jcc32 5 0x2b4
  else if pc = 0x400e83 then .jcc32 5 0x1d3
  else .jcc32 5 0xa4

/-- The invalid kind and state branches leave the header, body and retained scalar untouched. -/
theorem read_reject {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (on : Control.selected u) (pc : s.RIP.toNat ∈ readRejects)
    (target : u.RIP = 0x40105c) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  have ⟨lo,hi,check⟩ := (show ∀ n ∈ readRejects, 0x400000 ≤ n ∧ n < 0x407000 ∧
    (rejectJump n).check (BitVec.ofNat 64 n) = true by decide +kernel) _ pc
  have ext := (Receive.jumpForm_step_exact (rejectJump s.RIP.toNat) inv.endpoint.refined.machine sel
    lo hi (by simpa using check) step).2.1
  apply mark_only on (by rw [target]; decide)
  exact fun _ => attested_of_run inv hist quiet
    (fun _ => by rw [read_owner inv src sel pc]; decide) (by simp only [memory,ext])

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
