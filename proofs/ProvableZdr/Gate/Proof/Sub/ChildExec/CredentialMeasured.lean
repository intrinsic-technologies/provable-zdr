import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialOrdinary
import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialWalk

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra.ChildTrack

/-- The observed syscall trace before exec contains exactly the two successful
credential changes in order, with no intervening exec or exit-group reply. -/
def MeasuredDrops (tid : Tid) (tail : List Edge) : Prop :=
  ∃ early group middle user late, tail = early ++ group :: (middle ++ user :: late) ∧
    DropSite tid .group group ∧ DropSite tid .user user ∧
    ∀ e ∈ early ++ middle ++ late, ∀ a, e.decision = .reply a → OrdinaryCredentialCalls tid e

/-- Every ordinary interval between the observed calls has its kernel credential frame.
The live endpoint and fork history give the actual actor before each edge. -/
theorem dropSequence_of_calls {h s w pre f tail tid p}
    (inv : Invariant installed h s w) (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ j ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take j) = some tid)
    (last : ∃ t, s.external.task? tid = some t ∧ ∀ work, t.phase ≠ .exiting work)
    (calls : MeasuredDrops tid tail) : DropSequence tid tail := by
  obtain ⟨early,g,middle,u,late,parts,group,user,ordinary⟩ := calls
  refine ⟨early,g,middle,u,late,parts,group,user,?_⟩
  intro e inside a reply
  have mem : e ∈ tail := by
    rw [parts]
    simp only [List.mem_append,List.mem_cons] at inside ⊢
    rcases inside with (yes | yes) | yes <;> simp [yes]
  obtain ⟨past,rest,split⟩ := List.append_of_mem mem
  have full : h = ((pre ++ [f]) ++ past) ++ e :: rest := by simp [cut,split,List.append_assoc]
  have tracked := live past.length (by rw [split]; simp)
  rw [split,List.take_left] at tracked
  have step := (CallSetup.last_segment (full ▸ inv.reached)).1
  have resumed := Sub.ExecIsolation.SetupFrames.setup_resumes_closed inv cut split birth live last
  obtain ⟨_,before⟩ := inv.prefix ((pre ++ [f]) ++ past).length e (by rw [full]; simp)
  rw [full,List.take_left] at before
  have allowed := ordinary e inside a reply
  obtain ⟨s,d,v,es⟩ := e
  change d = .reply a at reply
  subst d
  exact credentialReply_of_calls before tracked resumed allowed step

end ProvableZdr.Gate.Proof.Sub.ChildExec
